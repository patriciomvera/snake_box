import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2c45782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0x1b22644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x124898)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x13a844))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb7d68236)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x17e2ec5b8b3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe35bf37c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf625e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12689c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10ea1b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215429815) (leaf 0x122814)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x103e00260)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d439855) (leaf 0x10d613266))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023c440871)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xdbdb024a)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b846))) (.fork (.fork (leaf 0x103145) (leaf 0xbcd722e2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x4e01c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf45e1258)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ba36c668cb)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xe65c5388)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcbd9031e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1308b0)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f636c698cb)) (.fork (leaf 0x106a0b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11620c05803)) (.fork (leaf 0x1722a452889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be35c6785f)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227448821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xecdd2254)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x123896)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x106e06262)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133836))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xda1ac32863)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1722844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444680d) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf25dd256)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x128820)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc9d8c240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xffdf825e)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1be35c4f897)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca31452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a453889) (leaf 0x14c868))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x12e8ac)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105603262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1b235c6a859)) (.fork (leaf 0xea1cc2a835) (leaf 0x10e615266))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be36c6b8d3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f899) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe75c738c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcdd94242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x17a2ec568ab)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4781f) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe25bd24e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d53a8)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd5da4246)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x10960b264)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1de2bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd85a9248)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf15db256)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc5d8b3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c124e)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x16625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x120810)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xff5f725e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x110619430))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3545a895)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da39452865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e80c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb0d5a2b2)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822844f821) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe9dcc252)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x131832)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744681d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1d2394718c5)) (.fork (leaf 0x15e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xce12423843) (leaf 0xbdd742e6)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x20220430841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x106151) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1025fd260)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e43b859) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1722c454889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb4d62234)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeddd4254)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd4da2246)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc5588f) (leaf 0x154878))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d439855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x126645274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12c8a8)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe5dc4250)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1005f93f0)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da394568a5)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe05b924c)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10d18f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0xc357f2fc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a453889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xb2d5e2ba)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12a824)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04406)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b899)) (.fork (leaf 0xea1942a835) (leaf 0x134838))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdd5b324a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbfd782ee)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xf75e725a)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4c821) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xced96242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1035ff260)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1722dc5a8b3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe2dbe37a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3a473867)) (.fork (leaf 0x16228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc758723e)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f8ae)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2444688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xb6d66234)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b826)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1422644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd65a5348)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x109e0c264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee35c69897)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0x1422644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x104159) (leaf 0xd7da8248)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb8569236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf0dda256)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe3dc037e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39867) (leaf 0x110619268))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdedb624c)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d239462865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc157b2f4)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e2bc53827) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c48821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10e195) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x122894)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b44682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x103e003fe)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x10615f) (leaf 0xdbdb035e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce38c51863)) (.fork (leaf 0x13e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf4de2258)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x121812)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150870))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x101dfc260)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e43b869) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c578a7)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f63d479873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a452889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb4561234)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x107607262)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d439865) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e639471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xba56d236)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x85)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12c828)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1288a0)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de39c63867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee35c5b897)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4778d1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb836e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc357f23c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a453889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xfadee25c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb255d2b8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0xeb5cf252)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105e04262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3345688d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdcdb2362)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbf57723a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x6a054)) (.fork (leaf 0x16e2bc538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12d8aa)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc8250)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xce595242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1622b44682d) (leaf 0x151872))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x17e2ec578ab)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe24e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023846e8a1)) (.fork (leaf 0x15a2444688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1662ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd5da4346)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x10960b414)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x20238440861)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb956b236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023c460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf1ddc256)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da394668c5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe45c1380)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120890)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f73ec)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc56891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea39462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11e88c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x610a212422843084)) (.fork (leaf 0x15229c52889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12e82c)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xb155b2b4)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xea5cd252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd159b244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2844e81d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11d80a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c7250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcd593242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2c45688d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc568ab)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12789e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x18620c21803)) (.fork (leaf 0x1d22c454889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1962ac45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb5563234)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd55a3246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x108e0a264)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d439835) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xf61cc35863)) (.fork (leaf 0x15e29c4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xdb5af24a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x102145) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x87)) (.fork (leaf 0x1ca2b452825) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xf3de0258)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1a233c668cb)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xe65c5250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c63867)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622b45588d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10114b) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a452889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0x11e23445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x10613f) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x12a8a4)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123816)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x106605262)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12681c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc05792f0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x73066)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xf7de825a)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c728e3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844f891) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13e25c4781f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe35bf24e)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1a228448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1762bc568ab) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfe5f525e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x11b806)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b8a6)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0x1722644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x124818)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x109e0c416)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121c3d4877c887714b44c84439866210ac1fe443790ae21844d744358a622642219c59d111e15f2208c9970c3e28cc30c43f7885610b434643f381f203ec12743f1865a222c4ce43ef85b20b5c12443158f920c521f6ce171c4d0b261648c7e87bf0b2463e43d7859231ea1e8c2c918f10f3e1648c7684fb09f45cb43cb84fa2e521e3c27d17250ece13e8b90876309f45c7428185022e221d7c281170d0eb61408b84874f0a045c143a185022e0214fc29f16d50e6e14f8b68872b0a7c5b34393853e2d921c8c29f16c50e3e0058b5a85730ae4584438d85722c1a1c5c2b916090dae15c8b0285430a8457442ab85562b621b0c2ab15ad0ac61588aca853b0ac4564427f957609fc14e8aac86bf09fc554431f9316138218ec98f09550a364c4828c826b262409a4091931a0242047c98d011d01164c48044863720d452988388633267c4ad873d11a50c5e3ec831590be20ca17dc9970c3e288430e42f392ea1b4a171c5970c390b8631185870bd90b562af8561135d0b4e4ce872711ca22c2167c72711ca1d52166c0ef13250b26639800118e90af634a86970d321a6c12882bb8f7e1f0c4d742b3835e265a0a5c98d0292052a152c07900e10a8e5708ae3010f137c043899a853f2d7c12d8b6085032df45bf81498b46265c0a485a5133d09f65c58265171909ee5a58b49163e2764590400b961a002c15a82b9168a09ec57c8b091632002c15c82a1168a09ec5a38b2d165e2c7c5908b15160e0aec57b427b966e2cd457789d515e1002e15e82c905722c2c15a8afd05662bb41558adf054a09f4140829f054609ec0058e251c4629ba005c00b14f909ee13d8a8a85470a8c54a429f853e2a8a140c281156509f613e8ac2854b0a9456842c9961a2c7215ec2b9056a0a845988b33163e2c845868b1916122bec15dcae915c2273c571427f84fe2a5c1298a9884ff09fc54d42b995fe098458042b585420acc57542a1856a0ae4150829d04fe2af455f8ab715562ab45538a9b02b62a6215cc2b115990ad61558ada85670acc15882a5159d0ace1558adc85632b140018ac685572b4c12c8ad4854b09f41508ac084fb0a0413e8ab085030a7c1408aa0853f0a8c14f8a9285470a8c1528e231c4229b2152c00b14f50a8e13d8a88854309f414e8aae84fb0a0413e8a9e85030a7c1408a90853f0a7c1508e211c3e29aa150c00b14f10a7e13d8a86853b09f413f8a9c84fb0a0413e8a8e85030a0414e8e1f1c3a29a214ec00b14ed0a0613d8a8484ff09f4546827f0502386c70c8a648503002c539427f84f62a0213ec27d04fe387470d8a6684ff002c53a427d950609ee4c68a7e8017262453840098012285c00542778012285400542758012284c00542738012284400542718012281c0054007801227ec0054005800a26fc0034265800a26f40034261800a26ec0034003800a26e40034001800226dc001425b800226d40014259800226cc0014253800226c40014251931e262c4d5424f931a26244d4424d9316263c4d34249931226344d242478016260c004424392f6002a11fc96b001508ee495800a847321ec005422590f2002a111c753000d085e3a8800684271d3c00342118e9a001a107c74b000d08363a4800683fb1d1c00341f98e8a001a0f9c743000d07c63a0800683bb1c5400141db8e26000a0ecc7110005075e387800283ab1c2c00541d38b72001a0e2c5b7000d070e2da8006838316cc00341bf8b62001a0dec5af000d06ae2d68006834f16ac00341a58b52001a0cfc5a7000d06762bd8002833715e400141998aee000a0cbc575000506562b980028327143400341918a16001a0c7c509000d063628380068317141400341898a06001a0c3c501000d061627f8006830713ec00341818992000a0bfc4c7000505f6262800282f7130c00141798982001a0b8c4bf000d05be25e800682db12ec003416b8972001a0b4c4b7000d059e25a800682cb12cc00341638962001a0b0c4af000d057e23a800282bb11cc001415b88de000a0acc00708d600120abc00708d200120aac00708ce00120a9c00708ca00120a8c00708c600120a6c00308be00020a2c00308ba000209dc00308b60002098c00308b20002097c00308ae0002095c00908aa002a094c45100110496227800882471134004411f8896002208dc4490011046621c8008822f10dc0044115886a0022086c317001104261528004820b0a8c00241038542001207bc29f0009038614e800481bb09fc00040db84fa000206cc27b0001035e13b8008815309d400440a784e60022052c2710011028e0b1800481430584002409f82be001204ec15d0009026e0ad800481330564002409782ae0012039c155000901be0a9800480db0544002406982320002033c1170001019608a800080c702a40024061814e001202fc0a30009017604e800480b7025c002404f80de0002026c06d0001010e03380048083018c002403f80c2001201dc05d000900d602d8004806700d4000403180660002017c031000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7042568574825309bc01480390032009c01f886f02510bce12682510b8606f2137c9a1007226441298029004e00ac020803f003204a418c899484db1d6441d8a5d09b5024e4c885490aaa154c4cf85030125086e29c853d096e12d40e082508253265c4ca8991132603bc13589990cb21b7c073c99912ea1b32047c9750eb220da00cc99500722644129808f043621d400c84f701ce04a4136826f09ee039c43a8447132a0bcc4cc426f9346268422089990b7e11da136c50f09c61482110c511042e15d2095c52d1bf5046e2968df88127140429f409189c2266a00cc08f10ea04a4020802b004e006c07384f7001a0244049801904de0c4c4d08997023621d40738999061e0c4425f83e302561bfc0da822104d915ee37f89988ac325644a889ae82970c8c0a541298252158404745798826101a2bbc40713ea0ff22bac8d9133d065e0ee81968ac313dc07385091331085e10882170eed0bce36f85bf0dee158417987e30a3115264c886df0a5514460f881f30eed111e288844709c728742a4428b8516138a1a0c9a306820ff44fa84068a7f267c4c886df0a0614ac0c485530aaa09444d7873312a223b446e45218a1e151a28bc53904a21c9c4ce850d86420eda281c97112b21bf44c045018a02267c4d7851711de236a280c99f096a234c4778959135d138e396899c837b26542f481bd0bcd07060e08994896b12d44cf44b7933e1ccc10884b591aa298c46c4129825226820c6c18d096911860e181bf0bc9111e2888546825300b40158995004e010401c8991011e039c006801b09ee024404980190626111c4d184d5109200f40948460896b12dc128412990ea039c27b89990dfe150c25a8129061d12d63c887890ef512b6290899488c300ac0138041011e039c006801b09ee02440498019062621d422884bf024a0c3a223c25310ea0c6218fc5030cba117a18cc4f70632265c4cc86df0dfe140428981b50b860f6c273899f063b256c29f414f829e26420e0c1c50382179210dc9950072264401e814f909213fc4cc40e389ce2012047c039007a00ac01684b5029e023c2ba89a0811f053c25a899301c613e42868039008200f4015802d004e000c4cb81b908a2279c047821b1342265c0dc845113ce267c0a489a31322094c25f83e510e21cf4258831d095a1184271831f088221243ac8836863f267c4d189951322094c00784d51092266429c86df0eb21dec41d852b0f4605fc0eb87e70fba0624128824d1336111c18f85c30afe0faa2bac9a3132215d4220884910ca1d6441b4575932221244cc8573932a268c26a89910dbe16fc26085e9037a264436f85148acb10640f18402896f12dc10987768a2b1d64295877b0312112224ac4cd02fe0944398880c87d7193c2be414f932a00e401e84af1331052e4d1842b092902564b38514811f007400d800f001a023c0a5809507d6053a25ac041005600e4013803d132613e4071802d04a615944d0887113220c6425a8849133225dc24644b59322212425a89988acb00e401e8995095e26622b0c9751071138617589fd05d912d64ca8871097a11ac29c899100061b7c2df84c10bd206f425b84b50e6209440c4852a896f063425b44bf932e0f8c22844bd933e12fc39e895b097a13822afc6250c5226ba2a5cda9071236aa20fcde5083e379a2a2c79f14421e7218cc997037211441f2814907b60c64247899f14c61f8429fc73d100914f63c1878b0ef514e63bc8a4f0eed14c641289ae8a5b37d413a8df688db11b44c845238a86264a281c4e712be140a290c19f034a179228ec59b09cd146e42484da8a13264c25285088a33198c330824c8a2f254445f84c7135e242431d892e8a2b168434344e78fc2139a289c6cb148a1b42286c0391322021c4ca803d095e2662285c7a712121dea284c9930dee150a283c65f0cba0932282c5291321140e34388050cbe197439b824c8a030524110847289ff264436f8528832b0654348447d8b7e11f227ec4af133112363ac848c89f70934275c5c3032a179a236c9990dbe11b2273c7df049913862ce895b0e7a09343ef8804837306e44cb44df8d22290c34444db90d220da26ac90d122a267419383b88993063c0df8250898f1e943d389ae898b267c4ae89210d0e197c32e844b049a1ce446944c383220942260c9950bce28dc2f244bf933e248439e895b091e12f63f08804832f065c12644bb83221124128820f0eed12e639b879486b30d644fe835a88d724542358a0b077112564d181e3092912de1078250896b203452d88068967088c12844b18f2e293c3ca44af93221b7c236446b921a2454235899c895726542f2877b0386112224ac4150809123e4cf844b063112363ec885f107912262e885d905f511f632c86ce88ef1bdc36544758fc60932099c1330b1e2672239c65908bd11c6193832d0632268a200c401134511be3ab871d0ef111b64c888490a5111ae19083bc88d3094422487310f39119e4ce835506ba02741c2824e88cb265c0a383db0565118e4ca84870c4e17ba0fcc80503f2202a22fc95f0d0d11760a3837288b7167c12644598e76201222bc80d149a202a219c5bd08651156490892308a306cc4cb444f8d5e1122226c79914961e72225c88d111e0932224c7a90f460942223c1dd049a224c44788831346267420983fe887b) (ReplayFast.packedGroup 6 0x142427b870501d2060a0c5c997132221244c980f504d626544cc899713460c4c0c5899113321b7c10d41db93221d643bd852b0a9e11220ebc1d703b61de20cac80f145620320c5c991132a1b7c438853909ee08840c584ed04ce0b1c4ca85c30caa06542f342c7849a133429442678e6e075c406421b933e259c43885390e7a086c110880709da13cc128824d042e1c9c2cf88d5133a248c1db42219322063425d852684371c640eb825109da2012071c21b01c6099c163870109ea0882163c2c70cb22662163c0e304ce086c4af8029005a00ac01e8039132200fc01380ef132603d4381822109e62654163826309aa1b7c4cc42c792be1654015802d04a6267c22582c70a0e1cec24788d311ce0c7a163c99f12be1654129800f0d1e06fc0e98433058d0c7e492830f876e2672163c48f0e760932110c59508e6266210dc2670436038c129800310ea1c0427a82208437038c13380ef132a00fc001802b005a009c0148253132603d4381821b122a098c4d083b90776267c1f889250b42257446d88d303fa0944276830f08bd086e133802b007e00a40138039132200f40778253005a000c071899301ea1c0c4d0887104360884276825108921cc416387590a890c3e39d8506831726440c7818b0a4d023e424808e858f0b1c4248516844313ac28e831e84370c3c279822081c72654015802d132e139c486891504c626844ce83b90776267c1f280e30b3211c2071c997132a139c4d0802d005624541dd83e5077224344ce82630006094c4cf895d07e21cf4238887111ba167c10d80e289cf139c4cc4509932e06e44f384508a03267c4ae844b09f7235c52588da89ef14e41288727133a0edc1ed89a088c311844ca44eb92be07e4405880504a21cdc0c985070d19139e1338659007226444ca86df008200f4001802b004e094c4af84f710ea1bc427a84d50d0e05240dc80e90a8e153c12881f909d6139a27bc659007226444ca86df132e03bc01f80270052264c07a826b01cd13564ca84ad08c21a3a264c5830af90ede4d083b714120eea259c9a107b2143224ac3b71341123e4cf895b0896235a0c1c1830312151a137cdd304e63752133c029005600e44c88995097a0494077803f007a00b4013825304de000c1338999132a264424782630929123e4ca85bf037a129443a86f7091e12544d084b31252212428b4267932a264c07a8267133216fc289426f84de266225ec6df133109b6424826c8967129443a86f7091e094439884490eb21e8224ac87508d5123e0c181890a9911ae25e84f1044109be4ca8039007a12ba131c46b134108864cf84bd12421cf44ad844b091e23742ce85970437139c4078197830e12ca092c0ef007200fc020803d005600b4013802904a612544cb84d3132a26440018197133226444ca899709a6135426c899f10ea000c09289e504c606d42898923058e170c10d818302f6112c12687570e721e543cf8535089215243b6826e843726542898875133e170c0714125932226544cb84d309aa13644cf88750372114422a8149024a0b1c42485490312024c10d873d0961065e4d183131092065c0a381b507b626820cbc9a3132226544cb84d510ea267c0cb89e5036a266449182c705e615244cd818905b608841a04197933e268c4c8899509aa21d40dc8451133211540a482c705e615244cd818905b608840cb4495807226444ca84d5007a2644424850488af0c9c20343418a7226540cb84ad031a094424a871909f5088639e84c8832f267c4d1873d032e09bc0e089a111aa10bc1a04197933e14e44ca818d04a2115c24a82210e32065c12685c30bcd0b6e16d84e38eb220ea270cda91b5623cc47a825081c71cf44ad80e28127267c4848913122a26841dc83d51122024a26cc997028e06d41ed89a089ab1b7c4cc44d39326097c07a44c98a6a12c2262c0f5132512de36f8998888f218c22b40ef888e00ac01f8029004e00e401e84f901ca00644ca802d04a6131422380e5132a00f401c802b005a12dc18980e50052009c01f801901de00b4015899504a600e401e8447096e26842358991109226644d184f90a92132427c853b097913264348508898b131418989a1134611ac25f830e898b11b44cc44bf8e021c0c16640ef9326274c07744b7933211b64c88849132a1b7c2df81bd0a29111e01c803d08da2652189c4d513410c3e4cf85a1098909c66838d1a83b3076412641299ada09c46b7411b9be2046a072c9a10252268c01c899101ca1104424875910be20da072c027005a00644cb81291346265401c803f008200f401580290006094c26a830f088e26644ca89a309aa264442486df0a9206243ac877b089206f407286c309b503964ca89a309aa1b7c0de85c3095a07043ac877b10d213dc29c84b701ca148c3c3885f132a1b7c4d184d5132e12fc0a484ad036a06341ed8313133d12fe4ca86df1346135418883db06620eda25bc997037211444f383e5063209340bf883a888f26444248539132a264c07784f904d6274c4cc86df0eb214ac3bd81890f4609440de84ad0b86111c348817d0d8a09340eb831a896b281420244ab864e0ffa223c77b0f4613242554319933e1ce40ec857485e7265436f853908de1c9426c84d305e50c4e4b3873d100d0c464cf89670e7a235440381c103190c3e236899484df))) (q (q (ReplayFast.packedGroup 6 0x1bbc4cb450189061de2135c9990a0209ac37d89968a031bfc4c944f789ea150a1c7c577134508864cb85a104410dde0998208856b0be440c899a85430ddc4cf429f84a611e2099c13313290a0667182d119c909f641b8a571065002e27b850104fa0a041558b7b053e002c58682a1162a0e3c13d8b2880170e3c13d82b5165a2d0c0058b5c8a0313345d244f7976e2e9a1cdc4cd17450aae1cd84f707162d0c15582b5165d13de5ac838b167e2cd459b8b571696276c5a4438b85562cac58682b184fe2c42155c27f05422c5a13fc38b09ee140415582b109d609fa280c2a315cd13de25d8af489d713ac4c98ab5094e2ada275cab500b22ada273cc65000e319a26fcc9f000a328226cccad0eca32ba26acd6310ca358220dc41b133a37144878dc28837370c11b8dc4838307046f3841b1bc907064ce81c11bce105c6f241c18382268a1c6ce0704ee382215cce0f0012384215ac2a116360ae425d82b515f10a861c684d505460a8226ac4bb15ed0a8e57082a31322021457144cd932a2e644cc85c7173512fe648873f192500e601c824d0ec220ca25ec5a10dde1a3a25dcaef09f22bc20d9cb49169615c42b58250835f1d7c42484810ef101be4cb81af00de06ca25bc48b109214e2254c261049d123e424848b0eba1de223ec6990d2e112223ac47f08f111ce23686b1098d11c63f4899a88df265c11081a50c3111b635986b7089111ae031805f0409105e20b845f88362672201c403134511562f489948897171c4cc441b928a106c4d144418aa209420f0c1df03c20922219c94110fe24f2216c6e313290e1639e880e848714bc4c84059895201644cb4239870a0e1c12741d58472075412189ae883f0cfc19e824887e31ef43e38250879b1fac4cd4341915a26720cbc80f032e2012119c233049d0c7e2b6856f135d0c7647388e311c22394128856705e715a44d742639b5223a46d54209840a272c1044237879a2682110c617132d086e4d083bf14020ee2072c37d13ce0dda071c6430c7e26ba01ec6410c8e26ba01cc7e508e900a64cc85c30cc21b2200cc039007a038c00c89a30442268200cc0e3134600f44ca80391322039400c821b134100664c9803f004e00a4166801901e903964c980e3134600f44ca8039132200fc013802904a6039407480f513321bd436f89a11332110442488650d9a076c41b42219322110442488690eb220da10dc44113321b7c2df86fb0d95076e32b865503b31d7412640e78fc61d7441a40e381ce00f44ca80391322266436f80e2838337946f3841f128e266a0cec44904a21c643bf40e7807226444ca803d0052009c01f80e701d2039425f89990dbe25dc23e40e7807226444ca80e713321b7c01e897713321bc432c86cc81cf00a4013803f007226444ca801901ce265c4c980f513321b7c2df86fb0a25039e4c980f504d6266432c86df01cd062e36f86c8829f20a4411825081df27940da40e392ee1bc432c86cc81271aa44d7403d932a00e401e802b005a024c4d18313029e038c236899881c700b401580931346265c133899f132e00a4016802b007200f44ca8027007e03bc07180e90126268c0a78991096e0c4c42480410006094c437819d095a11840c5892308aa06d44f2821a831726544d18313132212dc0a7819d095a2124230886f043626544d18313132212dc0a7819d095a212429c81c1044206f40ab886f0316266c16d89990b8609340bd8340833b264442481da81e711243bd409381e6024a0c6cbd517d505f660e8237183d03ce01c803d005a2644424802b132a12f428280f304c611b44cc40f38052009c01f80ef01c603a4001825310de11aa049c029004e00fc07780e301d200f401c8003005600b412980f3132a098c4cf899110920674049853702f9024e4c88849132e06742a789091226098c4d0891507720fc44cf83bb12460f842a98555031a024c4cf873311ba23b44d788770a062662049c251097a21a44cc8991109214144d0891507760f84131899f12460ee41f880930356237439c851901cd06764c884bd0a5506362a985550ac103ce020802b007e00a40138039132200f40778253005a038c079818d01d213d44ca81d9095a11840ce84df0af614220ecc6df133106764cf895d0b3211840e0868b0cbe14020c6c0e91322265425e84d9038206f425688490a0a14e4110818d02f609342e18998831b13640be899e83170bcc4cc417d8fb221bc18e40f38052009c01f80ef01c603a401c8991132a00f400180f30dbe2662092c4e90d1903ce4c888490a0a06343ec84f512be21bc40540e981e6264a071c039007a00ac01680e3063e00a4015803901c600b4077803f008200f4001802704a60494074899513460c4c4c884b7037a11842568997109221c429c818b029e13d410d85090e0a1a44344819d02fa10b4126846f0e3e266c4ce83230826101432d89988317265425b899301ea09ac4cc89a1031626540de85c3038212b44cf89670e7a135446b865703b10f964cc85bf0da10c7e4c8884913320c7c2b989a0863f12bc4ca431993420cc41ec8494862324941db430f8e7a248425842c7864615e2133c18b134108864cf83190e3e248c187421b89ea267c188896708aa1c14344418b8662060e1ed849481d326444ca84b71092062c0a7899513460c4c43a89970436) (ReplayFast.packedGroup 6 0x178c62744438862178461c443188361774612441b87da176c60743ed87da13ac5fd43ed87d613345f643eb876212ec5eb43b187220ec45e142a584b2004c1f782a4872309bc1c88bae879726640bb850913290e862e4888304b616742c283ea826f10c409b4303888a0c0a147c443051d09fe13f83ca854709fc59d82a308362d42137c27f07420fb459e41c184de07022f7c26f0bdd17b62f685ee8cbf369c6db465d9b4a36da31fcda71b6918de6d28db48c6b360c6ca46339b06364a318cd5107ad18be6988d448c5b34bc6a2461f9a62350a30ecd2f1a85186e6838d1c8c33337c67a461799c233d2307ccdf19ed182e6708cf68c0f0ecc66542c998860b22302cc450591180e60d8c2e8bf3306461745f7983630c22facbf31809002e0058be287972cec1d0427f879609fc58943cb961e2c9a15ccdff05710ebe6fe82b8873737fc70143379bfa380a155c2ab1795002e155800b17990ac619b8bb0855717d41cd83cb075e0ac41558b788beb0cdc5da45f3866e2eca15cce01057104ae6f9812a8383378c0e045ef9bc20702296cddf0a5909be6e0826e8bdb36fc13743df9b7a0f7a26acdbb07bd0f5e6af83d687a335741e841299ab604a426a8d66825304a46b945eb9a4217a668685e799fa1796673851399a2137e25f8cbc8767323c1d943ad991a0eb21d3cc8b074d13666438392897f0f3c26c84df190a12fc64a44df89be328a26cc4d919610b2662a82c886d7314c1b5436198a20d82273cc4d06bd0f3e2f183cf09ce312c2898c5a89cf139c63445e3986a178661085dd9816176e5fb84eb97d213365e984bb977e0ec61c88baa87432d3c1514391883612ec1d883a116e22d341c844bb899a2e7220dcb3907db2c3c591429d954e0a721c6caa505390ae61f682b9071a383215cc2b91c290fb61f6841b071a382a20dc2b91c2509be1378dd108363722137c26f1bb10f7e1ef8dcf0836371a1efc26f1bad0f5e1eb84d51ad50f5e0948d7687a30f4426a8d6887a304a46ba43c7878e13546b243c7825235c21d9c3b3078e12fc64e43c789be32aa1d9c4d919710eb61d683b3097e326a1d9c4df19510eb626c8cb6874f0e9c1d684bf19310eb626f8ca6874f136465a439387260e9c25f8c96874f137c652439389b232ca164c2c90726144c631439389ce31c21b5c3df06d6144c630436b89ce31ba1b0c3d706c2144c62f436189ce31b21afc3d106be144c62e435f89ce31aa19bc337078e0ac45ba83ac866f13345d042a385460ecc1d3839316e50a8e2668b9e853b0dac25d82a306c20a741af84ea865b0cdc4cf832d110a2672264cdcb07ba3732217c42b085e0e144cf411d84b605cc0a0811c88eb00043b087390e2d01c612c807700e1115e4cc86f70d8d023612c80ad011a01c221cc9a30826115a219c25308e90c7e12d84c8863b10cc4d142e191c2238c18f831c859f0b844ca40f5800a0b3a021c439134500ee4c98043007603d21acc359133902ae13080aa8bb318644cb4405880a268a1fec3fd1345101e20389a286e70dcc4cf4007800e1c322e9c61b132d174630e89968b8f17bc4ca42e785ce266a2dec0010e2d09ce139892e8b7722bc4ce45b991aa267a2dbc8dd133d16d646b899e84eb09d44b645b391a6267a2d8c8db133d034606889908b5f14a44c8452b8a5626422d6c6cd133116ae364899885070004141435586aa26722d4c25b02390b96172899a85d30ba44cd42eb85d6266a177c2ef13350bb6176899a8b4f09942dd45a584b201c206ac0d5132103360668990819f033c4c840d381a6264201bc253006d06d60da899686bb0d744ce435786ae26721adc35b13390dd61ba899e86fb0df44cf437b86f6267a1bcc379133d06c60d8899680d7000c03543bf877e26821dcc3b913410ef61de89a087770eec4d0457d84b615f213cc00704f10f061e089a08b4722c44ce4597916626722c7c5eb132915ee2f289948af317b44ca45778bce26522b9c8b5133909de13b897c801300244c04571926e268a2b7c6cf133115ae455899c8ac324ec4d145559272268a076c0ed132503ae075899287ff0ffc4d145478a8e264a265c2590995150e2a189928aa71b444cc45498d962662248c6c71331114e0048452872b265431489090bd50e2e248899485630e541c58b5316aa2d2c5a4827b0a920e2c5a9827b16922d2c5aa8557166e2cec5928b0d056115264c88101166a2cec5928b0d05610e2e1c585490aa60e2c58682b1164e2c3c1b584bb05460d8414e84eb06be2a944e18aa68aa70e2c5908b25161a0ac22a4cb1f164a2c34158453f9a66053c69a402993321b7c014453d854e0aa4124453b932e05cc0a082b28a6f20cc52888388a6b2f3c3158bd08a5f21a43ac879c88f30cac12440f181e2264a237c2530eb6128c23c42e3932e188c1714411932e1044237862704a113ae2758ab8838307046f5452d838237a21c5c38b16810a8e1518ae4897712ec5794527840e278c1054523983a1a7460f45219a66206469a451d983a1a8c60f45178f0224344ca45158eca20d2289cc5904d6315a287cc2b183a27e460f450d99c61eac67240cb932203344eb80ca8a131b6436443dd92460f744cf44a7828e0dea02cc059094e264a283c79d089a1cfc1bc41b7836e265a282c26b0dde1bc44cb899307d2015c15945038286)) (q (ReplayFast.packedGroup 6 0x368c32f88550e291d4e26487528e9f132438a46318e9e18c21e3c7fd0e9e0f1a094c74f025117ce3a885f289b30e0c26c43a787060e9a218c751053a10c461e43ad87060eb2303c3830c0d0ac63a882b085571d4415543cf853a0e0c3a883cf1a450d7e3a88383053a0d7a275c751053a13aa20dc751053a106a221c29d07061d442214393853a1d441c1839319fd0e4614e8751072121e614e8751086230da1f5c751053a0faa1d8c751053a0ec2137c751053a09ba13dc751053a09ea1f6c751053a0fb460945f5801617d22f6c4c90bd9070626481c08bdf13242f743df89920f7a26ac4c909a918d63fe86348c671ff431943d18e9e0f421ebc74f1aa60f5a43bc7fd1afd1cae3fe8d8085171cac145899a90eb2674127823905120d5a432c3db02860aca430c103049d06e64ca85c7145a11520d8c1b113da06e242ec9a107c605d424a485b894a24843ca4859983a091460f48579336020c20e82e48aaf2d2c2ab8b4890ab36c46d982631b323672428c99508fe20fe3728576907b36a43f98daa905f0a743a883b1031a0fac29a8bbc9057217c41f48198ebe210c41a40cf9322033c4e580d28927124c23d829e902f051c0db481599ae32ec66148138992368c3d6865f0bde1354407c12b0a5a046c3fc480d8d1228f4343427f8de2195c13f48038eae1d6c126439991d20e644cf47f78dbe020c4c8400b8ea22e9c3fb800a8ffb26846bc832d1af51d465b6813316dd132626489a087070e0c3a8899a8e9f355c6aa874f10aa26423fcce0505711fde15882aa8feb13bc26543c387b20f0a24fc49f0d951fce481890104a11fc6182830713591fbe5a58101169107f60fe85b083e7084c0f98806817b02fc05e82e683e3083c0f8880e8fdb257c4b484068fd7084c0f9880e8fd3212c41d47e78b0215da385c54702c6150a274c4e90e151f9648787de8fc32654486858d09811f7e11b899c8fa70a1c3e7420d8ef608343bc47cf85320a0a2adc10905fe093a0fec1fd0b6515662ad8559135d1c8e224872304a11f1e4cb86230b2a0bea3e1c44904a21c9c3c046ed8dda1e02165c2cb049d1efe4ca86230b0e0b3c50d85c68f7b0f144d647b58c460942396c8050e5a203c0c382508f6713d440247af9b46197c38a87ad9b6236cc2a58d971b391e6e5e781cf17a10e3660e86a7183d0a8e29a8bbd09750496224847d024909fe277868684f709fc13d82a2853b0e341c5829c8f2f330c66b4793979e18f45e84433894210ca3c8cda9120636aa01fc0d1007e0332150c99f054227fc1bd478f932a161c31e85788f17362c6ce47838d5609423a5c997044216843a5477597ea2ff22e8c9970b2a1a3c0e185d08ee730743558c1e834f1a340d386868157022c05547718f3229243cd476b89361e623b3cd0b1a251d5602581b08ea7267c6cc854b0c6e36846d887148ea332041458c828e9f35543378d56870732043958c8287030e0c1c0474d901e061c402457f8afe15f23a5c1650ba11d1634a87448ddb286c3bf410f8d2e1bb2085cb4b1692042c087824e8e9315f41264747889626523a2c69b135d1d0e6958d3e8e8334fc6a6472f87b20f0214dc29b05051cb6398880f04261e7a392c44904a21cc43cf47238e4e1df20b5c57702d615e2390c90d08791c766c787199b4236c238bc2b5049d1c562f684d5025614b419b811b075d0e061c089ac8e271a64128471197fa3042387c6450af50ee61dc89a08e1b129418744c3932613d440581f90986151a385c6990d191c2634c84ed0d19090e4c9886f132613d4252854282e32644242877b02da05c451182428e0f1c9c3dd877c82f3121c3bd817908a91c162ca86970d1d06ae0e981ab0d1d1c0e20c83fe879b266c394894f07991bfe245890d0ef11bee27884ca88bf2644427848b1322137437285ae87a70f4c1e283c08843168427a89670d0d0876210845e82db05c40b6852a8433086410e82b28df31b641f246f58db21b3436944758e4611d20b7c16f0af51bb62cc868e8ccb16fc369411388921a943324111822604444d646eb892228e42d646e389020a7a2e4c5cb0b920932368c997123618a42ec44fb89f6267a367c267132d1b362e285c304991b2e241829e8d93050c2d446bf8b860c7a35cc25108921ccc3cf42118b2e08441a046b79102220c12646b58e3e16f2359c9950db2112c2a946b189d21a64357c691146a1a32354c8e511ce0942351c9950896062a23cc32d06420cc44ce89430aa9021e043899081df265c077845087730ee44f683c086530ca423c42c7858e268a34ec9a30832079c201407b9336106403d82e68acb15944d1468583d607a4124467f934610540f283fe8ce30a1c141433986760ce412440e581ca267a337c30910a2266a334c0831335199e443888904991996263869f089117ae4cc85bf0db215ba2f4c9990b9612422f3cd891b350f1e6be8d59078d179669b8d488bc7343c69445e19a1e348a2eecce919fd176e65f8cd289cf32fc66c44d989ce1362289cc23186d14266118c3c89d70fb460644df97f23032266cbf918250fae1f58bea897f2eb45e3439187222f0225dcbad1781111622185eb1a71110e1e785e91a490f3e1e785e71a210f3e1c985e51a010e4e1af851319d50d7e1af84df19a90d7e221835f07260f3c6444443897e33021afc44306be) (ReplayFast.packedGroup 6 0x12aa38ec9510e3926a632786510499155e041899084df09bc13d8557166d269e240875f10921dfa24fc75f093d10863808420934b0d846138c3a8d3f1a7c2d342ef8252362a02fc2e700be0bba1b0c56306c113662b184d886d7158c1b546058ac61812164c56305910d7e2b1835e8727158c1c94211933a104c191835c83b71d7c0ed41d38b2e08440e98250917f1f6445f437f828e0dfa4c7c7e5041a2636245899484db21a41364571934625d43ec85708da71b6c36947759856143c2918774931710741014989872e0e64127432d865a26822e9c997093a174a322cbcf0c8a2f423dbcce30f6e33924c3cd851b1522d61cc88b48487090c3808992930b1d8c25187948b67267c2d98a5f0b71260e421875910751be632489990dde1be22e3cda91b5623d41c4428199c6339414082ca8af3171c50d8578930304cc1aa497f908608d24bec6d70dc226ba01cc975026204bc01c4955800a094245ac3971169238e04e835c815701f4055472b92ea238a11ac85f09c508be11a822f13590fc667183f119c91a6e34d899e86e705242cd859f132e267c1f483728d370fa422e456d8ace15b4270456b92aa1a6c34545639892095c62342ab8e560aac2ae8bc485570aac5ee455d979e2f445de89f117750e266d483891b550d062b58a5f068108162ae856304a102a610180a9040923ce27a88f2919f1cdc250824c85db13d4385410582120414176472f9086212c467810305cd0a5614a828288bb267c215845c8e07268c1f787028b770cc439742a591620a922cbc99d0b76291c2cb497b900a2954403496392c600224a5c997094a252a4bbc5211a7520760dc86250c5214c640e853092e3265431185890af1252e4cb87010441252660e8241183d180e4a582748bef180c2fb8c1d183e30544fc8c088fcf14ac0c485ae8f8b243c2a4463599c61f146724633932a094c01b824d07161f9a11bc237133918c6318863487af0f5c31a43a787ae18ca1b0c361074d1cae1558bde8c6b1cac31a43b38e5636421d6c3ad07060ecc6664865875a3322373c3ad198d0f466a783d084af265412b86e713211bee00a894881cf291407345c1932203ec45880d2893f170424f46cf82e62192192c3250fa511d644084748d9316fc22586ce8c9b1be44cc44a7933e10ac25342a5801a0a92199c2a7066513963ed86fa88df120c2374389873e0e2219ac3350d9106c60d88996899f193426784e509951bae37589989267193c2c085c30af9105e48784171266100a25fc5f3097d25b64d1841f07fd25ae242877e92bb1cf44cf49598eca210c41d433386661f3a4a8cd4d07a1252619c87ce928f083412849458b0a15f249fc99f11ca1cd42da45d38c4e174a11bc35706ba04cc11b8576927b18c4319493b84c6267a49cc90f1251215642a8521133503c64c980f1138e1312146c28b051921de69d812990ee352c09449378dbe249249ac92b092123ee47d8daa8a2b210c28a4931979e00f45e8492f979e07445e8492d80be018c10347b58c4e1ed2495c6570caa0932055c0230042006c11980aa90ab34cc17f8d348ff326746c28d8b1b46197c2f6812b0ff2046c296885509a924a63ee885f0a6d10b64cc842d124b152452085aa8e8334ac3a083d09247152c270899e8f57338c3d58ce4923f059c128491999c6280c67245e58bca0f1a2b7c9990b7e1bbc2b749158fba20ca456c8ad03b31d7c0ec49139b0e362a3ccc869094a1e62487c9791331242e4c988690a851aae27686ab0d1a28c434548ed89a2193447649099812148c482cc11184d20fe4ca848b107d21f64c88b2110f91c7626a872b0e39240e6d884d481570fcc0554233846208ca47ec37301ee0dea479c70b034e130a477c7d70fb60932476c7db09e6132a281c5030a0923a660e8c1f0a3a1ab44d747bd87921ef2287cc2d0a1e302460848e38fb2218c29b431d92b60c7223fc47f053d23861c6877304a111be2e0846e87470ea41d184508cd3021425788430cd122c605680af04910e261c4839d133e093c47988b091bf34fc46ecdb11a9a36841e886dd8e56363a13bc6dd121609da46dc8430cd2233a073c0e7106a1d7c28c48d9933e0f6c1bd4397872e23a44cf48d793360a2445e48d58fd61512076c0eb13ae03b2469c4f910091b260b986c8919f212c42182ea9183217c40248bf92be24fa45ec99b05de273417448bb80ae0b320c5c9990d9a062a459c13b025e22cc4cc48b98de21a1a043c58704a102160428086916b1fcc001824e8bd317a44cc48b38db21b342d5488f911e265a458c00304a122be39d85bc80730c5c42f876300710c3e42f830e836f265c0da89c5036d22b6424883491571d7435a489588960ef2074c2570405010627c80e8806b010401a81b49127266413586590dd50e1642f838488ef16fc23b48919096210c173454f8a9e2662447c04b04be0aca446c5bf0af112be4c8848b095d17a637785e8911721fc4ad893e8a9f1bbc2f544418a9e1102444c759109220da04dc2030136081a443c0fd01fe26b2255c9a3082612aa442c9a3110e0cfc442841e910f268c20c8405080e07941f7488587de1a72184c3090eb220ea43ec27b04de1fbc59a487b8b8a214e25086ca909b106417347fd90d220ca3d7c84d10a626ba38ac91b0f4e1dc2264c71509921eba38ac99d0992)))) (q (q (q (ReplayFast.packedGroup 6 0xe1e48883c08543267c09f8387054108c61188a4c8aff164c2bf4a5587c62174527849491d723ac6d44a4f82e60922526c12d041115862b08a630aa928d636d85aa93f7309c1b545b784f609bc59b89fb164115d62db8a350ae928464b38a1094431b9c5104551932212142a8852a94971ba43474a49925a093a515c7590c9228aa1eec3dd134129164c88b21136911c652a8470948733c430d4a3d89b213ac29189b8900320044064a3b8e521de244cc8990ef128de4cb899f0b421d2c0fec68703fa1a3a3c2c7590f0a1e021f8cccf0a1a17720fec18503f90a06140826107e128ce27988108b6313d440541fd8b6207f40d582508573238400187b0825704ac15c47058dde1924382470d90de1c3242dc73d10de216a518c4a30dc528ae43486f10d62112435c849b0899254e4a9860292c7219466d408d83d60232382c5950d2e1c12110c221132d1dc62248725093a1dc23a4c5c90e9121ae4b9886b12c51a465158690875f1adc455824c835f1f940d742218b92093425186ef04410cde19b83ae945b267c2d085b28e0b1a44515870494531d144ab868c944f24244f0436786da0d9c1fe4a25941a0ffa511c27b0975288666d8a1d99e2273a50dcd1f0bc1286620c8083040d04465a581111691103e211840e93bb32ec45a498390be260a2d9c99f12ce1cf42d9427997ea2ff42668278939334b469f48b589ce14344fb44d997ea106c4dc89c709b1197e6d488b51b5518161d987f91b42152c6d8865f13b90a96009801505490eb630283ac85930b241d646078c0a181a1cdc2c90c0d04ae095839a866f04ac19b461b9392186a50bc9c91a31273e4e48d1685570aac4e7436b98820daa4e6cbdb1399281e50389a28d8f1b1c4cc4945928a2652212c425134526c64d889a28b7716ec4d046fb80221bea156c765055927ee4fd899888db220c23643cd879a266a21ac43513211be637c899890f71d6c43d46cf8d9e265a35fc6551106167c35f4135826604d250ac8431055284e32b84f30dde0252508c59f117101de0f380770405282e03b80e88a5b14b46d548b989ea22e2504c41507fd0a4e149828290f30fcc1664075811201d226cc87909b127664ec8da891d723ac6d5456d98662782179cda91b5623c46d584e10ada23ac17948df9a3e349a218cd1f11bd0d862188360940f104c1f787128c97167c325868a93e334fc4f84a0582ba0932501c1c50b711c6631b87189403063426649ff90be26124e8ccef13a127ee37889fa93a71b744e945138a46309a102cb3704f5041e5a581071691042e5a58b49040a042a254c6b1021e09421cfc51309b10e766d48dab09c20e7c1ce84a88d8f1bc436347b787663682289c7c10a2511b6325846c8993338c67287b7099105a60b485ae938b335c4fb4279938a05f4613423d847a09e24fecc3f06d526266d489891b5527ee32486db0b5927e65ec89cc93ef33b44e8420584ca08124f9c1e503ce09224ecc9d91b5527c64a889da91bf18dc69588de93df06345ff47c1831a137a31acce319ca18d43e089ae93db331466b49eb9a4e27a667689d11a25279e3d8800511c127165ff89c491bf237c3a749df8dba37744ef49c59812242460889c493cb344c6c589e39a4e21da4f0cc3b06c116960c68bff182101d603a85a493bf36846d889dd89aa203a4edc6370dba1c6638c874e93b30e741cf824e93af12143bd47c7932e1bbc3e347f39b521fcc6d549458c4616242c7446d8b3e2512227c46d089d270e4cf859911ea16e24e0c63d036126f644380f0884b1094207c40f080917762ed85dc81db03b44c94987933219642b74873824e16a2208c2e3132e094424c841089bb21a441d416982d210ea1e6c4dd07990186030824e908b21cc00447b1983a26fc60f47538b32094227dc59909f51d4613082508ac7167c18f404980320122296c8eb11e226ba264c7b104a1102e4d1840b0846101a08dc52d0235111642287c9078f218c41d438393860ecc2648753130d0a764e08b0d137a158c1e38383053a1d442228d488ff3270c3fc49d593861322409c9c3102520be4de8b0d105d274e4e187528e9f270c3a745dd93821772218cb0d137a10c230dc9c10c3509c64e08270879f270458689bd0ac60f3a275cb0d137a13aa20dcb0d137a106a221c9c1137a2c342b1844287232c341c84879961a26f443c43eb961a26f41f543b1961a0ec213dcb0d04f506364de818c87db26f458683ec8beb26f42fa400b937a002c5f98c068257270c095411b9386046a4e8c9c11a05273e4de8bf0939b26f45f749c9938234121e6c84f079911ce43784a10f29113e239844f098d012602480368e27268c20389f707fd0e4e34b871286bf26f44e08b0d06be177448c8392901f270c2f7880e938f05f460447f3931209843f9464d935219324e2cc2917ea137a284c50906c1262e093898a86970d2c1a782e69233246466749c39bda25a46f749c199f21f7467d450f982e143a21ac43b143210d24dfc2450482093a4decbe517ce196e32d899885df34ec17749bb8dba36823b0c7610ec609324dcc51309b126de424875f106d26d65868993166e1fbc1d848099012296440343bb8fca0eea2dec24d11de16f243ec127023909be586826f10f926ce3738cda88e3266c42784dd08e126c62098327095627dc20349ab8fba) (ReplayFast.packedGroup 6 0x1b2e09781d90d952bc63b286ca95df01640298051061e265a515ca2b0de2043a576c9a10a7a1252575c99f12ce1cf42dc4aa989ea259c5544547932613d443186f10a8d1d463c987510c0915d62ba899e95d3093439b85bc95cf14fc001871695cb1f941ee83be95c71c242244ae18fca086a4afc96912be12d256fc8ef153128de4b38a3695bb1c243924a5b92d2296c21c4adb8eca099a56cca470efd0f861ea83e113592b5e3d4844c85a3268c3e882d08ed71ea43b54a3b908628ea56ac289056a0b9255dc9a308260c8c1be447b88f6125c14f474f9a2634b4317893d0c6e2aec3a7403980722662569c1291437286c69e4ad185f20e12365c5c50d9528964d18a25080502d659080bb163d02c605880b505cd219e4b9886711112b3e4ca86cd0aed2ab637783e490bb2684154885c950326841ed8331077d205e4cb83db102d07ae0f481eb0a7920be4178994941328244d141878326061c34446e38eb61b8a299c48b0dbe14ca50ac44908991f3615582b1174d1676098859c87db1f3450a43eb87d60fb20bcc179132929ee54089a294ab29ec4cc46a194aa2682123c2470d4129d653a89968d6b220435a4a9991020f3a543c6d9155928d654389a08a7714ec4cb496192c22662518ca99133113de27b89928b2728d44cc433b8676164a348c5cb1461103e20789a2896b268c25a83fc8a5714ac4cc408d85b20232195c6910d1d077e19581de924b24944cc4acd92f216aa38bc7171a650a8e15189949597007c00d860495930094010860493a726746c389d28ac30f4469d8d3d0a42342c2f045558dbe21aa0c1c9a3134215842aa899f065a060a563c91704e52b16050826694bb29744cc47b392ce1eca385c2650a7d0c0e3858250860326643668a5c85230c041818290940b0264127419983322812221c4430bc91c5e69a88550e2d2b0e27c880694db26542c0883e8cfb19f44034a3f89da201a354c28706ad08b6031805d045914ae2a48a3f092110ee36d852b0876121426b86a88203150c080854c922729b44ca486b932a16fc4b8408d80f20232409c6f1123a21aa18ecddb06c20ecc18e891310252b061e08abf92f22662357c7450c921aba55ecd2d0c5e24f431b85ed0256046c26a8abb9b62368436e89511223237c6a047df92221f7a2e6c5cd13312aae29e831880df2aac100809f00e606c201dc06f08a200ec12748af903e209c4d743cf8e3e22ba14ec3cf05390d961b2835c853b179414e8ab98a42342a14bc99f052e093a55bc90f0eb20c5a1f6c3ed13c1065642f8194956b106c4dc8ab390b21812042c085010612ba09fc99f049e08e409f48d391a61312558c02d01a512e642f84b8955f34f40944aad84ae1fdc10142b7856e01aa4aec3db12b92aae036809903612aa64318458954f212418d4aa58eca0ef2445c9430fb2222a551c7e5077903be0da814901de1d26378880c8b3b16743a4437d86fa268a550c90f12ea1c4a3ddc99707c6015c29d42bd8f761ee415e4a2d97fa305c3ba4513933e2484516405b80b6017417440a780b2129405343ed84de17cc5e289f917fe0fb4289818c8e73135439c45f1891624342f84a79883225e44ba8404938f268c20a832307fd25ae3d4896a8a5b14b46d447538ea61a4a194c993166e1fbc1c841e186520782350c6a10225203e4d0832107b60efa3cdccbb07e11ce62f7880f023625e419b46b58e721ad22d8c8630b6118165e78bd1132a14d44cb879b14f115c64d1895b0ae115be0e784548a1321243ee823488372c844c88993166e1fbc26c43619b3218144cf42798cb615ba0c6c26f0be62f144fc84bb031a09e45fa841b06c2271c2844a9f8cb61baa261c99312d213d42614a9d890e06e23ddc7450f760af24a0c1270a790df62158400852f08e414b837c85a3268c4a086670aa90b2e16882ca8113264c1f9824f011203c2471c8e306a901d603a82488f1f1f244c1407593e622c403a42cf859e1e3c2284a9b825a090410040a7814e0aca54cc6df0b551836135860c952f02bc01b4a9590c6130a549c1e318112a463668924951f09c430e497b90be25ea546cd9706de3662545c65b0b552a1e0098017150d2a2636788b0950727cc38149618de22a0a422c9611089130e38584c2950f0cfc52a4a858f92260a541c6570dd5282e36f8a0b132114ee12f853a8c431ed431046418c8218940db46278c4e163a540c9f3141129fe3f283c094fb24ac45c487d8b3e24ca428c8510499029e05381b4818b031c06241df83be21f2062c0c50401078612481e110f9213e427848b0a7129ee36f85aa843f087c10a820894f3072412741c7838e26b23e5c12913d634ea18ec9a30f960c72280c75f0a0129de04e82008c5704cc315857894eb097c23243158ec20c52539c8630a6d29c622583b694df1f941e04a4f8c921bc435940a182ea293a04bc097014206da306c1490c1a0aca536c2a3174d23666dc84d4827f04fc46c42d385a60942520c68914821a2a47dc8fb1b5101161c5804480e3079c0384a6b933a162447385a294d3196c2a94a6789e22012532c05900ae150a531c1e503ce14f2530c2570dbe033252ec6d9135216aa52bc84303b220ea482cbfd120a2782151c4bf13f20a8c4e644f78de213da43cc99300de21e2526c99d025a0824051835a8b2705cc0f2814310e5)) (q (ReplayFast.packedGroup 6 0x1f6c46047d590be1f6c419436790fe0db419684b506ce266c3ea89828ee3217c3b8498590be231c462898510092dd660487c0930b26841ed899707b2231c44188c3130a23ba5b9c6ef0d0d1a7e47386390d3d2dc624588490ef5283e490873d0f4119664cc86590921229660889fa8a732294454853884f709ec4fc89cd0aba288a4a7cba714450f361e6899a88e312fc5d343cd8e52253c23883cc8beb17d45074b6d905e2b542fb8b6916d92be634c8af8939f33cc4e74a1799e6285a30dccf30c3521966788a168c1721943054b6f90ca3372373c6e70c152cbe3738cdc86d730a41b549e198522782583cc1518591f363e68c0095d31f34601400b8f9a002a155c2ab18012b561558c02905f0aac00544cd905e133226fc82f09bd12fe4178bfe84df09bc25f45f384de17ca13dc27b097d28de51b899e907320e44d14aab95aa266a110c6570caa0882533c76115d10e061c089988c9b19344cc4a0b955626822cec14d0b390fb63ac83ec824305cc090494d8fae2cba30bc61713451d6e12b8b06886b10d44c84277929a09da365c1310d9513be36c8a0a8807100c4d144cb89de195c265475790c6299a35ac7570d691a463ad869096cb1e3c4cd4af78e7a1cb2489c8ef14e520ae3ae87d715311dd63ac882a8b6f265436c8af6859330cc3e68c0916ca16dc16489130ee9283e2fb8a0e96db27f41644a0f941e0b223bac77513f92dae13d85f296d330242918b2c8eeb300c60a877496cf1f345fa800b180217da5b2cc09001617e42fb852317ea300257acaf513292d8e366899493a725e442e8a068e83361c30f893d0e82274a5b0c8490ae115e62bc899496bf264433780d0931b2c3c0db45d3932e24842e94237931a08da5aec4c7135e245c3cf4b5b8b7e265201dc25d00751cb64e8872c91a70b3443888d296b325245734b57814608225aac44915b22cf24bbc6ed1329097612e82690f79252e3be877b051622423dfc5e312ed1aa6354899c8eab252c4cb45a992ea0c5a09cc997039e265c12f87548243048409c833f0b511886431883a82ab26543da85bf0db21efc128848708c6115409987e506a905460aa81510dde16843104845908a268a591c4f510c6201250dcd0b0bc6286a55bc3350b5205242d949d196461e523b8c7590ee124064c8848b0fcd1ac632486f10d610e5e6d48dab12020e5c2da899486fb268c20a832303c60df22edc4190813100c55b83310811114e4fb89d11232176a1f3c08301350c3618683e708a52d4e4dc869b959619144f342a3933e0a6434d4205840a0a8a5a8cd991a5618bc6a0893d12a20e0c36e81290e3234ec3c8853e969f2434391455b829e000c2ad4af595ea163a525c943144927560498a4b098d1fe66c28d8b0ff225e44ea44e390d2138a5a6c99109ae12ba49bc93713312d2e4ca813b025e24342418ace92b725a44ad84b4923b268c4bc81e316220cc44d0484586622c4237ec91d0dfa25cc4224113894a044a5a4c9950dbe2662517c997177614d459c4a0f945a27f241cc7c90fba266c20c84028ae7243c41c456d84be15b2201c403141e10020e9c99d03a606fc51785728e171c2c38b4b0d961a34ca5a3c15b15f9230639e88c081bb037406c889080f7266c16c807a8c2f105419184048c17182c30b891919b52d162cd8a7c952730ac5498c14968725a425e494b9242252a5a0c9a107c62bb225dc26f0975091e27a811390de1532049c7a70f4a091c0498112871b21243ac838c95f31a5c23e8af8871b0e343b98b3c964f25a45934b3f90be222259ec44915f3275c3e148e5942223ba2d1c99d0e4e23942d1451795f2145a59dc96b0f52121457c443b91de2c92170c2e108752ce65e289f8921330cc4fe45a38b4626722b6c9090ad911de23b89988ccb1bbc332439582660e52599c3dd07b6265c2df85d886830d044ce4b3193321bdc1f24b2f90be1cdc402480d8e0213d44064b2d982a30aa595c53104a12ca6276880a840f1a9c10349c591521bfa3a8cccf0a1a2712310c5bf0c4116d632287508883110421a4369865a05241b485b495af126c56b44358db610d2593c149045222e2592c84904692bfe57f89948607264c27a86f106052c8e0b3879e963b08541034a9593261bc427a8a94963713d443181f89633218c3d943038a8e218c0c78302962f085450c4b15826615da0d3c6f109ea069a589c99700ae265c0a183e9056511ce441885f0e7a299c35b876108e5023e42f808e94cf1f6c5334b11934610ac25a4285850a0a4a2aac55513292c3e31e899495bf09340ec8ade94b334cc17a8d34945f1c9c128461580b20f7430a82b28b4715cc51785a2906b212c2b8c83714b220d223cc32d134615c44ba87d908f12c364578d3489ff122c27f4b0b8936153221ac4d708692c261ee83be907f2654366890d0b1a20fa583c6d90fee262a582c76f0eda15da13ec91504fa12ac4cd49ab90921e3c42f82351336023c4d54445888a21244cd89ab078d072e0e589ac960726542e18a6c89cb13442724b018eb2136a57fc48b0aed2bf609781310ec2217c3ca4afb849a200c34847478e8e1252351c6a313312be6523877a95ef1634567447988f2267a57aca390af508ee3ca823b0f392bce4cb817500a229d249ac90f0dd50e063778934830b1a3c0c2868686b72674191838106b5) (ReplayFast.packedGroup 6 0x21fc4ff899707b60e1c44187611346099c0b98b4704a61c0c51d899a81bb13cc0c940d9832613cc01a88c711861adc06e86b700ce00d446388c311020cb406c86b7121e266432488b3132903665a380d881bb27fc4cb40d987721f942db899880cf064c0d7887f134606044cd8067121e00d44408999125210643b287a1032613e446388c3025e094c06e857116c22bf406c86b9109626440ae82ad054a020c21682af04920b9c397898b031506be27986b683170a3c14640dd883227cc06cc7650ae22d842ab80dc80cf06044cd8765006a064c43f89a3118e232446181af0316217c27984ed0f2a1e7c35b815b02ba094c110842b06e2106422480670cb627cc1fc80d9133226544868085038606f4448832b0d7615c2033c19309e61adc12989a107b61e84461887f065a1c0c0b98ab7132a019c0db81330c7a163a110c19309e61adc12989a10302266c43f8884831700d40c988c71186062a0d7c0350326231c4618997031713cc4ff86b683031f244bf4067865a1f941b383be806b00d4542899a806b06044cc819310fe268c3d084f30d6e00d419684b506e2094c38189a1132a120c486841909da0f64365818b113a1c9c5a58af5150e05943da806704a226320c5c19309e61adc4ca88830d96120c48681d90f121df20c0c19310fe268c27986b704a613b401a89a107b2220c1968181110a27cc20c8a6313320dbc1fc832505060f0414589950fca076404283410906252c2c484488303265444b889b032613cc35b888313321b2c0ec84830f121df2032c6df07c900d60c980350d02243c33c86eb132900d60c08881110621fc4d1890f0f42064c27c803500ca060435b890f0f922062032c99b00ca062c32d82a500e226420c5c90f0dd62652038c1d916c1019616c890f09f219dc4ca818b132202b40384035852206044418761044206bc13581810d6e220443f89a31332243c3d08193065a13b42b885150cb6192414c852b13421064425826b1332243c1ec8083132a1b3449b8549085a2a1c065813300ca019c1c583bd053e1f942c78165094600d2295c84913210a664d18253133209241f7829905060a2c4ca86cb090624343c4877c8a2b1bac4ca429193360604441890f0629081e1038998806b026c0db8035150a2c3c1288005049e24e449682ea844306bc13581810d6e220443f89a1121e25ec59b87a1032636e41da853d0522268c28a8d0b133632ec3b28c09186626645b5882f07b2351c6ee865b0c9219cc5fa8c1f055617e4596839b13fa1b9c20c82711a3e15c45b0884b13222c843f78083132a2e9c57886cd0906243413d84bf099a137c2a4842d134a26e4074875b0196330c45a84e7026601946c28b6f1a26273c2c78d271a5a24440b2862f12a20e9c36e87f90252088469d42918dd62652110c53f0e16188c01a41af83021adc43f89a1121e25ec3d08193035e14f44c282210eca15c415387651332265457888491322210c42584f9134601640ae80ed092214ac2a488710616196c12b8537122a10640418a190ff620e439782e705d6262c211828d00c60a42110c515133506be0c086b71102266448788c30ae617a4110819310fe268c0c086b7121e0cb444187a112f606bc2b989990b96152435145158f921452351c9990bd2196c4d18995150a266c20c8a87026626542e5890d0d96120c2ff858e8ae7060435b8253110621fc4d189a113321e844cb80570d9e09240ec8995121a1b2c54284831336106404282d70f12252a0d7c2531342266448783d909f219dc377899700ae1b3c12482990ae61a8c1de81af051622b43ee82828ae726440768871136e1f741f785731086266a4dbc283051607644cc8995121a1b2c24187890ef906060c9890f0302217c29b498593320ed4281853c92f713d40c947a1932613d40c946b9932a24345bf41c38b12070c2c74687841e084c3be45db87de14122e4c275104a208412845058856078c2ed41939106064c4c98869118a230447784a109ee26620c9c99910fe268c462888311021a1c0c988c11306217c3ee87c911de1d842e4899b09460a7c5078419144a243c3b78836892f12ec3e042078d9a24da0c9c9970d0e220c43f89a3118e232446288c3118220244c1885f11de1f743e487611336125c4cb8687134205dc0b98883118a260c3b088c111de22044ca847b0f92266c12987dd10be231c40489a110fe268c46488c3065a243424186cb0b6e176c20c8703010a10ac4a5890f14821e242168193040e1ae224bc50504d6097c0c38a410832289448788370012211c04987a1092e057455145058d0e220c4c289a110fe231c46288c312f61a1c44189851342231c46288c310fe2304477850506e220e2282c2b30a0a016457e497b932e230442f88ef10720dc4159805914ca2bf2343c97b16f61adc441876116f2231432d88c90d0e1bcc3458b77132e26144d0887f1346231c46088090fba064c4fa89b702ee265423d8aa296ff120c2db4aa3932a0214241890d12962d3c0de86e1012526de43f89a313ea07940f3885f132e268446388c3065a2e045a08a63121e2a8c2b889b7108e2644049808316fe1e825c0c85f0f3e024c423896f0ae12dfe0ad894a96fb013402780ea92f7231c462897b13352dee462898296f321fc0f189a296ef21fc4d188c51192196c0f18b729307))) (q (q (ReplayFast.packedGroup 6 0xd620b0c9a1064e26542458759109229bc0b0850b09da1a3a1d3c60d077e1f941d3816109da15aa35cc7410a162c32351ccbb13651a3e29888088cef2684193875900b21e241f18677054e0afc5b887e504362df4050467793420c9c5378b708cc722c404442a18b8601c20b0c849132a122c36d8161160606f40ec8946852f0a8414b466186fa17322c3c5870a7d14664b18518855f330c157465986da0dc4159416182ca058422a41cb9a6634d438582fd05ea072a2f8cb0d13e117664f78a008baf265436688508b0f18ec586454182ca05842bd4533966e150459a42f392460bcc21a42af96de0aba28ac5870af10d9e6d48dab11d60d9c47887ae89af01a415944899a161d3a1c0c1bd01e50d9e29684e109ae15a4299434182f205944b587e50af20a2c4c0428d851a265217dccc312a22dbc1a0428d8b1a0a32073c58d0be1022e4868b70805f264c04580f9098900a63ec8514801321b4004400b932a05d44cb8411001600a4017802b04a626640428925070229843ae883480531e3c4cd400b85f6039c0058175005e00ac129841100510bee4cd87c912fd00a64ca899d0052212c17d4029932e2664377802913390bee4cc897312de25d44bc87590ba6265c37785a105f6104c19384ab06ce29a404984890bae1dea2e9c7dd0469146640a89ce850714d44f783ec80672c8414c8b36805326644ba8979064e26540428a6114d2154c25584b512561f744b4873b132e16844b9896f10be1f1c11a85d305f60e143a6884104a220842af400b9a8e36e43c78d0b18662e9c158899502ea28bc56a89970a6a2eec1418b21097627bc28789fd001617dc1d683ed0c1609c401980291bba36644cf80e70822347c4ce850d18662e9c1588995145e2b544cb853517762c8425d89ef0a1e27f42a58d87133214645b78cbb1985146650e8d2b0c5e24f431b87391b62368436e89511a7e2444689899d064e146465d8cc28a3334d46998823132a265c41487b5104e207c28689f713322eec66b8ccf07b227741e886f7094a0bec36885d9124e25f43e2857914fe067c22a8487029d0fb629a8c330df20fb2246c17d1349115e099857887db2fd40c9437986f204a2141c999050625e44ca899d02ea265c4d589990cb61bbc03243a78fca1d642638b708507217c4444029933226542088975074e00a41418761062d0f464ca853518662e9c37c841a874f26540ba8997133225d4017802b0fb2261c1d389910fee0c7453043a78f1e266a18ec85f06110c5621384231359039e4cc80e7134625d44ca8175130e265a168c995121a25c43da8a9d04a1039e4cc89a3132a00bc015825305a214643f180e71336268c330866312ea0c52168c995133200bc0158253063a268c4ba87d910be0e1c4cd83ed05a1039e3fb8a611096039a1c3c6df0cee264218ec02b005e26544cc89a312ea12344ca89990dbe26444d1802f00561f4442f831d0cee342218ec5211a3e19646198999132a1b645fa8175174e0ac45178bfd132e14d45dd86df164212ec0c98ad5145a27f44d189750822115c20d8cc516de344c6938d3b0682361c6198ba7056226540ba8a2f15aa266436c8bf5145a27f42fa8bfd132e14d45dd86df164212ec0c9860b134625d42088457083633145b783870a42347c30e83a707a20c746a38128891b266c3fb8a611096123233bc7f70612298232ccc331332265436c8bf502ea2e9c1588a2f17fa265c29a8bbb0dbe2c8425d8193134625d42088457083633144ee431d933a36e418e45e981062132273ccbb09ce22d44e7874e88f30c9c23c45cd96d22fd451645cb99862cba2dbc24d11de1cec45545a7932a1ed41288573890e2bd22aec90f1065155e36288328a931f94407411d801e1a1408e444188822642295c86f0f6503ce48080f28a2b21243ba44a3998a139a239c6ef0cb10de63df8a1a86eb267c1ba8a0d06f10bb64c988630de20bb2051c0a314ed087610e8a4a86ff0f6c1bf441182ee17344cb440791ee0942032c06513310f1e61989fc878336a447f8daa870f290c156861a86cf1c4c1ff84070cb62d0a1b0ca230f810d0669f8d2b055f28744e782ad9232335a14fc9970dee16fc208429990920f1a148cb7113290a3e346860d14810a364ca890d15fd0a0e3318a5484df196c1358490844309bc4fc89cd0aba12ea0c0cd851a5618bc49e899d1b32349c4888abd12a236a46d5879106c20e640c041c990be1cb20d7c9b90c0a1f020c9ca01134a27840c5c17d16e906060948ae71a7503765d3827a81b32e9c26f4067849e07242bc4035806a231446184731a3e21fc4d18067121e2684441899901b21e840c98db91bba231c06e8c3317ea2cdc5b582ab174e09ec51689fd0bea2ff44ca885f199e351c09782530ec627fc57e815d062a15c448a8833177a266c685884b0ff610642828d351812249449b8c110fee264459082e705d61fbc26f81030a1a278455a861912c633141388a1d19ae187469589f71a7e344c4a88d2707ae34ec09483b30ff20a1c1a989f3150d037627986b680cf268406e86b7006a231c461832d10fe2324033899913fe265c1ed8afd00b22d1c12988830ec2064c4d188c514be2654364847b070e060432d81e309da28ec4cd888506e22d3c0e185890d1e169c13589c08303019c19689a101ba1adc01a88c71186) (ReplayFast.packedGroup 6 0x37456a8b69121232ec6618d0b055e20bc2fb83ad0dce09c42918c090fde36e432d8d9914c628d418c83b907de1acc1358d1f1a5618bc2a7833113260c941e283c9058e102c05088b1084e01344de454f9b0a24f45a88d271a2627741cb84c289cb265436c858d169613ac4cf439795960e5c38589f087fb34ec68f8d26875f1e3c4ca890d0b1a1b645d38b4b0a8214cc1fe8d471bba342c6678b37164226442f980dd15aa2da44848cbb1366143450e882f0bee0eb43738a4313262ef40cc8cc319ae27dc6898d2d0c5e244442f852318121fbc6dc895107ae347c69384e502520ebc1c144eb90be0ebe35f873d12ce23bc40284f3075d139669d8a1b0e161e6c56584c2899f25540334277908e09da261c4eb186626e223ccad515262422232cda91b5623ec41e88ff0ab110c60d38adc879f25446ee89da87230a8c342436193de12fc1c88ba90a9e2ef213ec8ef09ea259c5548b1b03360e4c3a9416182c2267c4ca86d90b1a1afc5a5885f0e7a16b44b388ef049a13cc40242238c9213b434c828e843b259c2798982833723bc26741818dfa239437884f512ce1dd451588471082245c35741618f1e0582003c6d50dd21a54003416193360ff44d088451322266c4ca890d0b1a1b642a08b4b02c21fbc6dc833112be2c842f98ba704422b545b48c0910be1d6441785f70a662ef46858d4700b212d40cd83cf04ce2a0465d8607030230cc4fe86e704e20fdc59b8199055e330c10e8331096a109c211885f132212ac1e48351078a0b6416b87dd066a221c4588249061200b4067421d9b0a087443e88ef0445060659085f3105e2e9c1108ad50bee2da44cd89950db224342c6854116961d640b0819b1976181c198895f181214cc5de8d0b0faa0c0c1b08b37078e066437382711866342c65d82af198626443f78db910be351c590827d03010ff63ac85a887ef192437881a70e121f0c128882d16350f3e1988173079d0d8643e85b68607192437884f5129a1bd20cdc3311336257c59085f3174e088456a8b691812217c41785f7132a163436c8533177a15046858d4703362cdc1e38199075a182c1388c33060605cc0ba8702860700d4198899b096a109c21189910fde36e46858b2104ce2a0465d82af198608746c284ab07920d441e287dd01060b5c19a888706120fbc4588ab0843b347c695862f1b323774685893d16a2087469341819a3e34ac3178d991bba342c6c28181127a087668989dd147a2b2c1cb870b06c10586198895f10be19244c986f10e5613d40d3868d096a130c181819b0fba1cc410e84ab02c10f3e0ba870286c3377421842238c92168c39e83930e9a12f4128865904d6043a0e9c649128625d445f419b8c921bc40d388b90e1209440cd88ef16350666590822113221fbc25f8c33144d058627a83fd12be2c441fb84e9100e0e4c11181d2810f058414886491092268435982670eca2a043f284790db623b41b0878f164a266c3ee87d703321f944c78a5b132a2c0c2eb8709010d06664ce8af9065606642a9436186c20a44014842b13420cc40f184b486c31e3c4cd420f932a2e9c3c9836082bf1e3c148816108ca264c431815f13360a4433b899d0ad6083c32d88451341083e1488677133a00d4232899309ca0f3c41f415f8c92259c47682ed09ea043c54a8749095207cc47287d711a206640af815b10121b4c1078609905a1dfa232c29102c21b044cd829102c21b6c02c825f0cee26742b589a10d262114232865b0c12154a360c64912ce043c384884913420f6c19886b3092a0efc3b287e508f2263c12846778cee266a148c78f05211ae66ee8488899f133c12646a3830a0942349c411051911062298d12821f259c087415982b211020d2c1a514051a3e1ee83e30f3d16b63eb86b4879f1d743eb83ce8523058436d829112f22d840af875d135216b2148c84905221f6c11a42918522267459287d7107d11e60b389d6852326844cd899f02c219dc32489670d6611e4384810f0d1e1cf43ac885f08921e7c57282908d1f268442483e304360edc3f289950eca2dc44c7891e8cef26840148b250c9f1f744d845f18b321a4a2b5c65312ea222a299c9950bfe22320b0c1610ca2193c40186c116c105860b08979167d0e9e6858a1c86cf27dc50b402992ea00a21a0ccbb1365058642f8889186636e44d0896f164a1f6c3eb808f13461e3c4cd88490ba6342c6ee875910ce351c2868d1f0a662dac06e8ae904d6265441f848b133a26c42558b6916da242437886e90cee333c30c82710d46287435c8b250fae1f6c41f8d871a8e14343c78d0b0a662dac06e808f1346266c42485d310be22246198995133a26844d88ae916d212ac484826b0de219dc66786a3143a2db430c82711a3e34ac317893d0dd236e44b78ddd0eb2219c39e816107ba0f6c3cf89d11b2e1e9c1b385f082c3217c4d0878f1336023c4d188490ba62c943eb87db107e26744d886e9064e2654444896f0d86219c02c83a710ce023c4d1885f164a1f6c44486c312de1f5c41f899d0f1e266c42485d31342296c4d886e90e7a0584685850d0a662dac61980dd16da09ac4ca84ab0de219dc667861904e22ba45b489090872104c1938d87091636e46ee87591a8e347c36d83ab1976142c1a089b3161a0d9c50e861d1a5624f469f89510dba1c646cb836303ee)) (q (ReplayFast.packedGroup 6 0x2a0c06780df162504164cf8af30209019e03389950db216345a584ea82bb2654243870e80cf264c4d08129150a266c4ba89a312f2267c198885d00ce04163dd808d0545019e42f812912f225d44d189a1133e0cc442e8993132a2a144cd86d90b1a2d2c48680670b861b2421d88ef054e08d4184816b04ee25cc3ac80670d8604a44ca86d90b1a2d2c2e188ef046a21040828649121a173c0b787310e6e0e4c0cd815d065505be2e789a1133e05dc3ac899307c625cc486827702de050c0ca81b70c821a1c323863d165505be4d08a85133625e44ba89a3133e1b24153833110ba2a0a0b5caf5071619a454189f3019607fc19a415d895a2d3a082c649132a24342c686d9087a121c38f857b159e190c07184f31451019e32489950db2154c4c98975134625e44ca86d9051a2684486858d0252267c2bb8a850716217c198885d00ae266c13586cf03ea26544d08129150a266c4c989751346267c198897910ba1b6414686e900ae09ac367815d07de2e9c1588b3704f62b545b48b21078e24342c6816b033219242bc8cbb19862dbc685882f0bee0eb430582711b320f8c4b98277105a0714130869909da05bc39f87ff0f0a0a3c345828b02920dcc19983750362109c21180a103a2073c0e6806700f21fc408241c5905a30243ac8649132a26845428d0b13362ef44ba8ddd12f225cc6dc890d174e09dc6a387c3107a1e4c34b8591038a0ce449984e71b0a296c44f868b0dda1fec30184c682bb265436c890d0b1a15dc1c5828d10be25e44ba8b4b11de0c240ae41f5861205720b7c75909da05bc3d384c70a62255c404416f93460fbc198878105160ccc541415d8106032c0fa870282530ff43ac885f12ea268c4bc8973132a1b642c68b4b04ee192452786f109ea04a44b386bf0b5a1cf456b815d0336113c2f8846882530ff4378899512ea268c04386490a461e3c685899b0eb2217c2868ccf177a25e44b98ba7056220bc36c858d1696243413b8609181232ec2fc83af0b8610ec4778c331642060c11a839b044212ec12388410c322b541388b6913fa130c0b7846502521d446618a2713de1e4c498838308d10ebe3788649132a1b642a9438392ae13a2094c9791342293c4ba89a3133e2a041ed8d990de21924685899b1bba36e46a383af1a26361469689110c5e254468f86310706349c0948d3b1a6634d429f870b05ea0bf434b804b0656052412e82b282df2654243816e87fb1d6442f8979132a1b642c68b4b0c920ff44b386bf0b5a1cf421d88ef033609340c1823509e61e7423e8b0508921b0c2f843fd8f1e266c5de8975133e24743248ba7056220bc59b827b15aa17dc4c987ef0f1e342c3ac885f0a1a333c4ba8ddd12f225cc6dc89950db216345a582771a8e30245b48cbb0c0e186413883fd0b861b0c21d88ef18662c840c1823513fa12fc42084c3144e330c3a88d131a5a244431789510c620e0c0948a1b07e20ce43c98645126213dc2344609923a267a27bc9570e110ff6685850d199e2e9c158882f166e09ec56a85f716d2181c30c82711812264c6ee8db9132a24342c6828d02d62c840cc83c702c2330c3a88d131a5a244431789510c620e0c0948a1b07e20ce4565870b07f90ce64c987ef166e30cc51e42a3933e0ce4151824881cb0c5447e4097911e025c12740879326218c27b83f7010e03922ebc7d50ffa16de3eb83008b532cfc3c78b2512f2193c4cd44899812148c45242ad8a1a333c4d98a431b3226742a58d871bba330c3a882ad0912148468f87408b471d6459d43d5878a0f541df447f8b8a11fa2b5cb37144619945de40f58e661e8c07a454f8ea2279208ec33f023914be4258b00878323ec1e082d508c9130e65d8ccf0a1a288224dcb210651113e227852e81b3264c3f78b3701b10fde32483f68923289c203ccc30ea10fde3788934877725e4540427792de09da0aec15f02b90e7e604839e872f2ef41f543198b321a7a181c7930c8a0c0a0acc15702b10ab643282ad142d0586667896302c107ce60f86a71839074e60485230985060e072815d1342268c3298975079505862868a1c82bb03944d189430ca625d43ec81830eca16a20adc27311f2101a072c16103c6074c24d81610632267c32d81d31342293c07283e312ce13d43788a1110c612a439a872706f61d943d9827d03e605740ad860909210dee24a83bb076e0cb42d1431983a603940b089a1149e298c18c40e583a6058432d849b09422654072899f0de21afc13e430392aa1812072c523164217cc5d3822115aa0584549882f181217e423c83ad03a612945de84bb143e126c66789a1149e1bc46dc865b1322099c54087650682183c2868a4301ca099c3e4895881cb342c50e872b01ca1ac44b3810f0e4a233445c40e58eca36646ee8d0b0a1a1f9465d83db0662333c6a3839713362654209834f068e0c0c4cd84130de2196c3ee83f906120dec07281490e7e0cac0ca8697029e020c17243038fda0fdc3ea8302872f361468f8d2b16a218bc693893d1a2627dc66b8cc3072e13964f78c33144d0ebe6a3872b0d71074e0b081e302c201641d789950db2163448685330a8213945de89a1132a1b642c68b4b0cb60cc42a789a107c625d40e9866704b20f2c44986cf15d9153e2758ddd13222684542899b1a8e0cc442e8ba713262cdc0cc8b210be6) (ReplayFast.packedGroup 6 0x351c6c387590be220ec56a866110922c84238808909120eb417e80f1012f25e42868c0916d6148c2748489075a0bf466789631486347c2f340799326268c4d0899b00f2025c37c8104812f26844d18993133601e4046810105ae028468f87dd10be333c033899d133e0f6c19384a708ba1cfc2158c330a96366459b8b6b0fde351c36c8d0b1b0e16a43ac850d164217c441d8ad509ce32ec1cd861904e236e404b88550c3a2e9c49e83af0c6e143c26689fd09861d0c4a889bb1b62135408d833712f204aa04bc99f07b6051c47e825f027e025c025854503761db43b7856e8203019c4ce807906fa267a03cc99f00f204044cd89a113460b5c16c86490db205744bc85aa82bb02844d18a0b0a06154a080cdb9199e01e468f8c09166e2dac29184e9133e019c4ce854b1b32264c3f78d471a16361c284850d0be22c8456a8b691976181c30c8271174e0ebc044848901e225e42f3404985ae0b64050899f064e0fbc4588a0b0a7a0fd4024829681e336e413e899e811330cc51340798c9226844cf899300ce267436c899b00f2006c01080230202015c07882870df2154c13586cf116202242fb89790b5503c64c9805701f219244d08067133a266c4d184130db2016c19986f90aa609ac54480f08203019c4ce8079197621546dc8c09166e2dac29184e9133e152c6cc89930fde351c6858d87199e14342f8837515aa19844bc860702de1864590827108e2347c2f3407980ce26744cd832100f20a1c0808067133a267c4d0899b1346192419386d912f221742fb801301dd04066858067133a2cdc5b5899b0db2267c3248ba704f62b543308c090a4613a465d860700f20a24302856b13de122437382711b72152c6cc8d471b0e30cc0b786f9144e2c845de8cc3055e0ce445a8d131a3e02b62798d27127a13dc2f4407980ce267459b8b6b13361b644d189a11326267c3248ba704f62b543308c090a4613a420983211976181c6dc854b1b321fbc6a38d0b1b0e22f40ae807905ce347c18280ad12f230cc0b786f913fa2c845de86e7075e09c45138cc3055e13cc49e8637099a04ac08d84d51b6226ec4a8874309d634d469382f91a261814080415d8666192456685f6815b264c05689a3133a0c9c20984ab08160574026855304d603c407e80fb0f7a119a2fbc0a11346282c2818552864314346678067133a2cdc5b586d91342264c4cf8ba704f62b543308db91812148c274854b1b321fbc6a38d0b1b0e32ec303861904e217dc4cf899b1a1625bc4b9897906420dd22fbcb3f164211c468f85e68643145400183208be309ec5d343759346347c1ba45ef84f62e9a2f6c61d127a1d0c2f4c63712a2277a2f3ccbb1a16122426184f3127a18dc266812b023613546d889bb12a213ac6938d130ea2330c6198a268b5b2b54273899d133e19842868ccf13460c8c38989091a3e0eb417e8375055a34cc69a885509ca20a418143cf8c3a1d0c49e83ce8b1b163419b420f841e26e22c4c4cd066e347c2c4459d8256163626a811a85df0bbc0e045898e861c7408d454f92a2330c2a781c19b0e267429987ad09aa046c19b81c102c719742a0854b1b2d001e0b180068b0f362c29942fd999e143430c41c79a6634d438b82fd05ea071a28ac9950a7e091c28a45778bce36ba1d9c3b30c7d15661d98da28a831b7431f45338dba368a27bcd2d1a8113ce695862c89d734ac6a044e9905e17e2273c82f0bed13366ee85ec897f37742f7411b9bba046a25cc975134511a64ba89d288cb2a0c4d14455958a2682227caad1331039e37280e6886317a44cd41c383862652203c7d910710ff63ee8a5a828b05142ce43198b120c62090c1e502410fa626683af844212fa190c9950e16121c4ca899d064234cc69a88550e161c5c40f823902a6038c22a812d0fca0d621c8c30307d50dd66ee8523181220bc2fc899f133a2b545b486070c3209c43a08a1d136611e44e34373933e37742918c09105e17e44ce8ad516d2181c30c82710e8228744d984790c2d0c3643882cc852f267c1f482968603259c3248c09186628f45de84bd0dde19ac2a942a18ed610c2146c2870d0909f665d82ac81c734cc69a853f104e038a134c2710c3d091e29f86390b0d07fe65d840683eb113430a879e838b259c0878ae283631bdc3ac871510be1c1432482470336255c16a855908d1066e40687090c221dc20c1c6cb060105de3a88d1282df192447682a1146105ae37886ea82bb109c134830c8253212459e410186722772077ca831345037e42f87591429019e06f899500ce1b642c68b4b0b8623bc42f853681bf019c4ca86d91249021e3d485410f39019e4ca86d90b1a2d2c486897512e625e403387e10b7e14cc24385790bf618a430085fd01de021c415864c810f2a144cd8277010e19241958759057a0e4c06f874481df1d6425c864c81bf1c9c42086ec810f268c4d0899f0662211442e839080cf019c4ca89a102520f8c4ba89a30db216345a5890d0c92021c52786f109ea015c06f89670d7e03bc0ae827c81bf019c27a86f11342293c4ca89751346021c324886302522a144cd897912e61b642c68b4b121a09dc4cf81050662099c42e8765054e154c2e188ef0c421fa442088490306040406f8649150a266c1f1816b028606dc3238a29007905ae15389a306622a0a06fcaf50716))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2409f89670e7a2c241ae88e301b6270c2ad867c827f07143cf40ad8b6e20ca043c9671a3e02b42e384ed0d321d3432588ee8077264c02882530df2017c033899d134626841938759133610e402489670c9201e442f873d082622f408a80870b861b0c477810f038a0654402872d0d1e0bd417c84f900762c22043c25312e625bc37c80670eb2259c324885f0e7a1b642a9826b012e1f6c3eb88ef0b02167c06d87e50af2021c31983a508a2088c16781cf099d036e4b3873d16120d743cf8aeb11e2275202fc64913420f2c4d18067133a2684193817501b6005402f40e192a20bba06dc96f13462cdc5b5852300ce26744cd89a109562e9c13d84791a16130c65d80490c9236e46198b6d05fa09c436c86b30de61044193875913261fbc6a384131b0e028414388bd1a3e13cc49e8097105a036c3f283ab02f219c428a80e10e86071c2a740db83ee0d5204bc6e90de6217c39e8195107608944138b5c80f301244c989a300ce26744d0832713361b6403c80970fba0b5c06d865b0d0a2bcc2df8155061d036e588897910be14da04bc9a300f210ac4c9899b011a2684033899d064e01242098abb0e26196c0f480db133a02841da83a9012d036e55088b3028e097c42f873d0eb21f540fa813f15e629d406d824900b2098400084b108921b3412688c30afd036e0a3825f07b626744478af3102e08e4124837f0d52036c1438295140905563098552827f0c3c30985ea80f3019c4ce854b199e2cdc5b589930fde351c6858d871812148c27480791a3e36e409f88551976143428485f116422b545d383af01122da4244816112c6330c30382fd0e86290c3a889510c3a344c31885411a4e133443b8d8b0a6607043d6815c827f012439e885f00f2259c3ee874d0606019c4d086491b72347c0ca8c09199e2cdc5b589930fde351c685850d0a1217c45908ad516d205544bc836118661be41648489144e2ef430c816104e232ec6618177027d05564d1899b0a122c846dc8d1f0a462cdc5b58c0909d2264c3f78067133a0c9c2098d0b1b0e0f1c5d38cbb075a0bf426183af04e213cc044893d19861d446898d2709ee25440e08d8b10ee2abc69985e105be208c1f88155177a0ce20aec9790b3901e62918b3716d630242748067133a152c66789930fde351c6858d8700f205740118855197614342f88ad50cc2181c30c82711b72072c4bc816f18662c844fe84c30c3e11c449e8a2719861d4468989c912a21504266812b023613546d885331b1621dc68f8d26839736e46858ccf0a1a32ec2918b6b181213a44ce8ad50cc2181c30c82710eb2268c6c38a811212347c5d384c309e61d0c49e89510382362c43b8d271a261d440e38cc282bb3024033899d199e2cdc5b589930fde351c6858db90a1a17c456a866102ba25e40b78c330df20b2459089fd177a186423882710112058465d8cc30ea2344c68f813e82bb019c4ce8b3716d6268c4d0899b009201e42f88ad50cc214346dc8523181213a41ed8ccf064e351c6858d87095610e454083d512120dc42138d1f174e32ec26183c906820eb417e8a4309e624f459b8993133a266c4d184131a16361c37c8bbd036e288c0ae874312a207046c588771a4e344c3a88cc309ca2b2c56481f710e9071e61986f9144e2ef41d78a2316421394424898f0b6904fe4ce854b1a16361c2798d27127a13dc4a88541099a04ac08d84d51b6214cc6c58877155e34cc69a85e110520fc41818339174d01e6033899d0a96012459b8b6b13261fbc4d08d470db2342c6c38175082230cc5d3827b15aa19845b689fd05fa09c46dc807910aa32ec261861f127a04fc4bc8937164211c45138cc30ea2344c4e489510a821334095811b09aa36c42998d8b10ee347c693413f9b0e342c5b58b6d133a0bf4138861f127a268c193899b082612ac21c83631a3e1d0c4a881c11b1621dc6938d130ea2330c51389f308e20a1c11b8b2080f3342c4d08c3300ce267459b8b6b174e09ec56a866113fa264c3f784111a8e01245b682fd04e201e44bc8937164211c451381611b72152c6c38cbb19861d446898d1f12f2342c4cd84f31a4e24f427b89510a821334095811b09aa36c42998d8b10ee2abc6998d350bc20be41f886050601025e14383650ce101e60ba89a3133a0c9c4cd841308720d8c1b7805f050e19c41d5835c80bf29ec4ce40499326268c033899d13420c9c4cd8413133e0f6c03c85c30b8a112c2df88ef0092097c0a3842b094e223c579823910be0c2403f805f05ae0fbc342811d045a0d24172404980f236e42258067133a267c2a58d99166e2dac4c987ef134626846a38d0b1336361c04b8cbb027e0b6468f804910aa071c4bc816f059230cc59085ef08e22b542878489144e1b9c15782710bd9071e4d1833b141501264cd89a3027e019c4ce89a1012e267c4c9833b0091017e4cd89a308262aec146805e82bb072c00181c6827f268c033899d13420c9c04b899f1336040403c8067133a268404b85c50b8623bc09f897910be14da09fc9a3064e217453d4105899a1632080c2a70fa5025e0808c09166e2dac29184e91b72267c033899d0a9636644c987ef1a8e361c2848b210be22b54238808916d212241d682fd012e03c2080c85f00f217142e188ef18122cdc5b5852309d236e44cf8067133a152c6cc89930fde) (q (ReplayFast.packedGroup 6 0x2b545b48607078e1b9c13884f3127a36e43f78c330df22ef45898a3d1b2e277431b8d13099a349c01784f711b900ee32480071342019c36c803b04d6154c02f86ea8077192401d88b30eb21f54056405f9346267419383e3133625e42558a630e8d00ee003899300ce26744cd89a112f2347c4d183e3197612ac6dc897312de148c59b8b6b181213a402487ef064e351c36c8d0b1b0e1d6402f8411007630cc37c8ba700062b2c1cd8bbd04f61454511847909ca1b9c1578cc304e2187c3a1893d12a207046c588771a4e344c45a81d31642057c476848b164a11fc53187d711de29fc034403b80f220b44d0841100ce26743ac800700921cf44d183e312f2266c4b3899300ae0c9c20986d9010e266c1538287052629fc33888bd049e05e41618265007603b2043c067133a268c4d0800712f2266c0b9832710ba03ba03cc067133a268c4d0800712f2266c024873d064e21744b3899300ae26744d18327100a13e407682c3057e19c453d405f80ce26744bc84ab1326015c1f189a3064e017a034c581159d017e1db82bf01da1be402682b300d22d0201dc14f158500be4bc8db90b19001e4d089a31326266c003803b05ae217c3ee804900ce2674193875900be00bc419899b12f2256c1c282ff0155017e42f803b0eb21f7402f8832805f264c12f81e90d0a22c4028802e80bf2684033899d0092264c0038979197636e459b8b6b0fde16a459085ef15aa139c2868d1f00f2365c6678d471a16017c5658ba7148a0ebc28786070c3209c4043405f9342268c033899d0092217c4c9899b000e023401d82d701421d644bc8cbb1b722cdc5b587ef0b522c842f78ad509ce143468f825f00f2365c6678d471a16361c4ec8ba7075e143c02f86070c3209c430e893d0c6e133419b811b09aa36c44dd89510e86130c61989fc810f32ec6c38c3313fa130c279893d010e330c3a88d13027e349c69984f701c1021e61983af07da0e5a02fc73d0e2e1c2c09e87a903e900ee033899b1342001c4ce89a308260c9c550875900760a1c2b8884b086100ee4c9885f00ce26744cd89a308262684193800715421d643ea86d90092023412f803b015a094c02f82490266047202fc75910be1cf412985c5049215c40a08b0503e900ee3ac899b133a02841438083112220da003c0490076347c2918b3716d6302427480791b2e333c4c987ef1a8e342c0338d87133a14342848b210bde2b545b48cbb0c0e1864138800710aa187449e8471011212240b08cc30e861d444a88d131376349c32e88771b161eb425f8db902ba0702003cccf0a1a2cdc5b585ef15aa2da42918c0909d232ec303861904e2351c0338d87133a001c4bc8c3300be051a003c067133a1cf442f89670fba1d342e38ccf0a1a2cdc5b585ef15aa2da42918c0909d232ec303861904e2347c6a38d87078e130c279893d0c6e051c42f87591076211c4208967070a347c39e874d0c92351c4b98db9099a0cdc08d84d51b6226ec4a887431a66209c04b8b5d021e14fc06f80e3000d017e4fe84c2807700ec4bc82c900f2365c6678b3716d6264c3f78d4700ce26746858d870a1a2cfc30c8b211b7209c42f78ad508e202245b4848902c2017c42a861f127a32ec66187511a2627244a889bb0cba1334095811b09aa1eb46c588771a3e349a02fcd0b166e2dac4c987ef007625e459f8b210bde2b545b48471091202240b08ccf0592143430c8271009201e46cb8d4700ce361c4ce8cbb028d00ee4d089a300ce2674193805f1b72012401d801b1336104c39e885f0eb201fc043839d10aa143425580791b2e2cdc6a38d0b1b0e347c65d852316d630242748ccf134630cc1cd861904e2187449e8637099a0cdc08d84d51b6226ec4a887430986037423c4087890e1ea44e88ae5129500ee02f8067133a268c4d0899b0956148c59b8b6b181213a403c8d970092351c2098d0b1b0e32ec01d8287117a021c65d8067133a268c4d083270eb2148c02480791b2e217c59b8b6b13261fbc6a3899b0826342c4b789731b72036c5d3827b08f2130c5d3827b1a3e14342918b6b181213a44b3885f0e7a333c685899b1b0e30cc37c839b177a18641388a2309e624f409f8d130ea2330c0e384e505f228fc1814087967e2c842f78ad508f22a4c1d682fd098609c40a3403b80ce268c4d0804910be26744cd84ab197614342918b3716d63024274864900f2365c39e8ccf13261fbc6a38d0b1b0e30cc1cd8db90c3209c40438067134626844ce83270cfe26844d18067133a266c25581e7132622c437c8bbd00ce268c4d0899d133612ac2918b3716d6342c124803b02aa0a242618605167211e20aac9931a16333c2868523166e2dac60484e900ce2684024899d133632ec619839b0c3209c46dc86f9177a017c03c8d970fde351c6c38d1f09e624f401d828b051218140aa87e506862e9c25b8da903322c8431b8cc303a613343a8879b066e344c2f085e302362abc27b84d51b1625442998db082ab25cc4b78db913460c9c3ac86491b2e217c39e8b090f3e07143d287a70dd214b458686370b11021e459816f164217bc2388479144e130c66187511a26021a0a3c64910be1cf44c987ef166e30cc4598db9010e344c2388490827f361c4ce8d2709ee25440e089bb1b16197443b84cd1a6a0cdc414811b0b8e240a06dc6490e7a) (ReplayFast.packedGroup 6 0x11840bd8a4081df26444ca848b0701021e4d0899110921d6404384db04da268c487899d082a13743ee83270e260ffc1c78969132a2664378865b133e264424580ef0dbe24040bf855114d2112c36681d703ba0674572859903f9021e4c8875916c21e3c58f85f317ea04fc65d8c3307360aac5d38221145a27f4373899d133226444ca86df0332268c4d083271b72243c6a380db1336342c2848271136212ac6048005055e021c4c8899509162684424875907c6298c53787470701021e0ff8d1f010d06664c8808f1331065e59b8b1f0be62fd41558a2d0bdd064e126892b0b360caa0c5c961040d040619d832310ba0c8c23283ef0201060e5fa8ba704422ff44ca83e90762269442c8182810f361c279893d1b2e021a0c1cbf503262694083c773060503be27f8990810f344c043400597ea2cdc13d8bfd1822264c58f80ef134a278400287b1020e137a077c27b17fa2c7c4c88c11134a27840f980ee827f0aac27340879a4e04fc4e4808682f336a46d588eb11ea23c445b8437032d036e4c889a102f226644ce899703062d6c4ca86df0dde29a406d41839332265c5ad897508e626620c0c511042e16e20bcc99b13221f2459240eb85820afc0754177828e278209fcd97133e34cc42a85210ece04fa0a5c14b134505be2868a1c828f2eec0a3899682bf21dc14089ea82bb1744351415593f6062c1b54147932a2e9c29a849682831ca4486884e827b1424512813992f22222092cb5910ed04766c68558821f1cf46cc41058a8219741318d9881e3024c2a240ef8366137a071c89f113103862a5893a81b714242558979167d02c63b081c8815b253412640ab83e62d6204bc50906f902264c98b370fde0fa2043c9511376187c43b893d1b1619746ce8db3020901fe156899e80f32e9c110406996722412033c7d71551017e573874280b70bc417b89ac8077342c4cd8877155e34cc69a88550bc20be40d7879a800f1e3c003402f8d021a0c4024007932a001c4ba8759062d001e033899d005e001c4d086f10c921b642a985c30b8a23bc02489a3064e0f8c52783f7076e0a9c42e899f13460fdc193899b067603ba017c0071346019c4ce89a1064e266c209887b0eb200ec0118855005e01a43ee8929009224744cf402f8a1a333c4318d47133a266c4d184131a1600bc27a83f70fba24a42848db91a3e01244b789731642017c2f98cbb174e08841b9896903f216d402d403b800e019c4ce899b1346104c4d0832710f61d6401d80690fba24a4024891d133d01a655085d6807714346678863134626746a3899b0826342c60486490a461bc41fb802f0fba24a428482db12de25cc59088410be613a401d804919762e9c1108ad516d2181c30c805f177a12ec4f7848909ca03c202fc4a50361016e2f98ba7177a12ec667850d177a2ce456a8b690a4630242748cbb0c0e18644f7848901e230cc51340498e7a14aa01dc303070624c2017cdb913460fdc27a86f1149e19243ac887b10c6267419387ed034e0a840cd812515ca2ef465d8b7116422e9c2f984bb044216b456b81810e7a204c47284a9122e25bc408881b0d5d001e01d8067133a266c4d184131342001c1f1899300ae00bc12f80490df208641598229080500ee4d1899b0fba019c4ce86d91342264c003802f0076217c29b404980ce26744cd86d9134626844c98007005e023401d8327082605d40b9841101420fbc503853d00020a1c1d4828511c601244d084110db2019c4cd899d1346264c017808d01420a1c193841302ea05cc50383a906aa04cc2bc88e3000e0fbc29e828507e619c4000803b04be015c1f181cf00b6196c3288403030617fc09c822709a603b405882b680b710442d54049849e01fc4488a5d0ebe15c201dc25f00ae0f8c1938469002e05cc0a087bb023a06ec2df862a805f217c01786490db214dc3ed87d70d9a16aa017c03b0046148c59b8b6b181213a402489670c92268400383e313261fbc4d18067133a0c9c6a386d91a16266c4bc805b077e0edc65d87e5174e1d9413d8ad516d2181c03c826b0aa60f9461985c30b8a2ef44fe88ef0dce20ec138884916420ebc2b682af1986017c16c8d1f005e365c2a5806917a216d42e787eb03e21df203cc9a300ce26744d08327000e016c65d8523166e2dac60484e912f22e9c13d8ad516d2181c1f183b7054e1d9401d899300ae01243f78d471a16266c03c80870fba20ec4248b2118661be41d783c7177a2c4c51386e71b2e0abc66182711a3e00be6dc897910aa09846c384f30e8624f44a881c11376362c32e8877099a349c0178d131b6222d427086450671021e1f184ab0df2135a03cc0230042006c4c986631681016e4d18067133a2684193800712f221744c9803b1336192402b841302e61acc1f7826b00f20a9c143867100b60b0c076407982e6008c010801b1326198c050403b8092259c4c9800700ae26841f189a300ce2674685899b00761f7416c82d71a3e028411183030b8e14dc034c523166e2dac60484e90c920f8c4c987ef1346019c4ce83271a8e1b646c389791b720edc5a08cbb174e1d9413d883b15aa21245b48b210c0e0f1c1d780890dce0abc661827109e624f4034826b021e0f946198bbd147a27746898d2709ee25440e08d8b10ee0484573406980ce361c65d852316d630242748ba704f6))) (q (q (ReplayFast.packedGroup 6 0x2b5427381710c0e27f43738a8f033634cc69a8855055e20a41c841cf9b6612fa0e5cdb311b1071e6d983de838b36c425f40479b622362022c047008907066c68d9c837733145b741b39b7213320d8ca4309e5067630d84f2833709c42794199948618720cbc61b0c3905c61d7850e82db114c50b416b88a634520b4c9f71a290136026899e82b31d7c429413987aa2682094c16b13310016526800481df2e9c1f440eb91de023a04bc99f15e6265c3dd82a2811f217c3b0883280ff05a4126404d92ce04e2014c029009a078c4c88999011e268a026c04d0f1e266a026c9a113320134077899101ce01fc34886ef0eb2217c4768b2508761f5c2cd809708fa15143ff880081cf25e459f407f825201342868cbb01de148c58f85f3181213a44cb807915aa1734303802901d611e43738ccf1366290c4cc865b132201fc39e80e702da365c1488d470f1e2cfc433875910be36e4685896f089a08ec26187a9038a056437486c3161a1b8c21d846d1b0e066a0b6c12913222664075850901ce10e4193807f01de00a41b18b3f10921d640b8819d03ee0d62073c999133a067203fc129009a143465d80ef0a462c7c2f98c0909d22ef403c8ad50b9a181c01480eb08f21b9c66789b3148626644c8899f1b32039c2a58d1f132a2e9c25d816d1b0e36e46a3878f167e219c03f8d0b12de13942618bd10c8a091c1e7416d833a2662073c0eb132e01344cf899101de266436d899d0d262b6c094850d1976148c58f85f3181213a403c8ad50b9a181c01484790dce333c4d98a431b72351c3c78867164a21244768d0b0fae05b4261899d133203bc13b8d851b32264468f89950d9a039c5a68247107a0f3a094c991011e2662075c9991346023c4c840718c761e9c563404f8eb204a2026c9a101de00a432d899113322654245804d121e13f42c984d10b8601c2026c99501de1be40cc81b301de26444cc8849064e00a432d899707c6065c3b282a703d62d840b883bf0d660284527826b009e013407541719322265424580ef0db600a432d87e5131e06c40b88393095a06f4361832a832f26444ca848b109203bc36d819714e229bc0de8a6d03b206c20d9c999133a06764c88995091603bc36d884901ea065c41f41999322268c3ec899912ea2a9a077c99113322124002875910be20ec3eb8995121a03ba0b4c59b063d049641182b50331036e0f98124805326444cc80db0052268a0acc2f3132103d6486871f091d037e43b8ab90281036e0ce890f1332036c4ba89a113221e3c4cd85090955036e0ce899912ea2644424899d01b60f3448780df0ba610641ff40df81b626444ce819d1342212406f858b065a0cc44cf88e70b2e174c20b89690271037e4cc819d121e036c4c889751342037c07a8509095503d64cd845f1329037e4ce81c101be264406d8999133e0e8407a812f087503d64cf83a110562bea06fc0db13322644424899d033a25cc4b781c1133e06cc4cb829101be036c4c8899d13321b6c0ce89a1132e1a4c487884907c603d406d89991322212436d8901132903d60b48759133206744d0833f132e264406d81c10522267436d8693121e0564424897312de267c0d983cd12ea05b412881bb05520fbc07a89690ac903d64ce832d133e1cd44cb89a107c624fc1b48235058203d430682b30ff6097c4854169892a1d940b682510e4e1bfc4ca40df81be1d6442f873d086a06440c785690ace254c5ae4159933e26744b9896f13222124324896711da05641d084bd038e076456f82bd039505664cf8967132221244ce897312de06cc4cb8291039e26444ce86db13421a4c4cf88ed1092056419686b70eb22b8424081b082b3267c4b389971322267436d89a10d260f8c0ac8169132e26444ce899f11da259c4d088490db6094439381bb127e1cd43b2859f0b7a12045aa41cf81be1d6442f873d086a064434c85690ace180c5ae41cb948e12043bd41b1841a06c20acc64902b21a64276899300ae0a3a0b4c99111da1924424899d12e625bc0d986db02da05a40ec858508da167c2cb86c30cda0caa0e3c8ed0c920e8456f84bd057a269a0e0c9910a12036c4cc819d12ea243c4ce8991079a106451241bb933a1a4c1f1837a83670b844c841b18fce05c412841af881a108c204419d967e26420cdcd1f079d05b64c8848502e205b456c419793221344294417f81c236120bdc8e10f7223a20a0c5e315a504fe46f84f6827b1a9c3c14139933e239c27d40db81b6243c59f8990820f216408340db9322036c0028139133604f420c8509144904f64cf899513320014486882b01dd04e64c88141132903be4ca84af1322212436f8759164a03bc0bf86cc82030ae41af40f397ea2e9c60484df132a2d4c26c40db9322023c4cc40878d9a1d842194005933a021c06d800513321bc44c88995133221ec07989790272294c28d40f39346142436f8323141229a42e1843a81b700141368990800b00144d040978dde1a440c940058f1e32ec58f85f317ea04fc06d899113322674043817b012e30240cb8607186627f43738ba7000a266c6dc899110921d646a38995133a025c4d18509083a32ec59f823510be25e43eb813d07fa0b1c08082ad03ce03cc1b187df0a92084414380a083330ae401d417b9322023c4cc40f39322265436f848b0b5e03bc07986cd0b32) (ReplayFast.packedGroup 6 0x27f438889a11a8e266c68582d714b20284547817703950e660e58299166e04aa17dc43f084e0e62003cba70442265425d82fb000e148c4cb89a50a6a169217dcbf5079908960c187970449046e32e811a8397361c49e8cbb05f60fb2095c12b132903de22e80f7094d058e6c3899d0b0e058c0e581b282a324840a843f784ae113c4ca43e788320f9a105c20113ea082a134c2af04d1066668f8198816702dc05943c78de213d41e343f184422d2459040b18162267a187c99717760f420e7cd850b0e011c0e2402f933e073c4cc8abf07e226444ca821d005e1f5c1fb86cd085900be39e885f005e0c3c37543f783c61f242038b1713350fc6073899887ab266449b85c30b8a03aa1d3c06912a1075e6cb899f133a361413183d482ff1e5c4f48d2710ee18c43db827d0cba05fc0eb81b286cf349c06f41b186ce07720ccc199036214841d343ed9b0e26744cf8d990a960f521f5cd0b1a3e066a18bc759062d0f365d38995044212ec1e643e98fde060a1cfc92d11b508ce5fa87b104660e7a1c8c28115ce1f2a030c99b0832020c175810300c1064e377819286930d2446d418d93262cdc3f7818c8123212c048872f00c10a763788a6884ef095c598415984ee25a427a89990de2154c4a6892b02b2265213bc86313321bc42a986570caa29a43e28391053a266a108c92b025107de4b38a3283830abc6c28d1f0e2e2a3c3a1893d12a207ac2a0853d0f9e07020e3c7591976351c59d81b313ce07dc02341c19b2e084208dc1c104ee046c0bf8577038d0f7e685819c879f24f41e743d58c6e08421e9c1e118110f3e31b8216842308440d943cd8e22086210bc21703650ece0f2837a85930ecc02381b285430b2417340d3932202bc06941cf854200a208dc1cf023507160e2811a836706cc08d43cb84ae149406843c792d210ac346407f8b7e01fa170c70105c10eee1e989a0856704c4159407d80fa26421dac8830ac50ec61dd84b886470c8c0ad840a875f078c0ad8424865f0cbc0ad867e857f0b640ad869c846f001c15f4151893a0542083cbf5020d04ae5d382368237046c09543ab932e001c5b343a9932e001c5fa87cc8237056c08d428d82b60a320e9c15b03a508e60ad823884ef056c13b415f82b6057a148c15b052107ae0ad81ea84fb056c13e419d82b60672147c15b051d073e0ad81ce8367056c0d941c582b607120a5c15b02950e960ad846486fb056c1be43a182b6100a1cec15b12390e660ad8616872f056c512439382b628221c8c15b09690e3e0ad8a7a8707056c207438182b61c4a1bfc15b0e050dee0ad896c86eb056c442437382b612aa1b8c15b0ac90dbe0ad838e86d7056c21c436982b6101218bc31713450d960ad84008087056c021428d851a268a102c2b1055628b4024820486c325a459440098de600221aacd1f0a42278a1a4c09b14910d0647989928207040c17540d387e6093c00c80d286730cec19a899d121a2c520adc15b0fb2217c29b42c981360b22059c0b304050cde15080288643265436f8afe863f264c0d38a94816316cc4b380b0861f19e433d8804860710543f643018fae116217fcb370bdd040e081843085ef120c4a542f38ffa264a177c65b089d0b86431849909ea15320aec74b02b903c639e80f08073094c01c896c816308742cc859f01610b6e3ee8048859f239402442c985d600fc4968860858f23bc3ea808e8583284c09142b3829a2d12091c96708b629f2083c5d9020d00264b28008814b029408b8123135901b6039806d0401001e003802881330264159423784f6265c5dd8535046d0afe0838994857b0aac5168b2d15662ce215bcb2101b10ace04f820082b725d44cc41559236241c0ad410797ea27ec0838154855b106c3cd411f84421c442d28bf5023e12ea03ec07d01f20342151c9e90f2e068e4c987ef166e060c1f5811f800e2eea035c1a300d5027604e8b56800f001c4cc410d822a047c086428d864e28220e9c9bb03a5067650e89e9033908e64ce8d850f220a320f5cd85133a333c0b0874312a21e5c4f48d2710ee161c08281b3047204aa0e5c04703d6072a150c999000e265c37c8994851f06ec50e84a303e206760ce813f051d057e4dd865d036604ac08d8047039636a46d587910f160e640af429d8f92295a14ac519123228720e9c1c50f16074a13bc1c503a7074c13b427d855e1e5c3a189e912a2349c13e4291933e36642a5828c84fb21dc1eb87b7076609f2147c93d12a20a3631b89bb04fb06cc0238277823604ae19b8abf025509d665d81f084e31d6448d87a70f31043608689ac84db147c41d42478e62235211dc4f115bd08e608d80470396098c6cc878a846f288c103422984522652116c9a107b22bb2114c4870c4d089e2868d0b13d600ea034cba7056226543a181dd1a6634d442a879710520c0c03441f5999e258c0fa42258a1a27a2111c047039605fc3c54219934a1a6c103421792a208464dd804682ff05fc6c3420d824e0fba103c5d9091a2dd44f041ff8d4a09d20fecd1f02d107763a1813f0a4207720b4c169027e349c2b041f9853a178456586450e1617920fbc9bb134a0bea0fac50d033107a666789ed03d107c6251844083d7152c6cb878a83d314341b341dd9a1627a20ebc78b0395074e6d681c6833b347c0ce407f925601fa0b8c5f30bde)) (q (ReplayFast.packedGroup 6 0xaac0a98b3704f628b44fe89b3000a1e6c273839b0a1a18646a3879703d205ac3c781fd1a160fac318814102c5054e102810b8082333c0148c33066e2e9c1588bf50556139c65d839b0a1a18643ac899d133226841938995139610546c38d4707260da468f87dd12d2217c3c7883b1a1619bc4248b21044228b44fe89b30986066449e810b013a060c59b887b16462c6c02485b10e6e267c1f68aab1256052c4a882b907ee30245de80688217361c6a3899d13420c9c19b8041199e30cc5d382b117ea0aac2738cbb0736143430c875910be0e4c3ee883b10922c841108a2d13fa26cc0cc893d0f1e342c2618d1f000a1e6c3cb827502d205040b1409d8fde264c58d85b11556042a002c0410eb22674014899913420c9c6198337082a001421f82fb07260da40a9899f0fba25a4214873d10be20ec0c38b1910922ef454a8b3716421fbc0794005933a00a44cc89a1064e0cdc5d389951866095c20a8bf502ae2b240028949046204b404e87e5137230241ab87c1051612dc5908a4509762ef42df815882af055c0a9820d039600a419b899504ae054c55f84771342267420a821f12520e820abc041199e00a46198337174e0ac45fa82ab09ce32ec1cd850d0c321d644ce89a1064e095420a8d871a8e055c0bb83370082333c6198ba705622fd415584e719760e6c28686190eb226744d08327082a361c6a3839306d2347c3ee896910be1e3c573883b1a1621245478b21127a088451689fd09861d0c4a881870521055e4cb8bbd041a0e4c1b48d1f0fba25a442f878f15ce20ec4cd8d0b10920b5c16c8a8f164224f41108a2d13fa130c3a1895102ae217c1f6873d0f65055e4c98b3708361fbc079892f02960ebc0ef81e104be267c44388b115de1cf4469415382a626740ab892300520cdc4ca87930082333c6198ba705622fd415584e719760e6c28686190eb226644d0832704ae10546c38d4707260da43ee896910be1e3c41d88491642088451689fd1366087c10389950b7e188c3868579133e06fc0cf814b09ea2902103cbbd0976081c3cb82db1b320f7a10fcb21186607cc4dc89950f262e9c4cc825717ea264c59b841b0fde137c5de8c090b7e188c22b821e841b08144cb81cb16422ef401489a1066e30cc4ce8993166e1fbc079802f03be2bcc2ed8b64840b2afc0b789948397039c4cc418792422bda0bbc995157e26642df842c80a703cc029416f933229cc4b0842d02b71f5c3664053997614342ee40419332010455f8759132a217c3ea855d0fae1b3421640418f1e342c0148337133a10546198ba705622fd415584e719760e6c4ca89a1064e0e4c3ee899b05ae0b640888a2d13fa1b9c020899f0256014c6d4809d1b5623d46a38d1f1b0e0a040cc893d15ce28743a1895102c60e441b489690a12217c39e88c1070a0c74590874d0ab6056c024808882b70e2442b88590686269410d84a3014213d4187412b8fba32ec19b8ba718662fd4284873d040a2c844fe85cb1632264c59b83e882230ac413d8a2f04422cdc3508b210eca0a62029c337133a00a44d0832707261e3c4cd82d905ae342c0208d97133e10541b489690fba347c65d8ba71866272c6c38bf51a8e014c48c85090e7a0e1418e8199143a2c84555893d0c6e06cc02389bb12a21d0c09f8d3310aa04440f888230c0a2c6415c89b5061e26e442e83d30f81014e3c78d0b0082365c68f8cbb1b0e351c0298111151e24f431b81b3008e26ec4a8816f0e8504463c7899b133a00a44d08327072630cc4e584151a6634d442a82dd1556181408880ab1349044619b899d13420c9c1c9878f13360b6416b8ba718662fd4095899d0052268419383930f1e266c16c82d70082267c5d3899504ae044442e86a103c21d94604817702b61112088c999132e2cc424f811082572cdc13d812b0e2221741e941779642047a088c0671255014e6a387970a1a0672020c78f133a26841938337082a0da40bb896907261f745fa8ba705620aac4ca8c3313360b5c16c8187166e09ec516850913fa361c6a38d0b005230cc19b8ba705622fd415584e719760e6c373899d13420c9c68f899b04960e0c17d8393082a0da40bb8363041a1ef452c8a8f127a26543ee896905ae0b640c38b3704aa0f140888b2103060abc4c9899d00522684193839313360b5c685841506d205dc1c182fb12d21f7468f824b04aa351c1e287bd110e0c2c52c874312a2010465d899d1342351c19d830f039501061d288b100a601044604187829626644d08327163216c458d86f1119623440c3829f06760a9e0508b40841b0b644ce832706b225044ce832707860d64005820c839707c44f1816282ef26744d0832707060bec1c98177066e26740a587dd1a3e30cc5d382b117ea0aac2738cbb073626844ca8d470eca0aa4153878f1336342c52c83ef06762eec5178a2d13fa1b9c54783991a8e30cc19b8ba705622fd415584e719760e6c3738a8f18122c841e681ca854f00a44d082a705522674193824b04aa10543de835b024e0e943c7899a82ef26844ce832707260bec1c1802913320cdc4ca899d029630243ee8d1f18662e9c1588bf50556139c65d839b1342092c6a385bb09661ef43c7899b1a160b5c16c8a590142265c51783f7145a076c4fe86e702ee2a3c1cc8b2082ef30cc19b8bf5174e0ac41558221145a) (ReplayFast.packedGroup 6 0x25440b183ed10ee259c25e8d27177a07c425d8232807f010461980310dbe2c842f9833717ea0aac273802919760e6c0f1865b0fba00fc61986df164217cc19b8bf50556139c4ce81e505b2268419382d713e6002c65d839b03c6302432d87dd14721b8436b80291b0e351c0a98aed045a265c5dd8a2f000e0f744cf8d970a6a1bbc21083d1065228b43a582e3146e259c08381bb09460a040bc86e707bd00fe667850d0ba60c7430c803f016e017c02e403f999e30cc59085f3066e2fd415584e707360794286861905ae347c3ee8d0b0052020c002899d082a351c4c98b3705fe1fbc4588a2d16be00fc03e890907e6060c38b89d9155607d40ca810f04f9017e1f88ba680bb26744cf854b1b32333c65d833703c630246198d1f1a16361c5fa8d47145a1c4448489b3098606641ef893d0f2e0a444d2895103e6017a020c929134226741938029066e020c002898b06fe002c1298cbb082a0da404d82030a4e0b640188a390d7601045a08aed045a019c1ee899f05c62b9a020c0310d7a1aec4d0899d064e00a419b8083000a262c1bf800b0a4e10541b4811712d2026c10182d70fba1b7c42f831d00d2361c6a380310dbe2c842f9833717ea0aac2738cbb133a00a45d38221145a181c61989fd0dce342c26183eb127a1f7418e885f010600144c5850d0eb21af435d89a1064e0dfc0058527082a0da408b89690136080c16b80bb177601741e4834d05ca24b402089930682216c0a5899e817714d419b8bf5164217cc1558221145a30cc4fe84c3199e32ec68f8d4709760a0c3cb81dd13d22544693816307da037c42d82ac80d3265c09c805d07920d34172892d00820d04214842f05ea08ba020c8b10196034c068802d05e203f41f083b6806326744d0832700520cdc0418005082a010429382031316026c0998cbb017601044ce89a1019a2674014833701060014020898b082a080c09989a1064e1f7416b82d907de028403487e50eb2142449485d310be0c7455f8a7910ba25a40188267092a0f744ae868f03921dbc0d2857a819b0a3455f80cd0b8a170c477885f0a6d03364ce89a1051a2afc49240bb932e16fc23185790c4618a431280bb0fba0b641f7825300162b9c0668abf125103361b48969125225bc4b980670eb2174c42f8841048e26bc128882506c102ee4ce89a1051a2afc492406792d2347c5d382b1066e2fd415584e7145e28b430389970b7e14d45dd8133133a26841938d0b0052361c6a3853d043608b41898345133e365c1908da9164212ec08386e7151e24f431b81b3008e26ec4a88743055e063410a85a100ce29f2034c3ef133a0c9c02ec7dd0052020c002850912520c7455f83b9006300c401680cc80831d640208abf151617142e182c6808326744d083270cb60cdc177899700d2054c5318ba707c6143461983ab19760e6c5de81e31812079c68580290106001420a8d8717ea351c1b586a114e225a43388285050e0c94492829d0aa61cfc54682c50586036c21882e9133e25bc4b98993166e09ac374804100de03b44fe8a230e220fcc27c805d0dce086416688090c0a02ec40f841b0a5a0a3a0a9c1e507f621741f740db97ea0af41588ba680d314346678c33066e0bbc1d58cbb073618643ac83a9177a078c604865b1a16361c5fa8d471a3e010451689fd09860fac034893d043a02dc59b80bd164221242458b250a16056c6c38d470a1a30cc19b82ef07560e6c30c83eb127a078c6048bf500821c445de865b1a1624942a9896f12e61ba4586874312a2058c43b8d2713d21e5c10c8a23174d01a668f8d87133a0cdc5fa8d4707d624f414889510e8634cc69a82f910460ae403440bd8052264c3f78b37066e2fd43888cbb199e342c6a38329044a086409f8d270f2e25440b180db044d02de43d82ce8083037403c8b37164221ec14e85c30875001619b899d1b0e2fd46a38257186626545d382b10556139c00281e303da302460e8b2d13fa0eb41778bbd19761b9c0208ccf0a1a26cc05b878f133200144ca81e30cb602f459b887b059d02f66c38d47066e2e9c1588bf50556139c619800503da30740f18c09165a27f41d6899504ae0bbc65d86e70082342c26183eb127a14346678bbd04f6288c38882190f2e27a409f895102c6347c11340b79a3e06643c7893d1a160a4426183a6808300a44ca800504ae26641778997008207940f3865b133a268419389cb0496095420a8a6316822a1442e86a1077610444cd83ef06ea0a1c14e855308620ba405e899304d602dc08688ba828332ec0f88a851a15042e65d85cb0f1e342c14a83ea80831e3c0148c33066e2fd45d382b1055600140f68c1d03c6302459689fd132a196c4cc8257157e04a42b58b3704f61c4410c8279177a264c3f78041164203cc0dd84e7075a182c6c38d471a160a5465d83eb03e224f409f895102a60cdc0148999000a351c5fa81e3132a196c5d38257157e04a42b58c33166e09ec604871104320ac415581ed183a2cb44fe8279177a264c3f78041164203cc0dd8d0b052a32ec0f8813f12a2361c27383ad0c160fac49e84a302c605041af8ac90f26042a0a9c79b0282058a085cd1f072101064cc8995157e24dc2e185c5109223bc18d4005805230cc19b810b02a6264c59b87ef000a060c0e58b20800b01046678cbb18660cdc5fa8ba70562)))) (q (q (q (ReplayFast.packedGroup 6 0x26542df86f704ee0f9410186d702660e5429885a680e3111c278823b0d6e160c03e8144806f00ac4ca849f00da090c014808d0e1a268429e8249116200ac1218aef134200dc0ba807080fb1af42604071805626542df875480df00ac3ed8995093e019a015c9a1133e0cc437b886300d225cc55f89950b7e127c0378419073a13d403e807112d2255c4af8375057e0a7403f8995133e01a40148243015e079455f8a0b00560e1a03fc2710226075411a407180d22afc4d0899f0662265424f833700de10641ce807d00e213d40148083000a24342df86f710c625cc4b78b231636202c16887b504ae1af436b868d034e2dcc11f85a704a2052409985df00060b8424c82bb01d2082c4df82d5166623f413883f90f1a252a03ec7dd11de1fb4159407180de267c034839d132a127c27a86f70226063c0c481910996065439b819280df1e3c4cd406d800a20ac160406980d2217c29b406780ce001202ec005132a243460e8c1f0ee6147447486ad012618a448d805d02aa09cc450822880d3265423787d7132a1bbc49586ea80cf1afc56f405f82d60d9a018c33717ea2e9c15882ab1642088451689fd1b321e3c4cd8995005214d4604811f000a24342df8d27010632ec4b7897300be00c43ed865700ce0abc4d281a3183a307c3b9851d09c609dc18e86ad01262104065855f11d20e2c48d805d0b1e22841394067866e2fd45d382b10556139c65d8b21044228b430389fd0dce36640028995121a16fc3c78d4707d604fc4a883d7008221dc6998d3510aa20a4411881f104e197c16887b512fa18dc36b81b3008e26ec6c284c712360174451827280630cdc5fa8ba705620aac2738cbb044228b430389fd0dce2684198878f1336351c0188abf066e2fd45d382b10556088451689fd132a14d46048029023e32ec4d084c3055e27840d1814709ea21741ba8969056602b2018c3eb027e25444b9896f132a16fc0028d470c62010443b8d331a6a21544148823103e209c32f82d10f6a25f431b86d70366011c4dd8d850062017202fc46f13290176002890d0eb2131c21e815480831edc32e8223036500fe547819b0e2e0abc4a489a480631c7c44f807e800b2654002878f133500163c780051331002e5fa85b5020100164ce89a10052020c20a8031147200fc020865b03ca001455f8a9f04de1b1c377899300be019c3ac8570800b01040f2865b133a10544d0803f006200a451c808300d226744d08327007e0cdc20a804103c61fb432d80310052020c00286bb001613d43468a9b0082196c19b81e3007e002c61980310dbe2c842f98bf50556139c65d839b174e088451689090dce02dc02e4069953e09bc36386ef1326017c03387590ae1019e33788910e5e0a1c1f988b1079501860298378801700c435d899d13420c9c01f841500821fb41b581e5005232ec61986df010600144c98061164217cc19b8bf50556139c1cd802905fe28b448486e703c6302438889930cb626744d083271a16020c00284151b0e351c132801d004200945648949025a01b404c80a313b2269410086a9048227cc5d3868d00162914276823309920a3c6cb8d9906da12f40db406180c219bc448872f00e1018619b899d082a2684193803f186600c436f8b210be62fd415584e7005232ec1cd804105fe28b448486e713261fbc59b836b03c630246858d871a8e017403380ff01fa03ec07c83f300c214344ec828911ae04241838ba703060d5c1ae84df03de0f1460e831500dd019e0338973133a2684193803f082a01040f187ed06d6196c01886e1097a01f41b680690eb2217c078407d8082078c01886bb0cb6019c04a84f9133a2684193803f082a1fb42d08185132607940148a390dbe020c0028d9700fa010432d899d13420c9c01f8337082a078c3f684bd0a6a30cc01886df164217cc5fa82ab09ce00a465d839b05fe28b448486e713261fbc59b836b1a3e302468580831b0e351c1438ba7030610c417482af0b960c1c1f5893d013602ec4c981e503ce267419380050052298c02b8b41077606a40d080ed047a043205dcbbb061e128c0f8813f12a2058c1bc839103e60d7a04dcd47199e14340a8879709c2067203ec9f31162002c57780d5098a0e2c0168313076e0c440d6818102b901c614383f311620342037c9b91b2e0a3a02ec9a1133e01bc286805c80df0f64034c1e503ce26741938a6315da0c9400589f280cf0cdc4ce841513420c9c01f8c3300621b7c59085f317ea0aac273802919760e6c02082ff145a242437381e318121c444c987ef166e1aec4b987ed1a3e079c32d86e10dae342c6c38d47132e2ef406c89e1055e042c49e80bd14c60f8c53786a101e60c942518141133e349c09f895102c621dc1c88b0d035601c202fc997133a0c9c01483370106001420a812d014601bc354805113e501064ce8415134200fc0148083051a2afc020828711221d642b84041866e267401f8029000a020c4c580310dbe00a40028337133a10544d0828d157e1d6442f85710aba19bc3eb82a11162264c43d8210807f00fc55f8928807f347c01886df164217cc19b8bf50556139c4ce89a1064e342c0148083000a10546c38d470082196c0f18c33181232ec1cd803f003a00945648949025a028c596820106ae27f41208ba705be1b9c08f8d33134a2a3c157893d0e86) (ReplayFast.packedGroup 6 0xea451689fd0216351c5428d0b09861e5c4f4813f12a20f5c01489930fde266c04280190022003c2848d1f16420c7402985c106f2178403685e503f2252438b402798121434667802b075600146198cbb073618640148999150a26844cb8175174e342c07083a9177a0cdc5fa8d47004e21a43ac800513322654542899b010a00a44d0802b132e05d412983270fba00b455f896f12e60dcc1b781390cb6016c1ed83b10646109c1e383470696024c3f88b27014e141a02dc995016e267a016c999132a1f5c108402789c6212459080790976001c516879713fa27a4261810b027e25441eb802705b6347c6cc827d1a4e010469981251a69009e4348a8513360c243ac87fd132a02140158997000a0d2c1d88049133d006654289a1064e0cdc4cd802913320e2c0418995000a243401380190056265c0ba8253082a1d64016884b060e0c14063831d0a2e1de407185390fae1f6c47788a315ea1b3402d89a10056265c1ee83db12ba15d202dc65500ce15f44cf81490b2206d42248099039a074413080e5049d00b603e875913420c9c0148999004e0064016802b132e05d4129899500b601cc1ed899f07722afc3ea806680e72684015899702ea00b400c802700520c9c03e805b077900be3ee89a1064e10541c0837d005d016e542899b0106268420a8005069e0d2c17287dd00b60fec03f83b680b72a144d083c5079200141a8899b066e020c20a802b132e0824054846b0232016c1ed83e1133e0bd44b3838480b72a144d0899b005601cc127805b087e0eda03fc02b132e00141ee83db12ba02c203eca8513420c9c19b899b005226640418019005a00ac4cb817504a6265420a800500fa10fc03f87dd07f60fd404a809b06a20d3c10480a905ca11ac08c82970f7a019c17a885f0e7a07da04dc9a10056265c0ba802d064e0f8c1de409587f600ac4cb8a8513420f8c014899b066e020c1938415000a031c1018351077901fe54289a100fa10fc193800d001e00ac4cb8175066e266c01483e300e2009c00c802d132a1054002807f0cb604a44c98095060a026c4d08327000a0d3c1de409b917a026c1a880c502321ef412e80d70745026e015899713420f8c19383bc812b2a144d0802b132e05d40168327133600a41f18083000a0d2c1de407f8056265c54289a107c6266c19b802901061054002807f0056265c54289a107c600a44cd8337010600141938415018e080c1a883bc80ff0b9c175810306a611ac104824f00e7027c03981b480fb00ac4cb89a107c60c9c0ba800f001a2bb2038cabf15d901be37385cb033101b6002811d0236366413182c880d3126c4c840658e860f3a015c02b133100de4d0840714f229ca018c99515ea06e40998a86805700ac3c7899a805700dc3c78d0b0a1a333c0158c33005232ec4ca8ba70a6a16fc237805d16420a8c0028513132a11bc3c78d0b048630cc034839d00da347c018405d800a265448683210b0610ea01bc02b166e00a412187ef00d225cc4b78abf13420cdc5fa8995174e16fc037839d18121bbc038807d006e196c17780650dae2c8426f807f174e00a44ca853518662c840d18a6303ce0cc465d84a3061e26e43ac805d02a611543d2884106660a2c4bb407f80fe132431a89570d5500de038833700d201bc1ce8c09000a265448685bf0a6a2e9c0148083083200ac59b82430fde30cc4b9896f157e32ec5fa83970fba02540378069157e26841988419072e0b6416b807d006e265429a8ba7005630cc0148cbb000a0fdc0fd87ab125603d459081a300fe128c1878335054d02561f38203050204cc1908b2100fe068c26f84a3137208d4420805c80ff32ec619833717ea00ac59b8b6b0556139c1cd8ba704f628b44fe86e700d201bc01489950a6a2c840d185cb033200dc1ce806d1b32347c6a381b112a20f5c020807f13d21e3c685407f9a3e090c61980691a8e0d54685803080fb01c44ca8037066e01a4037839d00da36640158b37174e09ec5fa8c090e2210644d08d1f07b20cc465d8c3316d60aac273839b145a27f43738005121a16fc014808304861fbc6a38c1d134a172c03e8cbb18660cdc5fa802b166e2dac1558ba704f628b44fe8711183a26942e586ef1a3e139c1cd86e7000a265448685bf0052090c3f780691342351c32d8a6307ee0194560820b16420d4409984df1b0a08a44dc853f094605b43a1819712a20f5c0af878f1a1501f61bb822906421eac29f8b210332137c4dc84a3036225441eb804110ee05046934071932a00dc19b806900de0e740368d9900562cdc5d3827b17ea302438886ef1342347c1ec8331197630cc5b582ab09ce0e6c51689fd0dce001448680290106090c3f7897312de351c0f9886b0aaa16544d282570d7a1b5c590832b0b96137c35386a51372286410586350946298c0cc81b1158225441eb8351047101be289800480db284c033403788de2652015c02b0f1e266a015c02b132a127c03681e3048601a455f802913421064046803700220b5c1bd4037932a127c015806d1342078c0348abf000a01bc01b825b067e08ec4ad88c0806f00dc0158995093e0014486806f00d20e2c038838b000a2654486807d0e4e1a1c1098a510eed01f64ca85bf000a2434014838b128a0cdc04184190056127c03681e300d225cc4b7807d0d7a2074168407d8716)) (q (ReplayFast.packedGroup 6 0x42c49e86370f1e342c65d82af0e86071c4a88b2103a603cc43b81411a4d00666cc80270f1e266c04189950eb208744b3878f133610644cc800500ce243436584830f121dec3be894b10960a2c00c4027866e2fd401583a9177a2cdc06e85f5145a27f417e800f18121c443c78025003e1c5c2868d0b001636140028d471a3e2a3c49e8cbb03d626944ca821903e61dcc486804f00d100663ee8ad105c9003e3c7899b132626644d0802b001e365c6cc839d0a0a2bcc3ee85db04b60874047400f8f1e266c4cc89a1066e347c4c9808d03c605f43f78bf500560ea459b80dd145a27f42fa8025003e1c5c002802313121064685800b1b0a351c0078ccf012e32ec10e86e7151e24f431b81b3008e26ec4a88743055e26944ca80ef00ce2c84129850901ce0dea007c78f066e347c0158bf507522cdc06e8a2d13fa17d4012801f0e2e001401189890a1a342c0058d851a8e1864547893d0c6e06cc02389bb12a21d0c50e8cbb136500360978131133201e406e8b21010e2cda005c029001a2a144cd800f03ca0fbc20a89f3050e22f40418891086200043ac8995000a24344cc89a1064e0c743ed86cd003226644ca802b0016143466783ab186632ec1cd8619001e0cdc5fa83a9177a1d6400689f300022a144cd81e507de0a1c218831d0fb61b340138b2100f228b448481e31812001c0858d471a1605843cb89e9027e25441eb8ba70976001435f8d990082347c11380ab02fd00661268571090611ec2808abf12de25cc4a585390a16228c45383030f4a024c5a586d712fa22bc0ff85c8801f003c006833713321d6454289a1064e266c1bf8abf0faa10541f7836512d226540028019050e0d4c124807709de05bc4c982a509f225345484019801a2a144d083271336003c1bf8abf07de1d640418415112215c2007c02b132a266454289a11336265c19d875b133e003c3ac8995000a24344cc87dd0d6a0874030885f12ce1cf4366848308f61d340de8722801f0cbc55f87591332001441587d51521002e0068a8513420c9c4cd800f157e002c00981e706fd002e54289a1001a266c19b800f157e0dd44b489990106265419384150056265c00280190fba0b5c1f78153014207843508127067621cc4c5821b02721d94104899f029209541a78a9900161bc413f84f502462c6c34486cd092604f2005c993005a2a14685899b066e020c4d08327001e00ac4cb801902a600341f7898b0676267c6198bf507522e9c4ca82d7157e1f740888a2d13fa04ac0908127082a11ac2868a1d075632ec1cd86e7033207841ba896905ba02740548255014204e40868d970d421d944398d1f07c600144c98b3700ae002c15a83848017093c1f9800b1642032405c808b10f20b2c035402d80ae215c18280b3017e1fa4052830c804f2654002890d109227141904019950a2684006899b001e2afc1ba8969133200ac4cb83e3010626541938415000a2a84197838f06e601c429e8001050e1bec14d82930cb6104468f8ac10862224445e899f1b2e0ed400c875709ea048c0d381d91012124c0a74019932630cc0158bbd174e0ac419b8bf518120af44fe8cbb150a342c4ca8b37144603743888219055e2684006899b001e2afc1ba8115060a26644cb87ef00ae097400c8a85134200344cd8abf06ea25a44ca8005121a2c8405a8321018622a446988310dfd00660b8800b981200ac5de800719762e9c4ca83371a8e03cc0a084a3027e349c4a883d70082017c43b800b104634d2008c067133d003e007800d150a266c4d0802b132e05cc1f78083082a00444f9828711221d642b84011801e0034542899b134200ac4cb817307de0cdc20889250106105400280e906a622443ac8570801f26644ca802b132e2a144d083e313360cdc041800d082a003c0088a851342003c53187651332266c4ca825b0eb624942e282c680230fbc29e8259004e01dc21685c50b8603aa007c02b132e2a144d083e313360cdc041800d132a0c9c20a800500220fbc007801503ce0e9421f8019133e06bc0138077015210b444a83c50fe20d2a013c9a1064e1054002835306a2224455285708033079c12c8999132a105400286bf105607645b18571124a22441a984ee80232664542899b132a096c0f2875b124a1714477885f0a6d003e542899b0106003420a83ef04920a1c44887590ae100364ca89a1064e00ac4cb800d04a6003c0ba801900220f8c29e8055133201c40148a97132608440a689128023094c54289a1133600ac4cc8759002200bc013839d15e60bca013c99500c2267a008c50d199e00ac1d58005186632ec1cd8619132a2434014899904a62e9c5428d0b07522ef419b8bf51a8e30240138993166e1fbc06e8a23145a1c444fe82190986042c3cb89e9027e25441eb80110fae1f6c47786cd00ce160c6cc832100b60102008c02d000a26644ca802b0a1a333c1d58c3319760e6c30c833717ea2ef45d38027166e288c06e8c090e2208641d48a2d13fa042c6a38a851a16130c3cb89e9027e25441eb800f005200444c988b10fde1d644cd80850032105442f831d1076040c173884905162c842e080cf0e42014c3d880910e160de4564844300d9018610e806680b72c84030402d93322654015850d199e0eac6198cbb0736186419b8bf5177a2e9c0138b371446037460487110432) (ReplayFast.packedGroup 6 0x18145d382b1167217d400389a5145a27ec3058411000a265400c86bf043a1d8468f84191a16002c6c28d470106007c126847b005a212c2b88cbb021625bc4b9890d0a1a1b2c241893d1296142c3c481eb0a7e0c64586402d90be00b40028999132a006435f821d0ec21e3c4cd89a10056265c0b9817507de104400f824d066e020c5fa83a918662ef40078605174e0ac459c85f5000e269451689fb0c16347c20c82e705160022016c0051332265400c86bf043a1d843c7899b134200ac4cb817302ea0fbc208801f049a11ec0418967083223041c2808f063a1574012896f12e60bac01c8827029e243432d81e30b32275417b40098f1e266c20c8d0b1332002c6c280051a8e32ec085890d0a1a1b2c241893d0a02252c41688470f4e1e243c3892503d6002436b8b0c803f1e3c4cd89a10056265c00280010fae11d4050831d00f50076005802b132e050c0eb40199a3e351c00e88550f1e342c65d8007005200ac4cb8019132630cc4d2833717ea0ea459b80dd145a27ec157874312a2002c6c283ab07361b9c134893d04c22654002890d1b32267c11c8041099221dc0f58d2700ae0504017804f1372302415b4019803a215400d8cbb1b322654003878f1a1626640058d8500560eac1d480051a8e1bc443184f51a3e00640f18a9f186630244b78973134a0e6c58389fb0dce00fc157893d0e8625444dd81050366011c3f983c1161500664ca899f10c6266400e8261000a24344d0802b132e0f6c1988029066e1e3c4cd8419006e25a42158019072e1f7416c82d70b622c6c050801f13321e3c4cd8419133e2654014801d00320e5c3ee89a10662218c0ed89150aae1af40ac401f8a6e1d6459383c7063e069c4b78973107606dc122823f04a2210401e83770ae5006643183370f1e266c20c8abf127200640b7839e803b1e3c4cd89991342267c1988995083200744c9802d006e25a4215801f0caa014c4cc8995133e0074016878f1336264c4d08331006e25a4215801f0cae195443184f50de2150c3ee88cf1009014e1cb8abf10f6244a00fc99313321bc43c7899b083224d400f831e805b265400e89931a3e00ac1d58cbb066e2fd41d48bbd166a03745168607000e27ec37389990de20bb42a38d990f1e342c0058d85000a351c0f18a9f186630244b78973134a0f04157810b127a18dc0d980471376254409f8743028214fc107401d801e181465d8d99133e001c3c78d0b1342002c6c2802b07560ea45de8997000a0cdc5fa8d47186626941cd805304ca00740908989174e0ac459c8a2d13f61b9c157810b127a18dc0168c0900aa2c8410b80051092347c3a185a30a7d01566cc800b1b0a351c003833717ea00ac1d48bbd05622ce451689fb186626941d58cbb07361b9c085893d0c6e1e3c68582af09761f044dc8141027e25444dd80470389014e01583ab197600a44cb8c330736001c4d2800f0c0a267c6cc899507522ef419b8bf5049e1434025802f1812014c58389fb0dce016c4dc87c100aa2cdc5118ba680b7002c6c28d47021624f43c78d0b19760abc0028141051e04fc3c8895115ce010443b8d1f1a4d014e4cf802b132e003c127804b005e30241d58cbb18660e6c00389a50c0a1e3c19b8d0b001636141d48bbd17ea351c5908079145a27ec37382af021624f45d384bb0f8226e40a084a3027e25446198d99000e0cdc3c78d0b00162fd46a380410472347c029402d8f1e266c4d0802b005901564cc89a1000a03d436f833110c6062c0ac86c50b8a170c366875911de09b43fa40538722089a017c9a10056265c1ed878f133614ec016caf30bb5008e3c7899b07de01d2003c0071329007e3ee8396800f00ac0f9878f003e0eac1d4817d18122c1c1d68023005a30cc68f8d9910b200143b9865f12922b9c685800b1b0a351c65d86e7151e24f431b800519761e3c0be8c0910b21dcc32f894903e62b9c685800b1b0a00ac5de8d47071a2c8400382af0e8625444dd8047038900b610e800513321afc00782b9005a04ec440871b14cd00b600289990d7e003c15c873512ce1ec40018c1f049a1c9c0ec84830a021a1c383877d108e20240bd86750ce625cc375402787c601fa012c1e70f1e266c27c84f5054a264a011c005121a265200fc02b075205f46048b07186627f2007cc33001d00664cc86f1157e24d40ed8836801f2e9c4ca878f13360cdc0148083001e13d44cc86f1004a007c38b850d0832342c4d0800b1b0a00ac1d583a9177a265c5fa8d470032003c3c78337004a007c38b80050046262468589a10016361401583ab07522ef44cb8bf51a8e0b6c68f899f1b320cc41ed80f7181232ec284839b164201e40038a2d0e2227f437382af007e019200cc10310960c742978cbb0fae1f6c55f896f12e620c443d839b0d9a24ac033805d133e2c841988505072e01e425d87ed1812347c0f38a2d0e22086434689fd01261b9c01f86ed127a0a2c0f5833314c61a82007c029001e00644c987ef166e00b43c7899b0106009400f87170832040c4258d1f004d00b619b8bf500560ea45de80dd145a27f42fa899518121c445d38a230432182c0028023003e2624286878f1a16002c6c28d471976142459080f3051d009e0028023003e26240058d851a8e0cdc5fa802b07522ef406e8a2d13fa17d44ca8c090e222e9c51182190c16))) (q (q (ReplayFast.packedGroup 5 0x1e43888c0903c62c741b84001933200044c989950032001435f8003133200044c9886309ea1bc42508542800723bc024400180061e3c4cd83370002020400d80051332265400c86bf001e1064014882b00261f6c47781d90d9a094c00489951332001400c86bf11de0cdc3c7899b083202043ed81d904a620ac36680290042006c0058017003a26644d0833d002e00544ca800500321afc477802b075632ec619839b000e269448682630f1e266c20c8d0b00160ea46a3882d15421404604828b160e27ec373850d038100765b08571085a212c46d80cb00c6082c00e4009801227cc55f8571085a0d22009c02b075632ec4cc89a1005230cc1cd8007134a00144ca8019121a000c3c7899b0002020442a826110be347c4b384191a16002c6c283a91a8e14dc55f801300120cf45508c09160e27ec37382af151e1d0c49e895103ae00d400f875f0d96120c41d894b0fd6059c3b48a6b04a1007e4cc899500c2006200ec135026e0112009c999132a006412980608013004c011400380022154130885f1a3e00144cc899500321afc003878f1336106468589a10016361401583ab07522ef44cb8d470fba0b6416b8027014232ec014890d105630cc4d2839b0006087400c4003849a076436682530d96120c41d802313e60164424853b16422e9c0188c090976059458382370dce0abc5478743127a25440eb801d006a0ce40db85d5161e0b4a000c85f000a26644ca80190d7e08743b08001157e245419b8bf500560ea44cc80291866006410e899500022afc1ea8b2100f217d400389a5145a27ec305878f1336020c00286bf0ec2217c68f855d058e15c42e2884b001210c2000c02d000e26640158029186626943c7899b0106007c002899500321afc10e87610e7a217c68f896708320eac1d48001005a1e3c4cd87dd07de009c00c89670e7a217c3a6801f000a26644ca86bf043a1d8400789a10056265c19f8121049e000c025853b077e1f9441580610a6e120c39186cd0b3206f40e186bd0d760caa000c013000200540f3808d004a0e941cb8c090602201c402832d160e0934366804d13f611ec0a783ad0c16002417440018026001c4d28019043a00144cc89951a3e1afc13183370f1e266c20c8d0b1342002c6c2802b07560ea45de899717ea351c20f824916820e040008ccf181232ec1268797160e143443d839b13d227ec59b8d27098601bc275893d12a215040e7802e80130a2c004402f929e00ea009c78f133610644d08013076500b600c89951332094c0304027934200ac0138996803f00a43c7899b13322684015899702e605d41f7833717ea0ea46198bbd001e) (ReplayFast.packedGroup 3 0x1e604800d0e21000e014878f13360cdc000800f083226644d0802b177a00145fa800310922c8403c87111812078c28283a1133e25a435f88ef174e12ec04485d9163616d2001c003157e1d642b8400380020cdc4cc89a117ea0024003878f13360cdc01480830006000420c89a10056265c5fa87ef00162664378878f1336106400889990b8623bc11a4011853a154c1cb86570021002e59b80dd01de1c445908c0903c6097c1b8821504560dec50c8051015e03042624009966a03743888c0903c6010c030899e800f1e3c4cd8419133209640f38067072e267a001c001066e1e3c4cd841913322fd412b86df1642)) (q (ReplayFast.packedGroup 2 0xe25c800180020cdc5fa8005000600a4000833717ea001c4cc878f1336000c3ee8a73073a01244cf400793262cdc3f780ef0a122c82002cc090e221d6400187dd00f200cc06e400380520cdc000800517ea26544868003025e04ec24180070f1e266c19b8419133226840f183a1042a0ddc50c8257159d) (ReplayFast.packedGroup 0 0x26640018001062d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008000000400000000000000044010000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008000000400000000000000044010000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008000000400000000000000044010000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 76, 86, 90, 154, 183, 205, 207, 215, 219, 234] 0x4000880a000008000000400000000000000044010000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
