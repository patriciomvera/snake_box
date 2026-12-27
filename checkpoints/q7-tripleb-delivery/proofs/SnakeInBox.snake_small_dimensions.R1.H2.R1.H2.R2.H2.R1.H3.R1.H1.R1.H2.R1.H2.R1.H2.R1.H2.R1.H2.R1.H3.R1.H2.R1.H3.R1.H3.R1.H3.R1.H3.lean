import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1ca1a432825) (leaf 0x1428d4))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd9dac248)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xde1ac1782b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10ae0e264)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fa3ec798db)) (.fork (leaf 0xda1ac3284d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf1ddc256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbbd702de)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x125643274)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63d4798e3)) (.fork (leaf 0xe21a432849) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c1380)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3945a8a5)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13683c)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x12620c09803)) (.fork (leaf 0x1e61ec39853) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xff5f73ec)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133e604be)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239454869)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xdfdb824c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac33863)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x110e1a268)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x4e01c)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12e82c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc357f2fc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61bc3582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xea5cd252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xb2d5e2ba)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1388c0)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0xf21dc33857) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd259d338)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1408d0)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c72869)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdcdb2362)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10de14266)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x10ea1b)) (.fork (leaf 0xe21bc3582f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf5de4258)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xbfd782ee)) (leaf 0x10e195)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x128649276)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e638c69873)) (.fork (leaf 0x102169) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe75c7250)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13783e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x13a2340e80d)) (.fork (leaf 0xfa1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x136e664ca)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 26 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e23bc738cf)) (.fork (leaf 0xd219c32829) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xe25bd24e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3545a895)) (leaf 0x2022043e879)) (.fork (.fork (leaf 0xb215422815) (leaf 0x113e2026a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x73066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc758723e)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13065927a)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb6d66234)) (leaf 0x11718f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12163b272)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x14227c1081f)) (.fork (leaf 0xee19c2b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x132834)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13be704de)) (leaf 0x1ee3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 64 [62, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 36 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 6 1 5 (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdbdb035e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x20230440841)) (.fork (leaf 0xfa1ec3583b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xae15429843) (leaf 0x10ce12266)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xda1ac2682d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf3de0258)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbdd742e6)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x126e46274)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1d21e434865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe65c5250)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354668c5)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11762744c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1322240c809)) (.fork (leaf 0x1e61cc29833) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x130830)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x121892)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x134e624c2)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da394668ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe0dba24c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023f44087d)) (leaf 0x1021fc3785f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x111e1c436)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x5a034)) (.fork (leaf 0x10116f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef3dc)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11f80e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13d84a)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61ac2582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x10813d) (leaf 0x12a8a4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x106605262)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd45a1246)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13ae6e4da)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 63 [64, 55, 47] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23a473869)) (.fork (leaf 0xce18c23827) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12689c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb215c2a853)) (.fork (leaf 0xf61ac2d83b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1348b8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5)) (.fork (leaf 0xde1ac3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf7de825a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x11e80c)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a64d276)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61b43582b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x129822)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb0d5a2b2)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x11b62f26e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xba1540e815)) (.fork (leaf 0x1ea1e43a865) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff3fc)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd0d9a244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x137e684ce)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 34 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [60, 50, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181ef)) (.fork (leaf 0xf21a433849) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe35bf37c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c4f89b)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x114e2226a)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61d439833) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfe5f525e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x120810)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x132e5e27c)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23dc798e7)) (.fork (leaf 0xe21b435865) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8d6a236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12363f272)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0xde19c17827)) (.fork (leaf 0x1021e43a839) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd7da8248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13e675282)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdb5af24a)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1622b41882d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15787e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1338b6)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1da1b435865) (leaf 0x14b866))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x12c828)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x125e44274)) (leaf 0x1ba36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf21a432849) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1288a0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc5a8b3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1e61cc31853) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xffdf83ee)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1346614c0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 3 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x148689288))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe05b924c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023c440871)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11161b268)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5602c)) (.fork (leaf 0x1de1bc3382f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfadee25c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc4581300)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d653278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xf61ac3182b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xeb5cf252)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11a804)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11e635270)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21dc2b837) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x123816)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13a66d4d8)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xd219c23827) (leaf 0x145683286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdd5b3364)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10e615428)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xfe1bc35867) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d8aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12964b276)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xde1b43584b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe7dc8250)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c728e3)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x11a62d26e)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0xea1cc32855) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x122814)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de39c6786f)) (.fork (leaf 0xe21a433849) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xe2dbe37a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4e89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0xba15422815) (leaf 0x11462126a)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f82e)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc7d8830e)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb7d68236)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12263d272)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x124818)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1418d2)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdc5b1360)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1942a845)) (.fork (leaf 0xfe1ec3585b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x10d613266)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xda1942682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf4de2258)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d88a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13b846)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d21a432829) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe6dc6250)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c678c7)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11862926c)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0xf21d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x101dfc260)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xcdd94242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13666527e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 19 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21a433865) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x12781e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3345688d)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1358ba)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6a054)) (.fork (leaf 0x1021c437869) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc658523e)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12f65727a)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb5d64234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x139842)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0xfe1dc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x107607262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd55a3246)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c54869)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdf5b724c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xd219c32863)) (.fork (leaf 0x1f61ec3583b) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x110619268)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf8dea25a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc2d7e23c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13c8c8)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xde1ac3184b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe95cb252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ea1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd1d9c244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1386694d0)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 5 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1d21a433849) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17a2d4568a5)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11562326a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xee1cc31833) (leaf 0x14f86e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xfedf63ea)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xc9d8c240)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13365f4bc)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21b43582d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf0dda256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb9d6c236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13a8c4)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10a60d264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd8daa248)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13f677282)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c63867)) (.fork (leaf 0xda19422825) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12581a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61ac1d82b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ae0e41a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xda1ac3282d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf25dd256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbc5712e0)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x125643484)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d21c434865) (leaf 0x14685c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x128820)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x17a2ec568ab)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1368bc)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1e61ec39833) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xffdf825e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13466127c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf61cc35863)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x110e1a432)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x4f01e)) (.fork (leaf 0xde19c2782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12e8ac)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc3d802fe)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12ce52278)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac3184b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeadce252)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb355f2bc)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xee15c1b817)) (.fork (leaf 0xf21dc33837) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xde1a433847) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xdd5b324a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0xf61cc3583b) (leaf 0x2b7))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10de14426)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x110a1f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x12d82a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc05792f0)) (leaf 0x10f195)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x128e4a276)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e638c59873)) (.fork (leaf 0xf61bc3686b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63cc6d8d3)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1378be)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xfa1d439855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xcf597242)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 34 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d21a433865) (leaf 0x14585a))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe2dbe24e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x14227c4e89b)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x113e2043e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14e86c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x130e5a27a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14a864))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xee5d53a8)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x11b806)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x121e3c272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x108e0a264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd65a5348)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x141852)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4738e5)) (.fork (leaf 0x390360680ca18822024) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xdc5b124a)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x10ce12422)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfa1b43282d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf45e1258)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x11d80a)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x126e4648a)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d21a432849) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe65c5388)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da394668c5)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x117e2826c)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x15222414809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1308b0)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xcd593242)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13f84e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 26 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 33 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xe21a433865) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023fc4087f)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13583a)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x5d03a)) (.fork (leaf 0x108a0f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11f88e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13d8ca)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xecdd2254)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb5563234)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11fe38270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x154878))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x106e06262)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd4da2246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13b66f280)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce19c31847) (leaf 0x145e84506))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdedb624c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x20238440861)) (.fork (leaf 0x1f61ec3585b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x10fe18268)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x85)) (.fork (leaf 0x1de1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf85e925a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x11e88c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61bc35863) (leaf 0x148860))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1298a2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb155b2b4)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11be3026e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1d432855) (leaf 0x152874))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x103e00260)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd159b244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13866927e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21a433829) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c5d89b)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x114e22442)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61ec3b873) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfedf625e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x120890)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13365f27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21b43584d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf05d9256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb956b236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13a844)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e434859) (leaf 0x185703604))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x109e0c416)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd85a9248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13ee76282)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdbdb024a)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x10c611266)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1b43582d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12c8a8)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x126645274)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f63dc79873)) (.fork (leaf 0xf21a432829) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe5dc4250)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc5d8b3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12222408809)) (.fork (leaf 0x1e61cc31833) (leaf 0x150870))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1005f93f0)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x121812)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x134e6227c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 26 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2023e440879)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11161b434)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x5702e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef25c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc4d82302)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12de54278)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xd618c2582b) (leaf 0x149862))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12a824)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb4561234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12681c)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe615429843) (leaf 0x134838)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023fc778bf)) (.fork (leaf 0xde1ac3384f) (leaf 0x14c868))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf75e725a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc157b2f4)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x129e4c276)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61b43584b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe7dc838e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc738e3)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11ae2e26e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xde13c1780f)) (.fork (leaf 0xf21d432855) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x122894)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x137e6827e)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xe21a433829) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe35bf24e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2ec4f89b)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114621440)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61d439863) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x12f8ae)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc8589310)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x12b826)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb8569236)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x122e3e272)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x10960b414)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x124898)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13de74282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728a9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdcdb224a)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbe15c27847)) (.fork (leaf 0xfe1ec3583b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x10d613424)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f636c5d87b)) (.fork (leaf 0xe21bc3584f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf55e3258)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xbf57723a)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13b8c6)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a233c668cb)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x118e2a26c)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1025fd260)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xce595242)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x136e6627e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 26 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 4 3 (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 8 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3345686d)) (.fork (leaf 0xd219c32849) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12789e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be33c4f88f)) (leaf 0x2022043f879)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11361f26a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x1021c434851) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc6d8623e)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12fe5827a)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeddd4254)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb6565234)) (leaf 0x11218f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1398c2)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10760740c)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd5da4246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13be70280)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 64 [63, 60, 128] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 6 1 2 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239464869)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xda1ac32863)) (leaf 0x102a03)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110619430)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x87)) (.fork (leaf 0xde1ac2782f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf95eb25a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc357f23c)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12be50278)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61bc3584b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe9dcc252)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb255d2b8)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x138840)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xbe15c0f817)) (.fork (leaf 0xf21dc39837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd1d9c336)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619431843) (leaf 0x140850)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d21a433829) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe45c124e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394568a5)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x115623444)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11620c05803)) (.fork (leaf 0x1e61dc39863) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xff5f725e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xca58d240)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x112a23)) (.fork (leaf 0xfa1b435865) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf15db256)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xba56d236)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd95ab248)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x142854)) (leaf 0x1ee3bc73867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b7674d8b769db73a6c5ba4ed99d362dca76bce9b16e139a67348a909dab39a45474ed39cd22a32768ce6915153b3e7348a889ccb39945414ecd9cca2a02765ce6514fd3b267328a7c9d8f399453d4e6b9cd62992762ce6b14c53b0e7358a609d8339ac52f4ebf9cd6297275ece8914a93aee73989fe9d7339cc4fe4eb79ce627ea75ace7313f13ace73f89dc9cf339e44e64eb19cf2272a73dce7b137d39be73d89bc9d0726bc7418e6f13413abe741899c9d5b226c2c74eab913e15aa754c89902b93a9e458887d0d722012752c8a3011e3a8e1e2810a9d430c7c7204e9f821e228a74ecb8d0d762e3a74dcb6d1c9e2dba74cca670bfe29a274bc1d7114d3a56451810b1a860442749ce4b0e6a1d344568e9180ee01c2747c30906d20ac41b14e8d93aa275c745c58b115139ae52c8e4d14b5399653b8a791ccf05c44534e7594ce23d45344e7195262a54736c1a5114d39a65428e55150d39de2d780c711553a1e5228a43142e23bc50c4ded945a03ec5174e899d1228fc5168a2f1cfa3a247408e73147e37b44f789ff141e3a247398e7f147e37b45208a25144e285c50c8a0b13fa3a1c4f64e7d91da280a6f6ca2f145a279447089e69d133a246f68e7314023a044f98e7d13c639e44e98e771cd239b47388e751cce399468d8d1912c5399673289709ccf399c4bf4e759cea2622738ce71132d39b673689a69cd339a44db4e779cee27126f6ce731d0239fc73c8e7b1426285450189ff13de27c44f289e713be27344df8ded1cde39ac4cf89a11336263c6f7898c9bdb26bc4d489ab020a37b2744ce731d0239fc5148a2b142e28647428a0f13fe27c4743c9dd13aa236c4eb4e859432285c4748a029d073a0c4c58e4913193a0e735898e9bdb17344514e7393ea394c4fb4e819cfe39f44f04e7f9cfe3a047398e6f1cd626c44d989ab133e26844cd898f1bda2632740ce7b138139fe73c89ce9cfb39f473d8e77138539f673c89d09cf726e472889ba9cf3271c72589c89cef39a473989b49cd339b473489a49cdb39c473689949ce339d473889869ceb39d473b8d191a2e258273bce6512dd39d6733897c9ce739a473789a29cd339b473489929cdb39c473689849ce339c47398d171a2a257a739ce6512d939c6733897a9cdf39a473589909cd339b473489829cdb39b47378d151a262572737ce6512d539b673389789cd739a44c08e6b1cda344468789589cdb39944b34e6b9cce25d2734ce691cd6344c688895a9cd739944b44e6992ee399e44e89729ccb22644b24e63801224ac0054e61801224a40054e5f8012249c0054e5d801224940054e5b8012246c0054e59801224240054e57800a23340034e55800a232c0034e53800a23240034e51800a231c0034e4f800223140014e4d8002230c0014e4b800223040014e49800222fc0014e47913e226c45c4e45913a226445b4e439136227c45a4e41913222744594e3f912e002a71ec83b001538ee36480069c731b1c0034e378d8a001a71ac6c3000d38ce36080069c631afc0034e2f8d7a001a716c697000538ae34a80029c531a4c0054e278c2e001a712c615000d388e30980069c4318440034e1f8c1e001a70ec60d000d386e30580069c3318240034e178bda000a70ac5eb0005384e2f480029c23179c0014e0f8b42001a706c59f000d382e2ce80069c13166c0034e078b32001a702c597000d380e2c080029c0315fc0014dff8af6001a6fec579000d37ee2bb80069bf315d40034df78ae6001a6fac555000537ce2a980029be315440014def8a9e000a6f6c54d000537ae003854b000937a600385490009379e00385470009379600385450009378e00385430009378600185410001377e001853f00013776001853d0001376e001853b0001376600185390001375e00185370001375600485350015374e00485330015374600485310015373e004852f0015373629580089b9714a40044dc98a4e00226e3c5250011371629180089b8713f40044dc189f600226dfc4f9001136f627b80089b7712bc0044db9895a00226dbc3d1001136d61e780089b670f340044db1879600226d7c2cb000936b616480049b570b1c0024da9858a00126d3c2c30009369616080049b470afc0024da1853600026cfc2990001367614b80009b370a540004d99852600026cbc2910001365614780009b270a340044d91851600226c7c2890011363614380089b1706140024d89830600126c3c181000936160bf80049b0705f40024d8182f600126bfc179000935f60bb80049af705d40024d7982e600126bbc14f000135d60a680009ae7052c0004d71829200026b7c147000135b60a280009ad7050c0004d69814600126b3c0a10009359604f80049ac702740024d61813600126afc0990009357604b80049ab702540024d59812600126abc06f0001355603680009aa701ac0004d5180ce00126a7c0650009353603180049a9701840024d4980be00126a3c05d0009351602d80049a8701640024d4180ae001269fc02d000134f601580009a7700a40004d39804e000269bc025000134d60028023000d34ce0028021000d34c6002801f000d34be002801d000d34b6002801b000d34ae0028019000d34a600080170005349e00080150005349600080130005348e000801100053486000800f0005347e000800d0005) (ReplayFast.packedGroup 6 0x3a54722503d9cae391281dcb531cfe2d4281ccb27160a2c3281bcbdf0e362f8281ac8a101d623940745033906a126c458503182de1092817c4f1010e08527f0cfe10ad2228a816c3eb1d0712647394ebd915a3c2c4568307073a0d02803cef9200e391a6f6c1df114d3a164328863117939ce239891308d53a0627882149cff39fc7408285114d3a0634588a29cff09e44554e899156095c7c94eb987021dc44564feb89463faa75dc8af085a3d02735c8a910d217d43244e658e6e1ccc7214e6991463a7c46f81149ceb0dac1b388baa05340a473a8e691cca3b1453a8e6b1d763ae47448e7f1d0239cc52a8a4314ae280c7428ded1406291452189d513ae03342e388a09bdb27744f88ded1406291452189e513ce03dc2e588a29bdb27fc4f689fd142228946f68a3a9d733ae45058ebd1d0e288275dcebd1d0e3aec5128a3d1d12295a73ad01d153d40a65598ab120522a8473a8aa2a0533b145388ecd1daa39ee80e8a9c9d8b3b1473d8e79147a40a475d8a269cf7294c73c8a37145a28bc5288a4511e2290a73cd02914462884742902b9d6e281a814ceb71d72283275bceb7205240ac73c8e7b204e3a0a815ce8d13b540a680889eaa04f409c45189a90ad226aa813c9a91fc226aa72ccb5f1cb22d82812cb9b1cae2e72811cba90db22eaa810d021114631441e48c4ea043313c3e08c50a03f407c4578cb5105632ca80fccb3090a32d27accf5919ba3f9466d4f599eb222ba759ccfd1cc233fa738cd051cc6341a75dceb914223aec8088e8113dd3ae675c8e711d1a3aca738d01113d93a364ea88a913ae3a3478d88a0a03b2a4c80e8a931ce222ac30e8a94a03b22940cd8a949d3b2e3c74e88b1057a2e3280dc8a910d240662fe8648a02f229c24c90131e1640560b281e503bd404e45381e9008e3c1a808c9e50122279a807ca43148a17842ed8e46a01b229c0eb8d7b03b5402e7298e44a0130adc16e829ca00f1a8437f50058f621eb445e5003915217f445488690d0a193a800c64f11513ffe2fe864e9ffb325c2218c989ff71c8c7234ff9915221ac3254ff79fe6195c7a34ff58eae22b27f9c65b0cbe3be27f8cb171632198c4544fef9842308c7c0877d11593a8618d8ea09fdb0d6c6d383609fd70aec20e4fe9914a065c24481c29fcf188c4524e6d9cda18744554fe590ea22a27f1c16d04293f8602a88a69fbf22bc24183df080d3f7621784311c893f6e05880b51c813f661f883ef1c813f5e23e848711753f56394872b1c8d3f4e45686a70f421cd44338fd18eb222b27e7c4d507ba132a7e6c7dd115d3f2e64b881119313f263bd877f1c8d3f1e49d879a9f8b137415787d908113f0e0ac8f409f8322bc218815908193efe45882b5085e3ef621388f908413eee0b38229042d3b96772846c9f733b942354fb7962e08bc58c4fb58bc6179445e4fb38c6618bc45e4fb18c6218dc45e4f2b8e963caa7d7c87d1e3222c27d6c6d11c853eae67184f519c93d6666d8cdd1eb23ea643688ac9f4f1dd43b98e469f4b229c78484a11f4723dc0ee4fa19026205c45e4f9f959e2b927cec11311453e6e3b088ac9f330f9c7cbc49908d53e564508e0d1c1217227c9c24711553e4622488ba9f1f229c7a588f91e0d3e36451827b02293e2e30c8f898be617ba7c3c46b123e11ba7c2ccc71cba332269cc907048d34de451827702293d867b080311a9234dc69c88a1114e16947be4f83915609d47a64f8198420dbc6114f7f992e326440d881d1c8d3df6451827f02293dee08a88a29ef3391c35087609eef16944514f75914623740874f7397fa30327b8cc5b1cb631727b5cce71ed53dbe451827b021d3d866a480311a72228469b8f610b4a228c46e810e9edb16b44554f559eaa33c27b5cf5519dd3d7e7af88ac9ed3202c40488bc9ec33d8401885a511413d9e15786ab115d387e45286231c3e18827b1cf6311493d9626b88ba9ec73894710861e9ec3237c4514f5f867a243419f4f5d914e127c7834f5b992e10cc64c4f5999b6137466e4f578dee253c37a4f5599d6397c6764f538c8e19147214f518e2e209437c4f459e8a22827a7c6cd1e593d3645582031e613d2e0f088a69e9320a441788af07ba11b27a3c7150e2e22f27a2c9330b913d0e35d88b09e83102c486840c9e7f2c5c1128b189e7b05bc24c81e29e771c1c4a787049e73229430f86f91c463be279bc6a710ce1f7279ac249115538d671a88ac9e6722c477d8ea69e6309144554f2f884624442124f2d8e821ee43cd4f2b8e92390a794ce5f09fd3c9e455827b049d3c9612788aa9e470f8c7534f218b5a228278fc3d508e13c767238ef90d5a1c3278dc07d0b1a22b278cc8a702de126474b4eef85b63bba78bc0771dda21ac4564f159c9a19042f885ee9e2705bc20e4f118c823c3e43588569e1b0564785c36d06d23912784c8351e0f076c4534f059102219441688949e07218c43c8efc9e03195477c4eff8e1225343864efd90ba254c42c4efb8fa61f547214ef98e321c4c7234ef78aba1c6437d4ef18eda3bc277ac7a30f3a22f2779c3270652390271ace350eba3bc63b78e469ddf0b547204eed80f21922775c11902363912774c4eb011a0852773c32506463902772c3e30fa222ba71ac8ad0eb238d43ae4ee386320c5c7204ee185fe0c047224edf9a1a347274dce9b16f1)) (q (ReplayFast.packedGroup 6 0x444e88991171615444e889911515ed444e75f911315cd3afe7638ebf15a13b1e80e8ec715793b8e7258d251dc63a4280ececf203a2aa28acce4b016201dc10080709f1739343e786451f15455e3488570a2ab21fc3034f5991261a3a759c8910b21407e255815e9d6f147c2284ec59d8a3ada808cec51466404480f8a4a9d9f3b147678eb314693e167c28f58a24b3e148925121a24244928a9cc95194945466498ca4a29f3254651514d9926328a8a5cc71190545266388c80a28f30fc7375145983e30c28a1cc1d1861450660f8c2ea27f3074617513d97fa303a89dcbdb17dd44e65ee8beea26f2f745f851359d822f1a74ece9d17913a6e59e8e9aa2672cfc74d5131962a2ca2897caed160144b65778b02a05340a456e512ba0522b6a75bca331d9d3b167628eb714113b165028a1e9dbf33d476f4ec399e63b7a766ccf519f13b566798cf8a25344a45624e7ba2522b0a814d12920522b1a768ced1155544a68948e7b1daa3b347618ec514e544a67688aaea24f3b445564edf99ee3b7a7aacce91ea93d6666c8f58a24b335c7ac504b99aa412a891ccd320953e166588f84a24332bc7c25027995a409a810ccab204d3abe6548eae9cdf31347374eb198963ac27b8cc491ee2408462a4f719ee2318288fcbcd2077408c5dc4ec197123b0274ecb8b1d813b265c38ec89d972e14765502597023b4a811ced7204640945bf8e9d172140968128b9ea047408c5d64e9b969e3a6a76ecb4d1db93b6e5a58eda9cb32d1c76c4ed7a23a3b5c72c8b4520762d5272cce5916c54476597911b96364466583911795e644565719113959a3afe55c8ec7a03a2a92767ca492021407680f901d1d9e3b1c5358a471d7d407680e8a96a03f28c4759ca0514353ad64cd8eb49ce3266475a4edf9dbe39c47598d029ce339c46854edf9dbe407c7598d00a03f39c46844f859f0a331480f8cba9f0b3e146675027a04e330c80f8cb8a04f3e146664eaf9d5e330480f8cb69d5f3e146654e6f9cde408462c4e6f9ee23192758ceb12042315a758cf7118c53a36746902118a53a367b88c5e9d833b047468e9d17313a368128ba69d83408c5da4ec99d923b0474e8b969d8340945d24ec9a0462eca765cecb1d923a745ca4ec9a04a2e8a765d02317613b4e7698ecb1d3a2e4a765d02517413b4e8118bae9d373a6c769903b16b93b4e72c8b6a9dbb3b74769903b16b53b4e72c8b689db73b6c769903b16b13b4e72c8b669db33b64769903b16ad3b4e72c8b649da33b447698ec314de3b2a768d01d153540468088ed11d923b045365011a03a2a6275aceb520223a347588e6f1d5e409a888c6011151443e1f688b107c61f2c457510d997a40cc65f510b8f9e17d43209080a2131f041e488a2a20f39340cf816902a1441672786d50d661a62744c8ab032e3a22804ce4f2011440e72683db02ae0542880ce4b014e02240384f899c9a3e2287fce4b011a01c27e1c8af08623f0a87ece5b0eee1f0a87dce4b00ee0c340384f2387aa3c8a87cce7f0d1943de43487cd10ad43d61b0891106c543ce4518d4d1a8a0452878cd5b1ace0d7a877c36511be0d7a876c9390f3543ae45486511262193a7bacf751f393d067a088aea1d3394c05250e7883a22c2872c64d1151438e32588a8a1c3194445450df8c52229286ec3391159436e7278698a1b31f7c45750d7900e22c286ac8051161434e7308520a1a303bc45050cf8b922282866c75f1159432e3ad88aca193399c44f8604a18f393c14e50c58eba22b2861ce510af9430620388aea17f39340a850bd866e22b285dc33b115942e619e88aca16f0d0445650b59cb60f4a859c33f115942c67258070a15f03a445050ad81e62282855c0eb114142a607688a0a14f03c445050a59c9200ba851c1dd114d428672b82cca13f103c457509d880a22ba84dc40b115d426620488aea12f10344575095883e22c2849c4271161424621288b0a11f108c4584e5d9cba12c2846c1d9114d422e0e488a4a113070c45250879ca201a2842c1c51149420e0e388a4a10339342f7507f8fc222ba83ec7e3115d41ee31288a4a0f3187c45250778c4e229283ac621114941ce3f288aea0e3398444a506f8ce222aa836c649115141ae3ed88aea0d3043445150678216228a831c24b1155419612688aaa057173c4514e639cc614b273ec435087222ea824c0410ac62292761cec3209229345278a4514863a1c73e9049149a3a1c5218a45149e17444518a2f146628748158e77140539f64508121114628b45198a1d205639e62df8a02a093412473c8a2f145a39f473c8a2d20ca4124831902b143e281475a90111d1a3ac473790271d5e2664468899aa0cb39e451690491142286450e9063205539f650b8a1d1cfa40aa831c0af14053e9e6108fa7184541861b08f0b06d60d9c0fa81f91175417e0e088a4a0bb0b741718e40a0b722c427888b102de3faa82cc0c3017e390282bc8a7033e05a474b5055914e058c0f28f4aa0a7228c13f804d02153cde79b88aea0a31ef4366870c9e7b0f847204d479cc6143c2964d519aa2351c79e504f8222228a826c473122a11c2813d027135939e673c8a369eb33d64670504b9eb2337a824ce7914713a3674689d8a02340444f45047811e09fc10a5045915a1a9c3da8758a0872f7c1818be0a08330843b88c22a07f) (ReplayFast.packedGroup 6 0x161c3bf8ff49fd73fac45852b99042207c7234db1874e0eb445d518f83ca463a6dbcdb71b620d8295bd25923a2391295ac2b506d243ba959ca450242290a958c04d0f7a228a957c3a107314ab634e8fcca55716d42dc8e42a553229471d8033039e422a921c7a124854a9e06f80d921b938ee01990a49d5b22bc7238ead0d4638ec37f52a5915a1aa4951c5891fa14a867b0804521494a7e45788a91bca379c2fd8ead1c4e400294ec49908ed4a6e37e86ff0ac2417c94cc82b090a22ba94bc67f0d0e3d1a94ad08f0422424a719c6f91c661bda949c8a700a2229c251816f03423a5a948c8ab0d121a0479a8189114947d6454868123e9430e01b90a49f673ecc861528f9fba3cba946c4cd09954a2e4558257032e3cd2944c197250f120c236528584f6228a941d0e721220ad46c48e44a4533be4914520997f2302c60c9208a5033be472386a30dfd49fe3e28858a44f489c37f527d89d2132a93dc081242949e623c88baa41b22ac13a920ca4ef32448a9920524eb327c6508f5b190a322a939cac903f62b2a938c8b102ca10c4797526f956e40ea936c4d71e5149ae26d90d2a4d33014808cc15184d438e45490e3127a4392743cef90e1d3b167628e872021499e2009090a4cb21a44545263956e39ec4538ad715b2495c55f8aa11da1488e12b92231151498673890491d69497e5df8bd2a4bb2b243168aca9a9322940c49252a1e3434485590f11a92391292dcc971042326292cc8ad00f60db47af5257959207b4565525598420dec6115253914a39148c280392115494663c8c8aa49f228c04790669ff322a44568e0f0b0e3fe2926ced51d85492e08d88a29c1309ec79a4fc998423f246114e0f9c1e382486252499f36382c7e852478572439a922c69b21b5490e3548dfea48307fc1008e40a47f09b479a523d810643a291dc8ab04ae062479a523996f63d9c5be5237988645cc622523596f61aa45be5203885a480a919c6a70fcd48c658b865d163148be6cc90e6a45b097412a88baa45744241de8eff0aca228a904d14522d2451c61d91491d624822914ce47200e1a84913c92d0df948962fd880f20d5488e2fe88a4a443095c452825f1ffe22a290fc8a904be095c80085f7114948765228a43026e04f4722521ba102390a90cce212001485e60c8c2aa42b01cc8585213985630ea908c2df23d1483e455827b241b068c798519380a2464a7a6c2771e99482e6dc88ba9bfb41d46fe9076a4134534637920518fa481e6478c9e9d733ae47225205a24240847aa91231daa3dac7615203885622ea8f9d1f31161480657c8b0ca3ff18d483c51fd8df2252437d51fb893247aa8fcc829114947de2c387629c33386487551f58bee41b28f9c42b092642428f8cfcd1c4241ca8f7c8ab1e6223f48314f798d4e37fe37b8dff0dfd38d64568e351de2161c7bc51ed915a1a9c4398fd0a3d7068c23551e98346127c23551e7a08e479473390d4a3cb13c40b790469fcb21dc7f288aca3c722b42c38f04a3c341b47049000a3bf22bc8d28eaca37f3bfc8df5045915a21cc82251dd816602dc72051dba06611ba7fdcffb0cba19848ed4ffb8cb21984331865d1ff622f28edc7251c8d4766819849f0e09475e04382171aca358c85351d5843223dc10d51d38412081c8b8519b89aa466a845c8a5211223cc84551d1915a0aac1b490b6a39f06347cb51cd828204fc45d51cba32e229a8e4c1931c81471e1de80ad0731471630d86191c85470e1ed83d91c8147060b590bea37f22c40b784f120b61c3438482bd094a439a8dec8ad0b0a21cc7825181a0b246027c4c6191f113c1645686a71e0946ee7238ef90d5e1c3a756c8af20e641f435185fb1c8d38de83e8e371f99467e456919f1d5946e63e387c91c8546de34e90daa36b22b42c390e51c1e43128d9c481232d46c634d9104a3331f1c8cc51af9fca135442d51ad9a96353485351ab89d613d442a51a983de07d478551a783fe441a8d2c80d101e391a8d1d10f07aa0f9c457886910ad468625b919aa33f01f4745ce8b11413af645688af055a430484f8d851d79467610e88e3043d3e8e4538fa31e0d466e7f28856a3331a7c882519788da240423a4f3d87be3cf28cac2a5218d464e01980b7031642928c8c2b9218d463e0ac9082a31b08241038e40a3170a9c863518983ca07a4785518782d242fa8c2c1e503d239128c1c0c523030ef41cc517f89aa132a8bec6f10de63f328bdc27504ae06241284fbd9f7a22c27f2cfe509ba22ba8bcc8a5007a07a484251778f8a3b9424088aea2eb00d40d390a4a2cb1acc35a88b109320fac8b25173875e1ed4456517185ca0b9c720516f8f9a1f3c721516d8f9a45ae35890daa2d330ac6168f81182a2ffc6024f05915a1e847e84e618f4e39843418f04a15b228485688d92151459e24082d108e1459645884f102da439a8b1c07b21a1458663b8c8ca2bf31dc6444e8d98d6311c746515d984a30d28adcc03182d3a466018c12a22b2f8c5fb511797762f3a812cbbb17a9396672c9024a2332c74598511d963a2cda76ccaf516113b5e57a8b0e9d7f3afc572501da03a2b02769caa71581446e80e8abaa0772a9c55d511fa046447c5f25023a04640ec5e85023a046446c7698ed71705408e8118bbca237446c76c911d1691446e889911b1665444e8899119163d))) (q (q (ReplayFast.packedGroup 6 0x229c45588a304f6442499f8d3d0f7202148278d650246359c09290f524064f442708f2909ae13649e788a8a7a322ec0f590a302d6390418688ad11524a8e43592a2a79f4a8c45653cd8f5243b26aac7a121d93dbe45588a31dd63c9c13d8f6f209e34f46aa8e40a7973f6c11f91c182ae47029e4d0ed11454f1e28e8513040a216c43588a8a78b228412b87ab26621e8401988ad114222bc03d92fd026a04cc6b392031ebe3d040ab830d1c814f0e45884f31f7d4f060d188af1a920aac217909f11524b4c8d753bf9f6e3cfc45d523d9dd648f29ded0e71b5242429ddc8af0bf23f329dcc73f0e86390a9dbc1ad1a3e0b6c01a93a6a76b047408f8e7d1dd549e623f9278a7670c2c2758fcea76341944738f30a75f080c1028854a75b0adc184918aa7570304852519187d246429d4c2a505dd4e9e7208fdb21494e9688487bd1d293f8e2788fe2a74702f49ce4f91992e32647fe8f90a7432c5c9808b18a73f229412b9088a6973bec9a55111a22217fc452539d811642c29cdc0a7015239029b1c433089622c4722881b26c54dd64359374a73330ac64f8c3b191e3ac49cbd31518f94e5615d90eea727127c74b50718cf2209c8385391921642e29c7c8b10932439a9c6c8b1093242429c5c43d102222c29c4c5c30b82390a9c3c8ad05564de29c2cefb22de22c47ee9096a0d3419c4729068a383067c8e053838f561e8485c53818b8622aa9bfcf4321dd4df636a90db0d621ad4877537b86c2243c1af5379915a42dc46c90baa6ef0aac722526582d208529bac8ad26ea0ab493288aea6eb22b41d590b6a6db4db44575373811e0d82745c8af10ce1f149b650939b56424a78dcf1b1d15417e452848920bd4dc695c8e511c894dbe31e886b10c14d4e9a988a6a6db436449f9072a6d739441ba8e44a0bf00fc82f53698a2622ac25d84c30b76228c9b49047114d4da60b488a6a6cf21ac8365365808e39129b1ce511c8d4d8602392f4a6bf21a443053598f9a4d629aec21d11ba0862851c8a72146234c6f6535b8b8a492c97e53598da246da9abce6d08e14ab64578e4322de4ab29aace431df61adc36890da9ad735ac88353498cee17149259348a6834d044545353808e4d4613f8e96a69f16ec451534d8f8a4d2e43e8860a49716b42dd924b11414d2645086750cf6229401c90a8a68f22948889084a68b19d433d9088a127369c6d7909f0f8a424a9a1c08f20d14d0631e901aa67f3a7c6ad9066a223056c88888aea67b170c795533ba6663a547f68e44a67302bc2df88a2a66f40dc5f3533589d213d442e4e398dfe37fc71c8e46a667228c08c8085209d4cc68558d6121514cbe18380b907724aba996c2ad115d4cae08e811f11754ca618482b923294c9e6d78e44a64b023487d53238a3a144c42b5321832a417a98fc3a1075e1b347e3531d9d8a3b3c9598a2ca63722b485e891921b9498e3d59109070a1e6a6c6cc2b229230ec8a68eb122424c547aa8c7d258e323c7b58c9f2042448a6c8cd911b1a3c1a904ce551c8d39c649d906ea4ef45bc8db52a5915a21ac952510d9ece40a486d5205a40a443493b5205915e4434648915325ca481291bd10d246e39c45f68bfb17ce4822930d26124c5444e8869204a28f48dc8a34e8d9ce248dc7464eafa21a3aba7b8d2371ee1449e93091269cb348d472c4ecba46a3b2a75ad2611d6a444c59b4ec9a46a3b2289ad235226939ee9308e7a9da34984768501d9d6a498480e5129a4c244a2811d261246a3ad4811511f9d6a498491a911f17ed446e75a926122354c6675a926122262cc275fd2611d6a3afa763d2611d6a3b1a767d2611d6a3b3a762d2611d6a3b12897d12b225d44b6895912ca24344348904f85a21a3e12892d10d2249409e8869026a0434434810514b9ce2452a8a4ce7122913ac691b8eb09cdf48dc6208e6ea62f39c463653159ce231ba7b3c6a91ece22b2989c4ed092a0f04141850d1cc54c467208ea1261f0ae41ad530d833a0684720530b82de0872984c8ad1c864bec34d8fd0a60f06ac0d68e40a60b11c44818474a60740e45788af8a603198432e8e46a5ff20d42354f43857a3d0a97ed0a7119e4342922c6b324894316865894921894bee39d873d1c8549fe433927ea5f3228c056904ea5ef229486f893f1fcd4bd684689011e954bce45683071e163d7a951c7a525454bc61b8837711753c6e78d88a8a5df22b41d08f5ea5db29142e88a42a4d322b46008f8124d14bae278816f042d4ba63e291a520f94b9e45581a304ea4192972cc9f19423f2c6438c8aa5c71a9472352e18d0241d296fceb524c22adc75f52dd8912065c236892108dd4b6e4558257032e3c9296cc489031a11c296bc8a704ea4b560b78deca5a718f410292d184ea3c92967d04317a62edc5df52cda21a324493a9153224a4084965cf552593448c7b592c6a0531b2c3678e42a58b204421f88b0a47319d4454512ba4c244ac91c8ab51d324b1481452399cf640a274cd257154139c6633910f18d14986533926114ce29a47388e99115139c60ad88a4a4c322bc8888a689d6b3ad493088a10ac239c291ad235247222b291bcc45188648dc3db88a0a58f33ec76f52c59da244a2961c8ab015609ec91d52c19ab6356486852a9915606844528257255248ea95fc8b10576125c87352bd84be488c83652bb915a) (ReplayFast.packedGroup 6 0x3ec45654d8d959207f45654e9d86ae304280ac499116138967128e46a0b734cc6988a451486487409388a125da228a963c8af18e631e4648915322423d549638f6b22464b969729020a427484c758522f9eb63dfc4584dc797be1c6c5f04dc99b92371c8274e8d97be245c5f0515da2ba3a32964c3531821458663d8c91259a454c639912122c23d54650902125913eb63698faca727229c0d19392a7a3145c44788aa9fcb3f9445453d5914609dc827512d8322065472052fda5fa228270bd203026a04ec7ee4dad9b5a3912970c8a50abe4b82715c8b10932423c488938ca4c3229c45581a3165a3bec458849924c22adc8b788af1eb6443c63a8c87194e120c92b904d260a11cc61985130a3a33447158e4d1c2e2b84575912d27aa1d0439a8849182222b46008ce5061e3e045f993d1245e416c5e590151df645bc88788a727a23bec8f288b0a02b228c5168e791d8a449c55f8ad315d22bfc80a8af115f22c4c81c9131167244cc76e8ec91d3a363416a8fdb0b4a228280ac8ab114e1694450827525b5416e82d88a6a63b228450c931ca45f2d0c12d8b40a7a322c445384991156068c457848308e64c144558239114e22c424c88ab27a234f4458924102de13c491753d1914e22ac0d18f189b1b2edc5e1903717ae44ec5f58f7317f644fc6049147183236329eace2b1c2e39344558efb1162229c24c81a3221e45bc457848308e61474289904d260a1b649ea93d1047208cc80a8efb1162229c24c88ab0346443c8b788af090611cc9e8823927aa38ac70b8e4d0a3a144c82693050db24f349e59109254a056445493c3267d4a9677d88b1114e126445581a3221e45bc4578483209a4c1436c84730a3a4f2c88493d104724f34451901327aa143c28492a5010a413c09193d2a02b40546ab8efb1162229c24c81a3221e45bc457848308e608e480a88a104664f5428e85131a92228445888a7093222bc241815911524f3c3de92c09a9335247d487bd2581355e3cd87ab1aae34fc9e788a89a7f22844538e45230a00e469f8f8e9aaf1eac3d08d569a7f350c8544d57915a2284998807b00664bf46b38d571ebd405680a88a6a58344244519013266639129e7c8af11624f0e21793c3279d4cfe45384991146404c36c8e45267e43ec69e8085209e359c87a8d579b3a355c72053d19df622c48b788af221e229c45593d51c56385c72684990346120c239850f0a3a142482693050db24f4445588b1114e12640d192c1035e4b5a960c8ab114e068c13a8f24a7a34f4477d88b122de22bc88788ab27aa12640d1848308e61474289904d260a1b6412b8f271a92228c7d490ed279a1eac93892c11c894f4645093cd11463c9c12993cb27a7229c45588a304f622c424c81a320261b644578483221243ec9e993d1010a367469f904ea7a3442445388ab114609ec80988af11624f4c04293d1209e3d9c0929203213534fe6b390f4a7ab16c499c88a0a1f724d479652c1a5824cc401987a1115a496487d8d9d1c8138ae4558efb1162229c24c81a3221e45bc457848308e6147482693050db2390c7958e4f1c564f5469f91c1279a22849c2916f115e443c77d88b1114e12640d18483209a4c1436c84730a3a4f3445090ed0f5634fc2878509047208cc9eb8d490f7a4f129c2c27525b5470677d88b122de22bc88788a7115612640d18483209a3cac7218e4f1a7e38ac9ea84730a1e14742849305114609ec80991c11142095c96d93c522124e140ab81591ede34cc9e95385a2de3bec458910f114e126445581a3115e120c826930508e6142428e850f1e56390c7278e2b27aa34fc451827b2026470445092db278a442410282570a264e140f281eb03ce3ea47228f6f02d6442445888a3010a413c0929203117613849c653859156081445388a31df622c424c81a3221e11cc28e8513260a45bc45790a302d605947b78d33278622a49c28fe510b5352601c81e903953ea677d88b1221e45bc4578d33085e4f0c9c28f411f52216a9e2c8a104ae1b64457879b0f564f147ee93d71e821e8445653d782ae06f40d990ab1f1e354c69e8e40a3833bec45888a7093222ac0d1910f22de22bc241904d1e5611cc28e93050db24f2c45388ab114609ec77d88b10932068c809916f115e443c2418f2b1c86393c69f8e2b08e6143c284930527a24f4a9e5c9350f354a968b788af1df622c47ee8483221e3d0484d88ad0f4a4a944544d3f8932068c24184730a3a413498286d91a7e08fc9e588a1279a228c05e91c0a7ab22ac45888a70932068c457848308e6143c28e8509209a4c1436c93d527ae442445588b10932068c457848308e6143c28e8509209a4c1436c8d4927963aec6aa88a304f64cca75dcd331156068c457848304ae463c88486d9115a3aec0ab87bd1edd3aee03d88af0906417c8418ebb03d6079c45d813506fa0e9c97e90b50f521c6c94d4d499156068c457848304ae463c28e88b11a9210bc9e193c11156095c28e93c7017622ac0d187a11e4e4f229e0c8ad27823d040ab8fdaa7af22849e688a327ae02f4060823f23814f5e45188b1114e126445581a304f6404c45793d127a54f564578483114e068c458879b126a228499c8257231e4f146a493c327821e8445651c1a38239029e9c8af116249c472284f11f7d4f3e42d886b1fca22b4155909ea7a3)) (q (ReplayFast.packedGroup 6 0x6648e45119a23239628acc08d061a4562a5fc8ab04ee39dc8f754bd9c823f6c77390fea97735fc6c5919ca9733a448ae536d915e20349b654b786c6238c1b253399156146499c54b5962e08a458c54b384ae4b4aa58c277032e095c055851304a152bea0489471156147497354ad9156146497354ab9cf2228c51792b31d8d52a694c846ea773390c9dc90daa94f13ac823533991560314906531d9cf2228c51692ed1d8d3b3e73c8ecf263939e65018e792672228aa1fcafb161a50faa04c205281222aaa16c08f2859529698b8bd6a9473904046835aa94318e431d8e42a93f3f6c7444ecf9d9e3b149768a2ea93b444482f549b915a1e847cd5499891211ba990c8a500664c82904c3750ef64822a4bc8a10236518aa4ad3771e1639147ee90a0a9273d0c3855491a83a2c8459a548f86123902a46cd871c89522e6b98214a9130d6c48c835ca8ff51fc42a5487a4d24a92a42cf0b256a0d840428e44a5474a8c4564edb82ae4302881c16d22055076a0e8eda9cb3507472c4edda83a3b72899d41d22653a6ea0e8e9aa0475074811511fa83a447aa41c8a3077a0c1c04790f51d2a3c2aa40c38d07220d6aa3fc94510bd51f64568e451e160aa4859547b83fe3f8a904d2091c8951e645180ab0242413aa3bc2b1218d51d61b0835f22123d0c38754739fc201449588708a8e30edc0958116a8df32144589235191e48148a98c79222631d47e58c9ea80322a42c49400a8db22ac13a8f30a8d7030c02690a4a8d3133c2699404a8cf134c86954659156144c9735463914200e48565461861e1ce4456545fa81638dc7138e46a8bb0f54a2dc48308e151660b78428a8af0d946af835aa8ab139c279885ca8a721ac3988858a8a30b7ca27c49f1f0d51362f893469e1f1cd4787544b91161d0442a54499df2401c2ae91fca58b4e2c9628e44a88f4c0445454458912065c23652e791564b9c473920ca8872b2431a8acaa46348c4454544197be1c9c5f0543f96462bc476c5371a58a4dc2712cdfd1c4a41da8afc7a10d9a3f1a926d41d190a22c476b8b21166a3b6c5df8bd317ce2fe46028c15184e4a9491a8c8f22a63b6488c8e59222e4454748915d18f6322c65090211f0a3d549268f6b20963abc64d8c9d1f9631d48af5419992e326440e9418a87b219c9a6543b8c8a4e22a1cd0df125a41da888d111115150de45485850c8641b29b8d38b26e150d613b821b1afa0852a19cd85213d50c64458f53269950be9f8906ca85b09dc10a542b916205bc9c754298c82190c7214fd597be3f545f05427a5c62152a12cfe509aa2172a11c8a704ea068c78c5421811e0ef41ad50fd8bb243f2a0fc5d70bba3dfaa0ecb4327e22d02894d129156e2afaa0dcbf517e60c3c39c88aca833325c9b18c98a82f22a4434906ca43745bc90d5415915e17f43539413a0d625547e64e158ba617547234e039c06385472154119fca12cc42e540f9b46369c8594dab8f421eac9c18dab21b93c4e45884e91e2550369cd8ee2a81722bc86c894b20f9502631f88a8a80f16cc2db8e42a80b07ac0f388baa807228c1de8e949fd722c47f584a30576247484a5401915221ac340864127814ffe5518ed3114a2b4c56a9257156a40ea9fec8ab0172095c69cc8ab1a723cd27a6cf4d11554fee34d8e6521b54fe66138c292082304474852e3861e1cd44564e8b915e219c8d292e91d1617e4971538587d20fac9c24ec19936409a8a5c1f103f23c2a832c8ab1f2623ac83252118a324842898d131160a2c42765c8af10d23f3298ac8a910d24782968c8ab03464b427b4c8af1ed222f443790d8a07f228c75083bd1fda40fa737ce6f2629452673791489db73b6c7654e7b9cf62b5a894d12915b14c5698a914aa46b4c5463f4f719ee2309461c4ec99d9248d47608bc8a7ef3b245e253179d922f0a7b8cf71262d3ac661e8eb0a70b03249c253f5a672169c45153f3a67216fc45153f1a7e222a4344826511414fc6452868511514fbe99c85bd11454a0e94188b0a38337948e0523d9a6648f29f6c8a102364e6c85352779bbe49da9d6d05d1c823cf49d652e9a5d222ba8dad1b511514dbe39a936e9ce339c445553759fca4dd26b5c63d21ed35c66b88d6aa31f463c45252458d9649129f5c25704be488c83a52918cee4a42915c3b9245545b63a2916ca7d3219c3e28856a3631ccc8d8517585b645d29f3c3d90572462a8d9c2d7236540c645884e920613b8e68f8ee29aaf01346ab532985aa0fa499453598e924d629b1c44d26c540261ef8309054e40229d8d3b11155431686288aca5eb4bd445353e58c7217c430c9080a3331ccc8cc4ed3a24e3b4a8b1d16311414f8e28e885aa7c3228c041904ea7bf393472053dd90fa217a9edc86b10b54f661f483eb1c814f2631e8856a6df222c9b753c78ab61bf29e0c5f120d94a6e398887d24fd42d6340901a9aab21f477e4ebb9f8e3cd42d880bb11413dbe777848108d94f1661d8eb0a383470445753d780a242929c2c0cb1c8147068d285fb21b134fe2fa90809f5309d40b4821ea583080c93e50afa14e239c85753cf914601347c64d49877e0e6273bc0bd0182390299cd3391cee22827cec8a3209e234c7ce5147a28e45226abc0a9031638ea9e9cfcb11614cfe451904f11aa3dea8abd15710714f0e61392a5a62e30dc7b853cd9592) (ReplayFast.packedGroup 6 0x47066f391c0a6b716b49ad88a0a47b34c491e4ddf9bbe378488652779bb649da94ec3d5031a120c94e51a1a21e46826b8d3f104cd372e1f28dcaa52f140c94b51eda3da22b287ec7af21f93cbe79788b09ae735cc6b853e786124f9a754d1111d514fe69fc9268a99f35a4a674e039bea380a72cc039023607a40239086ab03560472c504587424112717c8a3265638bc45d520b823a047c995920b28de1114ab85565948a290cab2921c9c37386c70c54efa9de3262ac8ceeb1d3d537e16c94deab1f228c1de808f2b1e414c8c6558f91460ef4a7cc8a304fe023ca7c94a6a6334c6472c54df8316537aac6c447088a3912a96d52d192d562e40a8c98ab1308546ae821cab0f2c8488e52139836484aa0ecb05287d3ad675a941cab0b16a42d58e42ab0744fc60c914718564f14889cc85116222bc6398fcb2225481e8a692069f3f3e7c76b558195e24c62825d39718f2323c6458c9f19364084825557f8476090410a557d91464ccc99d8e691c8a022c0218e40a0234044758557ba92e3c2a811ca19204555e645283f707fa421684188cf21094ffe9ff94e6a9d72fa4a7555779dd63e72988c4e7063a228ca1082b9077a023ca538207041241648299310aaeb50248f25573914e2adc92b9022a8af0aeca2b4f6b948a04b45215539948a290ca9c921ca0973e147578f5520963b347b58edea9371a843bd949aaae322bc84f88f3213155b6451808f1b4a3f84ab6556f8b0e1dfc862556d86b64cec7a18e551df21c2a94bc48b09a24a5a872c27b04a14a5e1d2826321a5532e0c394caa41722bc08e811f24163baaa87ca43025e543a7fbc8a91fee4a5c872556b9a7a4902a9dd53b114555a603b939ca017325c64c8f7f089a112c805556785e2542aab2ce571c29558e83488a29b4b36944515561962e3fec58c555f962e2c64a7bc22929ed372e0c38dcaaabb0ef49b9555b84fe419a834c08f04fe41a2aaccb1716324e8411682292079545664792cd22a631e463a8fcb2a2942260f39088aaaf48d46474eab9fc23aaaaaacc8f1d624e5aaa9cf432911482e0ac920aa6c720749b15537954622944538ab724ae54da99bd33729d555465e99540aa5f0ef4a97554f9842308c1b98379117548de5e59037246d553609c8e16aa9709b4792554996723b72aa3cc97258a3262987c4e71c823b9c987554595a6539aaa1c1912205528e75094a2aa832f9ca75553f90d6190c42b553d807e4e7aa9dc27f1d4954e672a8e14aa6f40ec7cf5535a2120e347e355338f4243b2a98c2ff214154be045835aaa5b542464c552b9f3e2beaa94cf9f1db148266108c2324aa4822a93d04b1ed554965e08bd2a4131dfc904552397ce53ac60254f590ce53d2a0dcc192426506a91bcbd3246d548672b900eaa3f30549e1551d966a5072a8dce451dc24282a8cc08f2869545e60c914522d2451c9e2914d272e323ca8acc9f2a2740849655511a8523c3aa87c131117554360479052aa170adc8635457a8ae3b82889d14d272e481e9039112aa13112c2268e44a49b1a9c4339248a573325c95c8c98a3230c8c8c853f9980e30549fc924d184d42261309088aa0f02147ce5175809a02a48ba4e2f84e63a7a6e5c20729953fce7f98ff69b9b228c0478dcd1cd2372c9954dcd91463dd46e690689b4b023c8344dcd9b9a4caa6a7c8a322121ee48278eeb1a9e36941ae5115a22e4452718ce311c5e3e6a707c8a90b0e383c87155058ede4312a81d06911454f2643593c8a03322a44399018aa032c5c1168b18a9ff22aca0482771e6153f618e83a3238d447e84f909b1fca447aa7dd13f228d3d362d685a51e9a228aa7cc1d520cd45ae34f916a9d8345349cb8ec0a3db16248f654f7845a39127e4d2551c8a30841ba8c22a87b1cc4a1e4ec1991e31e464f8c8b1d824b2a9b5cc21184649549b58fc8a9eb1a9c7e854f39ca6391aa78c86b11513d1e7a38e46a51b137c94654e39ec2538aa77c815103222f2a76d11121053dde0268f76a5bf22ac1298e7984d63cd291fc8ab04a648fa926cf8117fd448e8918f6aa8df133426888ba9f573eaca37541b9f56506c92651619f564582963cfab258d48167d59204a59b3eac9665237a8363eac91b54c9a99239e496f51139f56444a88ad41b22293ad673c94c91d6944f6a0d913c9ee7506c7b9501d9cf2407288dce7922354c6673c94c926313afe73c94c91d7d3b1e73c8ec69d8b39e47624f9fa9923e7a897d4c9225d44aea64912b15da2c0a7aacfab1ea93dae7d58f6aa9d7506c5fc54e9a9922baaa73d4c915d15396a0d8bfaa3db1ecc8f64f478d5e46ec497870a9e031ae486b4ff79fee3c047a354e380864292a70c157217d537e01b946aa23f4444836520ba136482c8608dbd2135408ea64941b1cf2408c88a914b223d4b2e7d5912525954ae69628e532571509e1859426a9bb4b1484a54db89e250aaa6cc5f51d95535ea648e7922363e7c74c8ebea23b4474a0e54d58f7a457aa69c8692791534615c835ea99f36bc6c58e449b5b350c6a68f8e9a9f359c6a78daca99b0f0c73152198d4e526a9edc73527b5452e7468bcaa0732c4c81c51a9a352452c73a519b89aa3f948cd895710b5389e7139218a997055c8c354c995be502457054c78912465a981cb0516224c0aa62c4ef1cc5530e9cb8c8ea9831b5436b8e42a393)))) (q (q (q (ReplayFast.packedGroup 6 0x17f479b55d98c7a222c7875415915e20a4a0a55d78a3211baa66c4ef2999575631e95d390d6566aae8c4f12ba140ae49b902aaba30aeca2c4f578f66157c7ab55cf915e20a42f987cf1e6d573613f8faea71b22c40b7938cab93068cae455cbaa5e39040288f18ab93146423b4e3583e63912a2ec18d28b9490e9218e34ab8f16ecad98f20ab8b09fc78c545b831a516aae1ce6d1f0d433693c9096a78318e49e04e359c6a3bc4866552f834e54baae0cd7f1b12428aadfce671d2d56f633a88a8ab77480c21455b984fe56b2adbd26f2b6b3a64aa255b39146014c13f95a8ab63329c81055af82ca4e32a4cc18d29313b0e4398ec2ab5b13a40b78214a61713a4985526f9da649bca73559191464034ac855ab8f423eb4a9a55a991460f146d255a79cda11aa825cc1127f245a49528eb12095562eac58c96a0d722bc6f38deb0bf23894835552f833e3902a49c63d0cea563a915c719245541163e99244ab37216c4ab8856a7c3228c08c93e0a937228c05688a304fe023c1de933aab1f24dc837505991464164ac7556f96423b72ac6ca45148604b482d958d2a1d53c698b94f0a9fb3f8479d523797ae304491b539f91164f6a905c8a1143252aa929cd2d1a5634bc9294eb797d6539291bcbb7206e2efc5f594e5246d54f6a9e88a4a85f422c9a3942ea6e71a9c37b4f8381564a2a84dcbcb206e4452a0dcbcb206e44ec5eb8beb29ca44fc8a3941a9dbf0b941ef846c9eab3d5476f4dc59b8a2294453818d213622847c185ad11413e0e9fa8f82a137371445288a72136229c9b995991b8a3adc45783dd114a120c9059196a4773f848ec53739b8a229475b88af09060f74453919726e6367418e923b22be44243de88a31b96023c773939b20a548ee452818d090622ac91d825703a24e7c841803329f94dce6e288a5114e426c2758dc51d6e22bc1ee88a5090622a443588a71b96465c36c849f2066482c8af91090f7a228c13f9373011e36941ad804d1b324e6c720956d04124c94ab754fd82ae3b9a84dc8ab04ea48ea905c38b072a16ec45788a5252e1274248818d09060f74451920b1f3a022c8b881572182426cabc81d303a239a291dd3f324754d8e10482071edd3a1e03d90e8a83753a4a0d50fd8e2a43f295dc6cb0d9e3b0aa87d50f148956965828eb4a5e3470477c51e39e861ae4a104f479df23d1aa82c5872a093ade6e288a5114e3adc8f192f111525694819849f08ba4aec3538499116221cc88783dd23823a1c18e84eb0f424d8c04783bd29fa526c1b055a58b76228a8f1ceb7114e1b3424c88b10f421a9c6e288a5115221cc97891e32b4a566c1c5839523a616eca7c51e3914a1e8436692f110e61264458849d09220634353959922be44243de84eb114609fc0478da5009a011c0ea9047042e081c1048ee71c824dcc1ad8fed1ad23664722846d2b3608842438e7523c53a1e36687a10f721ae48fb8e86a5771e8436692f107e20fbc353959922be44243de84eb114622a413f8d57273621cc7ec8ee704124dccab69325257553f618e83ef07e2477436683bd1aae471ca7e92af1fb241148f1808b1e36391c77c90b10dfa12f46fb94932a5d569643987a10d4e478c8fb93630b76228aad1cef92b4646eaacdc18d08da566c94c8483244a3be2ad1c5651dfd56866138eb0a1cb02ac872559f90462024839527785ae531aa1dd3f91d613ade45088a7114a06346e28f4cab37063423694c72b354d8e18983a1238e1174275831307420ef48e3937323a60ccc2654d49815a35229fec8ab032e4ff27fcd3f717ad50f6445943ca203082488052f19156065c12b93f31a71519e1319466a3ef1dbc8fb4fb5948a3ed4521559ba5321bfa9b9c4eb26e53b0e72191b90bea3f32a18c5c328613c06458887d1e013b5676a8ec29c2b291470a8a42a1cb095c0c490e49b733b1481d54f197ae565e5f594e8ab3b022485851cd948a47345215555aaaa327aa20d54129d6510488b93a1223137164528dc508a640cc22d85130a0222acace88af11521e84acb84bb096a130c26094f10c7a55c48608db922220564acd93d10a221e847a7559bab36127c453559b8d9a4fcc2dd9535114653e4905808f1fda0d841ad904f1b82104c13888b1094e566c97884a91ff24d8c75b844eab2f565c450543da87a50ec36886b724ed5676452959d1162567c45488730a221e8428988ab0a0240cc22f8dc527e616ec45195a1093e229aad0d1990d9a457c9c495350f72229c726849104fe355c77384eb011e413cab6836126560dac8f1559f8a2622ac2d688a0ab3b1264453559b861639d41b055998f72457a905d20b115d565e2d688aaaa2f4434a8b5595983630aaac9c0471fb938661de913ca8df3d0c7de513d811e3e72764d05920a5433649890ccaa27325c9b88c98a2a748d49638c8f1eb6327c8a99512a81b3494693940ca7f71b446f093faa76f348c69093b6a26744cc7644e9b9d363b2289ad13322693b3674d91349eab3d547664ed59eaa3b52a72d4e522794436a728c0aa9d353946044e7b9cf653a2894d12929d13b7659d8edca9cf2b54a734d4f8f7a353aa5ed241297950c63a094309c1f383c4565475a6f651d2ab7d56f1159526ea4d88aca9eb53d445654ff8c7a53fa926d24d115945ae397916a9e9b4fcc7a654b1840652c2a6dd4db1161) (ReplayFast.packedGroup 6 0x9fc45088a7031a3c1c8c281eb27be021403d8db724793f0677d8e431e564412b22c5130b5a22aa9aacda321dd4d16453804d0a264d142d688aaa68b59a426188a11eda4da47205599a3223d9c28988ab2cd21304261851127a21d042e188a7031a16ec45185ad27e6170445095991e9e1b3445687ab268a22bc24182ab26aa464428887410a2622ac9e88923098612d4b3485c3114e16ec45185ad27e656644568f67031a1b349a288af0556120c7a787ab11421264b228fc11dd64bf403b807b1c8246140268fa2a6ab22c49aa8efb1c9a4f7cb0a8e4d08be55a2b0ad0a31f46399c026804727ca390484292152c2a39129efc8a103ca461477595cd80f64bf29a2c5ad1142170445387410c7a4d148b695cd281a4e2402693dea6ab1d049aa539d874e480aa26c1e528994b6624f82d125b14a8e4568735254551360b18deca42b01fc90a4edb915e120c76d88aea68b21a48b78860a03718f433a901aa81b022ca064d3b811642c2b2cc4c31eda5962b31c8af2ae2120c8608d851e15464626084bb0986144c4558511114e464439a85ad11421e849f985bb0d9a5664a9a9654a54f1e84acc95352ca93db6045940ca323144c45585ad27a2144c25d84b50982229c8c88f6d08be115c456818d115618f4b3484c311424de48c49369254e2114b3190dd1e3601dc7208e491a763cac9a2944d20d94a9e453818d0db24a9c9bc88ad0b76228c9cd939d114e46240c680771c8234f47d1539da1ba498cb2a5663914222b445588d92cc622849cd939d1c8234f47d156638b76228a953c8a726f222b48c487410f720d3c1a385bb263e4fcc7ce88a321ba4a9c77580d72c2a072a7b6c8ad1eda16b44554f6d91420da49bc51918a2646447b688a0a32322b44538513115659a426084c326d255a42dd88a2aad34e6c6ab95691c8159669b48e40acd359a4b2c88b12322596449184bb1b3250ac45356599246144c2858501097612d42609659115259a445596631b32115c22f8469282e44243de87b906b6023c4515417915a393c2d688a126f2505c42888a7235222842dd93891146428c73393e5210a35e4785827f2025505e2d688a126f2229c45691a906d2170431e85bb263e228c86e85c327e64e248518f1b1df6399c9f29085222235e48408f0b2af63bac3328039008e0984a0b90871cea36ecab856639246144c25a84c12cb259a426184bb1156431cb3193f30b5a16ec45093790686595ab31c34b26f216b44504d95893e516a9a6c869269959a628988a92cb222b426084b509761444280850b12464f44b3488a92cb222b415388af10d236547b38513115618f472784c10976144449193d11e360cc419a9663114201ecb3090ef2862170c2e08e432cbe39acb2e93492589598628988ab0b76228ab34c8ab2cd2365445596610b82599445556698b76228a91ed23d044608ac45d534d8e824d32b33d29908e1599619782a7115e365c7b38e4f0b8616b49f9938922de22842fa8ecb25324bf408e88a7031a39d42488470acc71ea47a785a521de228ab04c8a7031a127cb045661a1de4e0c7a7565f915e170c9c485c122de17d486c565d9f7a229ab2dc49925b159662888735098212ec2618513115616b445087a12bde5354366953527e6595e45396559146023c13f96172675389e8f08e271c8d594e4548873286e45ba9ddc8a7093e014c9dd5651845a48f2935c3ad24d54c3698693d6a72322b49c890baab6f449c4538ab7157e56dab27cd311a5602147858360ac9b07cc453564b914248b4856564986120ae4877564786da021408c90e8ac8b05aca705605aa0e5812b21c8b102ca428c6c4908eac833b3c8938abf2a8a5072b1fc3eb07d24772844d089114958f645882b907d2536ab1dd2991e6d58e664f92cba0424b2ab1bc18d09063b7ab1ac88b0e6a215a6a4c3a11a9158ce4538ded277a4612b18ca192b01431678d8077218958be64287f5190d58b624c83e7209958ae0c684912c5311f42375007892211ba814d02922d538867e690731c42401ab13d1cf116148de5e593f7246d58961f491cea78f1c649e35623a83a3b72a83c8a30232541ab10cb05263153bea778c96aab7228c044955aa10b4214452561fa21e0f7442c546b9c8245c4a35561d914628bc959911aac370f5424c84729c6b2edc84d52cba24a4b2c891888f1da946f64568737237946de35991b6a71f0f9c9c7527395922b2c45392731c6958666c58d7f042d585e0b19046ac2b35e46c090a29fdb13d40478fecac27518418390eca89721f4a255611a5c60da49bc560f9e164de2b06d40928d9582e1b091090e0935ee6bd8d87042d58260f4804b1f4549ae245926aac0f22ac13b924123dd58164518fdd2406011c13981291d3d580e3cd96018daa4e228a9cc8722a622c2affc7352ba95056a0a88aea6e720a49b955fda38a524aafdc8a10f66157c86755f990ce57e2aebc1a32bad3a060b78e80a017510c80555f9a2de215aafbc0dd2bd957d63d08fad21d957ce34d9226abe31104222932aa86750cc86055ef8e5a5662adfce7f2b7d57b605490a4abd71f1445855e99a96078aaf3cf73227d57960b18e44abc70634af0d18503c540662c29018abbf47146fe53bb84fe415a71cc6a710ce4dcc71c855922de4eeaa0ac8732829577645485f720ee388c87555db9052)) (q (ReplayFast.packedGroup 6 0x36ec457903308be114c24c90c1212e0cc41538e4129c65424780937f21ad59be49184b52cc2599445095bd00ee144c45588a92322229478d901b1b764fb4457936909761404285966f1b163a7c49184b52cc2144c4559665114256f44549191114a3c6c80d80771b76362c25d84c32b7e04248ea55bfa82e1b3449184b52cc2599445095bd00ee144c45588a92322229478d901b1b7618f46bc88af2472130428595bf201a4e2413990db1e861accb2150dba1b6377ca068fc5218236cc6e092789d3f570484c909706620a9c23c8f291c824cac0268e9eacdf248c25d84b50982464445294172cca2284ade8513115648e4454863d2cde595cb3080771e36406c6dd807b26d2391402395bf2712393c72095ed21823d9c198937c9d3f09fc74f55bdacca2284a0b84c10976130c28988ab0a22229c9f693f30d9a56f43d095ef2a6a5952adec6cd0a2622ac25a9191114a5984b3288a12b7a563c4578d7d08f2114c22c93f327a2505c9f688a70982140428589231c5e12d42609191114a35f422988a90a2622ac31e96651142595c366929908b217049f993ed098656f4ac788af114e0a9c1fc8d7f1ece144c45585c1282e464445284bb12464f4473f88d320de56fc8e2966928de377a6bfcd7f008e0134b3691c5271241dc72690811c82399c90a964d214535fe229845927e612d445394170982140428593d12b223c1c93191a9217138be84c937921ba37041d392631c5e011c8d48f0b1afe428ab26d64d1c8956fe4558619210256fc7384d7d898212d46be93830f56144c4559191114a5984b3288a12b7a563c457892321820a9c1558f67212e4fcc453941709761404285966b098212d46be93830f021e843d585131156130c8c888a52cc25994ade958f115e248c86082ab212e4fcc454863d114e12ec30c90811ce2399c73f8d89008e533c9ae4d89a5ea36248d68daf1c8959ae9c496691bbe22c47a1966d0d6259ac24c842b086243c40d38d911ce935f628988ab09865994450851127e64f44a0b93ed114e130425d86cd1e9e54d4b2a4d8b9b16361c6be8db7212d36ee45784591b7654ba866cdc3115e046c08f94cf219950367b3869b26f1563eb3288a10a2622acac79647115218f411688692001563e9b4851311564644452958f0c3220a445396651142505c25d84c312464f44454940d1b1e4fb413f935f10d2229c9f993891cd21a749ac811b0fce3d0c3f892c4a7db16ec45552c5a58a3ef26c7c619009a39047279388acdb393c026966aab1f144c455958f0c7a22a2ac7c5131ce2144445593d127de563c8c888a72cca505c26084bb09861404285892326d259b473f88a5105241d42ac88a12092363c45386d126b23d0c9f68d8b236e3ef26c7c5c12436399c82388a6a7db4d647a186d11c9e22849f688b11f7a4ed485690a71b1e1eac1d392631cfa3f1c3dc957ca7db1b448db4f61915e22847208f612bda4fb49ce9096abdb3d84021845908ae57b2b36c08f23a935e678d923920d94d7e31e935eaccb144c2d688aaacc3144c45596610b5a2282b30c513115616b42899191114a130c25a84c12cc259946bc966d269222a4b2c96571c8a3bac9b4939b1d52407c13485011eda229c720952f009a3d848568d911ae1595eb2b836926f159b628984b50982505cb328d792cda59746b48d5d1aca358c85c8da7114222ac45393f31f3a442498f565d8a26597403d9646acbb22842d688aa9b4f16b445556598a26599445585ad2cb236bc28988ab0b5a22849f9845308be11846bc934927a222a48c888a52cca598426084b50976130c491936926aa369c72294e31eda39026d7c8a100f6144c4559417098212d498f836d2171369e31e965726f2369c6d7909f269a5972b2bcf670556595c76553559eda4d52b2cc513115616b445093f308be118426184bb096a1304b3096651af24d2488487b92c9e3db49b493559c82538c7858e4526aa4de2b36c5bb115535e628988ab0b76228a9a4c51311564d2425d8d790986360c9ae53498b76228ab32c5131156599431e88a8accb5984289966511424d24b3693670a2622aca0b851127a216ec45186d51bc2464445287530eaa580c86d87012cb2489c8ba88a6acdf3c6c9b3d367115159b628988ab232248e4452566b8a2622ac2dd9659114559962d688aaa693464445284bb0986144c45585bb0b824e2445191c52102399c45486751ce239fc0478214acbf406c4545661914e46444528e4f0976130c28988ab2cc216ec2e09389114647148408e67208d50c61a48f9cacc318f44545657905222ba6ddc2a72181505e45385131156464445287490e96471442884bb09864f44454938129263cac45193e51cce411ab08c735115a0aacb08561591464e6c720804d1cd146468c888a89b6f114c8515599914e063424c92b5202659128c8d1910986144c45585bb114647944535645914e461472281652145464628891911ece591495188a1115a1cd4acc85131156130425d84c327e616ec45396552212457a9efc3b71175591628988ab2c8a16ec45155699fc21c12b34c5c30b823f029a2c5fd1d95591628988ab0b86130cacc964511424d1445391910a2659a426084bb0a02142cab48331065e59649b4803327da585c78555699ece22ac8778da30b8222c47e088a1114e39349cd956908be) (ReplayFast.packedGroup 6 0xb94920888b11524e047268f2b1ada35dc6ba88a71146474c1c3838f115a35f46988d351f8a46bc8cd84f52b5d3f166a1959b10d259a47b38fc51d2643028b2c8af22ca21a480d8e4310b6566c800858309ea22c4a6d88a11f763f4a81fceeb218a5754acd8fe5256d431645884f11f7d3f4e15a8eea9d271154ae04d798f06489a6a1cd351a6222c427895aeaab7229c1c3838f072a556c6a18d79114e556c7269165271135e645783e1220e532c454911102aa229431e934f1af21694a018d7c9af3229c454863d269e22846bc85bb280535f66bc8f20a69f09fc9a74d79a5e64adc7f28d789a8716ec451808f04fe22a40b4888b0c7a370410a5165a2ca4d62aadc88b05ce0b9416f88a707160e3c1ca86d922e2392c04690b11e3616ec4518f9d2ab609fc6b08fe11a8635f49928e93115a3f4c45488af0c7a21ac8628dc10b861e4481f934b0ece1da445891d927b6587cac7503fa94640fc1b08f431caa1dfcb2b4d7d8b5a2282ac7cfdd2061595e77c870c9b8313d427593da9b6713bc2729404a52b22c47ee92951e5e0ad40b38eeaa807228c0479402ac8711ac47f8474a1b7127473155bf915e1f1443491de9d3f120498254c5a98a39d26c5c3df23653e5eacd88571162443c7cb55098f8a4f72a45cd772915425e72a8fa6a91b37b4a18948ca4cb09d4932537d87be3dbaaf6c29f28ed578e02395e2a7fb22ac28c93fc9ab3358c6ac82169abf35a46af8216aae30aacab84eb99846495475c52e98bf24ba2b30c18d11494c9e31e886910b959be4578f1b00f63f7488f554d914e09ec8094e179c2e55340998fdca1a3412483a50ab837206dc8554e7f8cea2292879c11901fe040c08080fd21e53ef608c9162a81b22b41d0807721b93d8613b92411e6142661539098abcb3e8c6f6804b2bc9384e7b390b2a86337b46a28e96a12723ec8464d85905222948e495bca177399c74b53a380ee4e8aa9ec8a5091254f29c1c8af0bfa21a471b50b5a1663c6c85a88a89b5718f4ac8c86910b158d64339634ac0b39dc90751d1915218f445485fd0cea4c529aac07722014d0678d93409b7722b41d5803b28f9480e2fe886920f94fb644788aaa28b306c8a29147229a44847aa91232042327c6479397278a56ae7c08c2aa033406445451919a52348c77384eb06b556f694c846ca61322a4456886b11421624a0085ab0b524c22a1ad4351c8943ce8068f0721e63912953d40904063bf2b32cf430d720d7a71cc8a3023e0edc827524d9e3237b46a29282a82f505c45185130b7622aaa6ad0411801505ea0b88a6a6d35904a8e5417a82e130425d84c30a2622ac2889369115a16b4450915f29aa57bc9f991092ca9486645687a1115e219c4149219249a38e27b6d1090f720d82825d147229a412a9b4d3690986144c45585ad1eda22829b4d369282e130425d84c30a2622ac288966522be16b49f985bb0f1a4a9c45056658a2622ac79085132cca56f44559191093222c43e987d52711464628988ab1246142c28084bb096a13048c888a52b565994ade885327da210c6bc92031b7622bc9aa91d1074e4fcc2e185c11df622c4b029030a3a343748e88d9704fe56429aac51127a2248c28585010a2622ac25d84b50982464445294172b565994ade885327da210c6bc92031b7622bc9aa85ad115e1ee47a785c3263e17046d593f321ba3bec15384712b22100c1399382a6ab130425a84bb0986144c45589232c9e4fcc2e185c11df622c493893e726a936ee457845908d254bc4808dbb23160a9c85d909f1b0a443c8494d859b0a3bac9f99430a40722ac3e787cd2711599688884b50a2622ac49185c30b8259949018dbb1c263bec9c488b11c9e390402695c4a70722c445793831b563d84ad78d671abe3e72ad7c8b11c8a3f74ad75665a32222942fe88a8ab57505c8c888a50a2622ac28891092b56457c45696650a22144c4559191114a505c884915f2b5619142d688a1098212d442187cf1c2622bc6bc940d1c82013428885131156505c88485c10b863bec45881a723222294ad58e130b5a2284421864522be22b46bc84990c324fcc26084b50a02142c98f90b91f7a39fc08090d11ce13ef68d48f06accb59942f99202a81b22b4153931f21b943469f890d0ab57144c45593891c9e3904a97804d2b561f4cae288b0ab57144c45594170b8256ac45696652322229490185fd1151480eb329191114a480c2f888a8a407505c28988ab0b5a228425a84c10976480ca06836d0a22144c45584b50982505c7de8e41124659948888dbb2cde16b44509327271159be28988ab0b5a228405494170a2622ac2d688a12cca444426084b50976248c691966f21824264b3084532bda57049c4869b1e164df2a06d40d26f9480e289938911553ef67279388acdf505c26084bb0a2622ac7b3966f115e0134a0b8513115612ec280850b12460d9c8d493891ece377c8828f4311623ef49018f8eacdf4df49c4520384e6480ab30d369098212d425d84c31246430484c845708a657049aa5327914e4c9c35884571bbe4302ac8d39b1c820134ac85327abde4fcc9c48e4f0d6239046ef92a1218242649bc84532b824c9ab32c513115656f42dd88a2ab7b229c289919111562294ade9665114222a431e8d79107e3c6c80d807b26d201dcb3084c1096a12ec49193f32cde))) (q (q (ReplayFast.packedGroup 6 0x3d269f888a50bee487c83c862b1d093e4e2dc88a29bff4a947c08c26ac8359044544e8b915649049734dd98f3237628f4c6b90e0a127c4534fb99156229c0d1946d115240cc97f8f871f72131cac8d591115d37662e188ab0a321b5c7248ddb1bb24fcc9558df1114647a481988a703465834454934d115e3e1c1728d76a3d31ee49f988ab0d721c148f4910f2422229a8f4c2df1156146443e8741114e068c90791e92c1a4bc62638854a2e74fcc3348f24a00b4f2c3cd93f30f565732ab8c8af1c8a3f74ab84f69819e034c86e54f5a83e53ba771c8a5238a41d2744c49907ce11ca983ce67294d4ac627894a2a3bb0fac2354f05915e120c7e155cd91423bacae68e44a87b1434a1e52d5914e126496a543d8776398a865c0511c754f26452815903ca421297dd2fb2791378e4568de31bce3bc439890caa93f37a46f392b31c2a228a9a0c3dd07ce22c49a083f1098e0fbca0b949f27e60f7445788670e6a131c262943d264a3c1487f543da87a477439a87a107e20fbc72091c90d9a38ec7e392b1114d527ea4f88aaa6832294a0a88a89e0b3c6c782543da3ba1e841ee88af07ce22c439a888b287a131c25f84c50db243b47e393f32212595445351dd87ba22bc353910f10ce0f9c458959f07e2131c1f784c5282e477439a9341260e1b648b88e4b236e390cae788a51d123d4c7718889110643fc45786a710ce567c78d807729ea22a473587ad0bea3da2983c7350d9a4c1a7b4c6731ed13b8e433808d10c23b8c858887b10f23c6c4548e6b29ea19cc8025341a68239247ec83f107de477426384c521fd4d067248fd90e6a0f7445788671e3601dc78252499df23bfa983d30707e20fbc8ee83dd115e0f9c45884c7098a505c92488a51d124d048b983a129ea3c6c04690b0a4935054454530787e20fbc8ee83dd115e1a9c43384c7098a443ca0b8735260e0e8c1d0917307ba22bc353886707ce22c4887924925e20e848b983dd115e1a9c433924907ce22c474583dd115e45cc1d086a710ce49241f883ef07ce22c488788a51bfe229a978c6fd25e222a2983d34111563a2498388a51f263d249118fcca6830e642dd83bd11453a2e45788290aba3a2a6ffd1c91c82477471d8fe120920e8c8b988af0d4e51ac8c988a30f7a37fc3748efeac8321a43e292a69c43505c7e74e7b9cf62b248948ed115462a844828acaa52b046494a4dff9bfe388295dd2bb115d5796af288a6ab97572c453543d8e6a50f275acebf1d6943ce07c90f29ec33d844554ebf9d7e5902986cd23261951aea97946aa6d33afc9b455ddabba2292835d06b114948e691c9340a407480c457563b890658ea7f6c87d1fd95716ae288a6a71f4e3c458544da89a229a8dbc7c7236d574625195d0a8bb1264a2e5493a92622aaa33c3ad28cd567eacf88aea44b48944575505aa0a22b2affd033106d354e42e895110ad4d5618c9354ac8f01ecb23526b84c649aa815d02b1145464e1709192a08b1cec82253fb9bb64fea75cceb9184135d66978d2b24e5439e69a8d3124e5367e6cc8d9f21cd5436a8688a2a27b44f4451555b914e0e4c1ca82e505ce35dc453838b070e0e3c445955b2812474c4548d750422083c0b7816902c622c48b88d532bfe229c1ca85bb280557feaff88ad25e63c2c457934d06c135de4559241241935d645383951aea16eca01c8a304fe500a6bac2e705ca556c578912f24822cac45491d328120b5c16f9037176e2f2c55b88a707160e1c1c9838f072a1b646ba88a51546495c7688e7b157e2bf4aa2913126063b34aa4913b262e2f5c5f594e51aee3f242dd88a3145e023c13f8ec51f3a54dca0e951d177e2f4caa0910d2282350c453818d11161cd46e093c92baa443c45884992c66359410b4d43915a350c7858fe510d242e485b88af1ac24dda6a1c8a71146023c7ce827f1f92063444588ad18023c2c6028c1b1856350c45688a304fe023c8338fe1031a33443a0878b1822520c1b094b724d213d47a18eb11dfa47647378ca7221e40fc8894d43ab36215c42d88b1221e13d424c96331aca4baa81fc483209935deaad88a71aea22940c688a923a65024445838b071e0e5436c81e51aee229c45281e5031a120c0ac90850b5a22826bbc8af10d216ec45388a3011e09fc851906709323f8445887c52b3621743c584f523c647626bac5bb05ce0b94aad88a92482474ca04888b114e0e2c1c3838f072a228c0478f9d1aea45c47258d531aee40fc451838b072a229c0478f9d05ce0b94aad9241115250244458f211a6a34c46ba91711aa6392c9a791d3070e0e4c1c78d43221e119c22e948d042e1e548d54d4391164e046a187951df6534c08e8efb2bb23d7c456808f11164d3c8d5919b042e360c86d90cca07f4bcc39a93c91e42443c81f4d77a70222bc434916f0f2a215a6bac2e705ca556c920838b072a229c451808f1f3a222ca0488a9269e4e048e98387071e39346ba8d771ada3cac8b285fd1e4222bca83903f1a8657544568d7d2812222c9c08f2b23561f4c9c44d7d9a6a085cb0c948d08aa3d028b2d55b28120b9c1729241111622a49c08e4d1e5635dc1c58395114e228c0478f9d0cea4d3c8e991652ab6502417382e52482222c45493811c9a3cac6bb838b072a229c451808f1f3a474c6be8dc12baa3c847df8d431dd535f6aad940905ce) (ReplayFast.packedGroup 6 0x42c2ab8cfc32ae14cd645883d5093249c44518fbf2b5e3bacafcc0471cd1421e1738d56ab930b5cae4534590524d126a3c3c71a8d3ee67dc86690cce19bc0cb8275210e090410181ff040222c42e085c32bf216b445085bb1146170c2e088a911624cd445888a31142354445883d511461264b1e92952c294cd6457916f10d2534c6a99335267a4b8c95a85f5011e58f480090e52c2957e645687352bf222bc786c4832c3543967dd8eeaa10f3ee445885bb23ca228a6a8c1e9008e046c01c8d51210d3ee69f781971f72144c101917b1e9a2282a1ac491093a22eab27c7191dfd3fb627a8fed2c9e50d2a70ce411e7a53827dcc8a91f7217042e18efb0cd219b43378483115e22a443494d31dfa3cac69f85f50fe6502a7dcc6690b82170c77d944b0b76228c7dc85ad1142439412b827b0cce4fbc336866f032e576445694971e1a17042e18efb0cd216b445085bb0cce19b4337886929a63bf43c48f2b0f2634fc2fa95b30c0620043fe91e12b513c36457926b1e1a22bc4508257114622b4a4b827b28c21e2479587931c9a509472688af115a228412b88a304f6065c27a883d011e56cc8ac8e391e2a180c70888010ffa4784ad44f15a1023c54a769111231e4c848c4933b1e7a39041e38f41054e36f4a025425a84a58448ac90bf054e0f7cb314f0d90aa466c047915903fe38e478696151c82046408e804d2a1a00cc88483c7263e40d478d93af2af64adc72290e1065a444445781cb213a1114a0250e189ea43846d29405117612447834da5888a08bc79453af83ca05640e54f0d915e22b418482a71fbe3c349bc5663acc64de285fc8a32c2a39046ec8eea9fbf22bc1538fde9b7b36f49bc55a99df21c3a7dcc669048216ec2e085c311463bec7dc8483115e56a433485c10b863bec336866f1cce22a469f90beab5356a44544fb98a3219a42e085c30b5a16ec120823b0a1e142411b93ef0cda19bc0cb8fb9115217042e18efb2bb222b42d688a10b76228c9f78e67275e39a408c811f1b4a4614a0291891ae60c3c795910b115e135c9c34d73915a3becacd94d31fca22bc6b9932505564e1c2228309213e39042318d569b4b17042e18efb2bb222b49d78e670b5a22842dd94ed267a4e24ad98da522123c24b3494c10d663d24b014fb991423bec451850f0a123ee439a88ad292e22a445681972142228c0f2919d2146023c1108227092256ea850cf0b11463cac72690a1114622b418793a31bea58449bc8eeb267d4286ad488aea17f4cf4a6955bb9c7222ea7dccefb1f722152ad4c869285a13d477e533f854e58526fad4251f7313d4a164f498dba1c3a9d7ce670b82170c77d85ad114216ec45193ef009a0734a7693891c9e35cc9928e40a9db420478a94ecac8332143f78c869bb3229c0c5827f009a4152947c8b107aa4a3a974d2e91c8d4bc6a0492f0a68b4d1445753dd90fa4f744a28854a8835504a20872117bd3e4e2e18f930e8237642d588a12c824ebc7a488af115609dc04780ab0dae1ae43dc8e4925b622942ac8fb9120614742878f250b721e6c9f882551be237d43d087110e0a22b438d86e3267e41d408f811b222256a4add82fb05ea0bcc1f090bf08e2058493c8f0b1dd611148504fb98b5622842e18f93115602acb20920d114d428615590a0ab774c949d64f49915609dc05587410f8a4b6c45488a510d215644148f492762418c73693ea9e93144c28e93dca75f59047c985c3115609dc3a08dd90b5628647679127225244ac45080ab256630cc59690370dae1ee472488a7156e56dc0d192d128da519457f92db0a3a143c6689131114a16e43cd93030ab228bc6f88df50f425524a6b8c0122665074a8e93f722723dcc9d787a1180222b412e825527e2229c653903304ee023c05586b90f723d24ad988a69e931c34371907527d6444463a93251c723cf47c891071e923904642816f09e20ae4add53af915e382e41493eaac833e4c2e188ab0e8237642d58a191d9e449c89488a1256630cc59690370dae1ee443e8e49281208040ff9241040659044548af119a222bc63a912f194e3cf470589030a3a4f8c2dc879b275e4f6c5178df11bea37bc3cf88ad18022bf489895b7260655248998fb9206620c441987f90fd2229c55b8e85190a3264a6b941d2a3a4fdc89c8f731e923bfc82e80531b2a11c47d288a5253218c47f34fb98d721ee480487049c17170c4558f930156382c7dc85c31f2622ac13b8f8301563924100887d2c8222bc79e88a9248207fc3a0808f0dae1ae43dc93f104623dbcade85c31156392492086d70d721ee416e8df10e0956f67c395bd20ce22942ac8e1f1be647a2833d0671df2559c18491fcaacf392479e86d70f7237c438293ad2ace3d9c456872d0f42490a833c7110e1e3f842b390669c1734e40d188a69fcf19f47f34f49a06e1c0c3738bcb176e2f5c5df8beb17a653a4aa08c05228947f6456886b2a09419e17b90669f73170c4558f9304ee50247c188a50ab202ac724820110fa59044578f3d248207fc3a0808f0dae1ee4819883110663ee445382dd1dde36746cb81a31e6a11cc94c847923fa097412a88a9114a3984a0486b90f7221f43a087151fe63d2477c8e0b1fca21ac9bc88ad068e5312705ce0b21c547f677f91fd0df23f842b387ab20ce3e3406c83471ebd382e7058e050ed5)) (q (ReplayFast.packedGroup 6 0xf74a0b8e4d10fa16ec451808f1096211c41f84f527de09fc0c691971dbe11cc36c85ad20b23ad425c84c9041222a433a93c129f2228c13f808f1a6a58640ac90bf1b2e1042a7cd33b1e3653e493190aaa9f321f4451808f12ae13d426488a926764f948848e67100248ea75aceb529f14166726884b108e21f427a93c920b136767268619114a229c0c78483282e0f749e4847323963b7c82cc6d9114e124424e9417114a120c45185ad20b222946cb8d9d1b32371487788ad28ce518a82cd05906161324a7c5059914e228c13f808f26764424931915f1f0622b46979355217d53e645694f92212457a76fc3dd08e63b7c82c4e2d915e34fc2fa87f320f9545e45183bd2ca935f645382750406068c6be560f915a0c2cb075243982249a2918c483031a413298cd119263248c49215237a06e2f2c5db931717ae2faca728c11246e2efc5e995412a2e223c28e88aaab7f22bc43487c52b7e391c4a591c0a2d71f1c8b58e2d248934a60ab8d29032657bc8888d250db20b7c39688a90a221ee494c91e90d721a9c439870f1bf61c4c37191f71c8e1f148e04d25915221cc35394129a5344440ab88a910e634a469286a72bde504c2888d849bf737ec382538b992e326440f938b29e622946e1d257114d4646a0b93b2a22f1b343a491b69a6f228c0558eeb1a6d3cc69f985ad1e6153aeaa094eb2296445aa10d34d115d41ee7b382a729b13d267a4907aa94f0634744520598e631e4963888f240948ee4538f4b247637b28d7cf430d66536a6ecc1e5031a3d747e288b11caa41540b1944d1bb23f84819849d235646bc7a186b91a523b9c27594a7011e50849bf82032322085c45488ab076e370c11086cd286a3f5c77f85011df2170c6c382630b5a22826c3cd870cea3c84a3388ad0b0e21ac9e08e64a35f058c8c694a69ebb014c7ae4fc5831a34d46988d2d093259129cfd5d912ae4e7a9f3c2e527cd440e92091031c813b8e45593e526794afe45893d9257d4cbe28c932e9baf4d547ec4ddb914a376c6eb88290ab23b8a6bec8a71162126498551659daa14747aa4dc185ae37026b1c8a3077a413aa23cdeb288d3a5e610877918454e4e453805327253ffe45486811ffd5676920959ca127424c74b5639a72e58e2b14c48f2c5135a66b48d6321653f464568fd11b89398e1418e62ac4f046c02481169b2b36544574fd19ece3f42772c18d221e3b9424188af0f8a589a89cc8ab0a324b0aa30d4610e6a44e4a5b4d6da6065522ad6c8a7031256b2866c4f50976215286dd1e1234946ae7f082fb1e75564e451842f08623bac1de8e692666564aa81d1090f7a540a89cc3691159368615b8da1296d3ae685b88a2a85b13d4a1654d9a9b222ba84bd0971d714c2e45388b120623c4c6d4930aa5fb442493193cb25f944de89b913922962f5a889c8ad05423f9a7a0c49f1e8140ee767903aa07f122423854838232021408b5351914e05bc9a84fe79a6a34bcb0788aca78f4f1c38c855b1fcd463e55f95449ccb39948af4da39b46463a83fd07f115d4dde4568e7526f1431e16a90c6a38f556c8e3528390d213c445887c51ab950c6a1892831bd954c669a8d2f2a614b061eb92c0a16f16944505413a82622ba85ccec51d9e58ce51785a51431370628c92dca8c739d478582610272518a6a1c0b927de22aa7cdc8ad0e5a3e6aa01cb11164955465e590372aa1420e1da8367296d53cea2194f29fd322940f4803d1fd153b624f82d12931435e8879033082e435aa98cf0b055254c28cac2b72329357627a84eb10b956b60b181e51ac9461e0b49187036237b2b27c5652c9d4c2e0b79431261656b46ae94ec9b0f360c6c390829f9b3f8478c541da83a22926fdcdfb0e1d3816452855f20f15316454863d2001580e7f090331d2d41fe839894120fd512e887944b11161d04b01519d95e256928efd29923bd504627a9410a91b52348ce5243a96a55928fed4b5207a4e82ab3c8a71e1650c4023849d23524bd28f4d03308e537ce45291c525c320a42fe92e0aa43416c92e952124e557968d495e49d6b135418584eb0995447677d93dca83b157c83a526fa9922bc476c8ecf24de5074454911d1d6a54049d08e5724e54f069e088a8a8ef0a8ca3b5067915219d480c5153a78a4a947379152a76b4ed421b843b265556f60d185ad11553e0e45684d5256d3f9e4a586f89d0b169450c5247a48e22c299fc5fd1dc537d612e8250a747505c74455bb82d2529a996c8ad1fca21a4996931aa123059c84850a1a89622c2b01d1a3116151065e9954128822f82a27c2d1289d598ea809662abfb57f44555639991e453cb1c4f1f89023c7a7a4c94320f159a65169175142d4c9639a93e8a49b229c458816f093258f4043952f249955c645381a7009a57127e1cfc32ae234ccae650c383320b6c8615451834651426b9c08d1d01369611490eaa1c322843408589126657ea9b9c55926e555ee3e294d2acc74e8472894b51c8936f602688a69e834174235530d816a00d49864d65914e37b446b8f4a9ab7356c6b28216a9e74974a799272a6431d049ee50d384ba434a9dcce430d624ee28c7c36906bd53b6a4681651c894bce45683a125e5384694c903308e5447e45782ab085e447a78acfd708e5509601990acab530c2c42b50e5a2de21a46a9529587425732858c07500fe) (ReplayFast.packedGroup 6 0x54a2731c3c71cc5479e2ac933e9d47014c7514f298d4e1e8437f4f07a35237b47838165008e3c2a6eac7b90e861daa6e8c6d905a21ee46fd4dcf8abe1ea437c4dd3915a374c6e78dd11baa0dac9bb82a71c824a8495b8447044e3ca27f5cfeb116136ae27a84e91b5540a68148e42a9af3b14a738ab71b71370e769952b1b862a826b6d12f1ad951a676b919d22624c0ca344fed90fa3fb280ecf53203953a65f694e8a21b2fb488654e597da539289bcbeb22194fde9fb9136ac2f4fdc5ec5317a62e44da848d31717b13b765918edcaa3b2c8ca8e4e7b9cf62bf2881ce7b15fd44ae73d912aa25344a457e519da2522bfa76bd12922555326a648ed69db3532476c4ed3a9922bea767cecf1da5449e76791269d8b3b147695187a30e229aa10c82928413afe75f919ca49b02349264f23a21e3c8a896d12d2205567668f959cac3322c4b0c9090a77353049dc55a59d7e5692997c2df265d3d767ae88a6a8c31d04a3051c7860e471a996c86b26593ef67de88a09a8f09f46a3507190e241c29a2d345115d45cea049172a61b0b4c98650afa15e2282a71c0c105b606b4a7151aba06646aa7e2cfc5114d54c61599530a5e3443c97854479bca511aadbcb2b1d9e449c89495b72c2e3a6caa494d723cd50862fe91a50d4e21cc3f351778346443c8bb91fb116136fe6df8ab71cf6508485c95b72c2e16b450c94d723ce588c8994dbf8b76508299fc8a50cea4cfaa10d421217256daa10cb2d156e39ecb0b8aff1d364c0caa454d7956e229c4518a2f2566535a9a0cabf23fa5512834c3bd20d142f644694ecaa7f54fc78895f49adb44c46b64d679ace42f2a34d5491d353e967a193a50e1d35b66b68e9a9ea73b1489351e795fe2bec81c4feb82de3faa710c11900f603d28fed5011aea510c8fe5617a2562bfc89853af891a4ebaaf5c8a3145e4acc80e5195861246527a4cf49114935766ae84f12bd556ee454858926cd411e5e58bd3266d50e6a1c88a49e470f547918e1d1e0147568588e449bc340cc91888a6a1bf22a445286750bee43ac71190de9dbf3b7c2dd88a2a07b416c7b5903d201d4dbe92192a4a70f4e1c45654e1a7923baa9c3c369270d59066428c872c821fdc3875229a4ba510c91451c9a392538276fcedf114d471e1d091c69dbf3b7c2e085c31df64dbc76f85c30b823bec6f091d509d6411c73395bb011e585c13f93ef0b7616b44508e391116505c18593551c425854720952f115e492c829804d1e160f1cb32935923ce4e247a98fa51f162294a3484cb26825084454536f915a4dbc45451d589d6411c733808f23aa09fc9f785bb0b5a228471c85c31116505c727832307de4e247a984cb1fca36fc43087350e8222b4b2a8e2109a60f1c45788a90bea442c7c4866503522294a628225286a3c526f0c5ad1142170c2e08efb0b7609fca0b808f09d63b7c9f79409098e12e426488a926de22b46f093891bbe444c7be8d971b4641ea7becf7d2c32058c9af82171e861ae41148d8306b6426488488690bea376473f9000a6bf170c2e08efb11524dbc456888b2c3235ec0b182170452360c84c935f10d217d43c98789200248ec33a96609bbf3b7c2e185c11df622a49b788ad0412081c26484b9281209fc04793ef0b7616b4450888b09d64634b0a952f20a6013492591090d9a377c13f808f0d724dfc7858d7b02c64bd26efd4211af6058c91d4f7d811e3bac7be80472c1d368e94c9196a13342644575421915a023c2758f0b2c1e3bac9c394211b4541660238f7c9bc3082410384c90972131c2d688a10b86170477d85bb1bc2393c3a4905923193b7e76f85ad114154ee45180532a753b7e76f93891bbe58044258957236e49126efc209040e132425c84c71dbe16ec42589572712393c8c688a720b34e2472788a3011e4fbc13f96152a1a38e4925811d077a0f1cb0086b320b246dc6ef88ad2c1e4de4457943306d649e2922d245115e46444564edf9dbe22bc6ce85f5115136762dd88a3109a20fc4ab93ef114e09fc6ce8209064a34ec77488a91cce3bb433290809b3b4fbc27a887d109616ec72688a31dbe36744529517114e56cc5e58a2f1d8a449c89493ff15fe4c0ca588b2b2a922c14a9b943f2a3a4fdc5eb912b226244cc89b808f04fe38e457d9417154631cc9598c11109a20fc4ab907d114e495c55b9417115e3f2c6398e4d160a211c43e9299294e321494c8ca7179630448e58eef22e22edc61990370b5a2efc5f58a1917a65394ac094eb21364434825507d9c6e41f4a0987eb0fe61fc43fa8f67210219946e2963b115a0c2c8f08e270d9a42fcab64dc5994e22940c6919708e63bbc8b8849d092237145db8c33115a30047c09467277e2bc4a0d50bfa21237eaa8bc8a3114e09fc04784c707de12dc2628fd92a2e42fc82c8fe71b4622b2825cc192286412a6cec8af109a20fc4ab8f890be61fcca054edfa7de21f42dd88a31dbe229427a8847109636742d68ddd1b4a1324454895727ca4c1c4534da59096213441f88a70d9a21f4ad988a304fe023c4ab887b10f213d445485f127ca19d4a628e670ffa200410b8da50cb2526c99d91091f8e1c3c3d18ef50e3e3fea6eed4171bba211c426883f10f613d4456830b1f9e080c45485f10cea41b48f094c520de467c71485931eb243e282cd50d2212457a76fc8a70906))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f045e993369ed3588471a54479632511c58b531ba6363da4068908aacc338a4b308e469bf322b41d0923925de384ab30c18d2cc2229433a8df90e6a068c3a58ef527023aca723d1f72ac53cde41488b124663cdc21983d52719388e278818d114a17f433a966110d218f4b1e952f1c9645bc75691d1200220a4a1c83d51c464e34723843328cd558e434863d1116215c87b87cf2711490e458885b234613d49de4f7591463dd498993b4acbf22c4b0d83d507f64e32709d2391c264d128cfc74721c9571692c928ea3c340dcacb4e299fc2228471485bb20d138a62dd8e29114a47dc8f0888b0cea5714458957b0e921d2c8e28df923ce3ace755856d1d6647448cf965e9c53228471485bb2b6538a62dd8a19224e3b5c8fb888b1c5222c455b8abf2b6a467489896230c7a4d3460891e1115a3e046008bcb24ae30cc66888a12c3a52c48998ca7248637c445091f723c222b41d5803f1fc218f444592831c5222c4abd88a304fe558c6538a19224e2adc55f95b52c463b5c8ce913124ae5874a589133076e0f1c9598a2f25c64d345e58c331e56393482a908924723e2c97a9034a113124445088ad091200fc600925719a2286455190891d7e4fdc7fc8f73206e565cac1926b055a3d6282ac8a1115a0eac13f90551f46404ca4c918905aa3bbc877939b00ee503cae65243976e40dc98b94a51ee6565c89f8c1918564f147378fab254a490caa08bd3177e42047dc8b2aa5eb06dc97a4f59a86a135c9bb4e298b7657167f095c51145508624c83d524614786445863d0e6a58d487b87cf2711560e6398c111f02560a8fbc5bb23ed419e43986750bfa419c8f09420ab6b56d476751f7a3ee3b7c45851f7914609fc8fb82091fc23c64a978edf2c7941be03d923ca1bb12e491c90dc9f9f38d474853f9a7f24a92a5cc8ad18023e04a5c50718f4e41c293dd27b2309374635c8dd0a5ef439cab25319943240ec45095292631435e86b91969bef4fbc8bd4df99bf237dc97b4ef59116524a7e3cdc516194c1e3f6940aa84346e4a104f9b8f423e6a8fbd1f71dbe22c2756c675105217f46d251f7a3ca16ec4514f79a5323a228f8c8730d4e47c43d0872d1ef247dc7564d4985be35226d2d40b1c6e389a849cfe12066424aaf0d5892bc139fe4528aa124ba39fa6eec87d28a53f9e451827b27de39a2706ce0d0ca541a683488a2a83749040b491c8a8cf1a8c3f34deb9f3e365a8ead00d23a9436e2fa90db281537966f28deaaadb2afc96352879b9645c494352f59fc2399c97a50bfa066127c3875081960a42026e2ced31d3254aa694cd29220d435e86b846ea49f44243de924eacd3535cb348ece9baf45d46eb51dfa3c2477aa09c63d11164d32a58d52b2961412e586943eaa271984a8951cb85be590a8aad5412219432675590c922aa15baa53c6e30f061c3a761c8af0d4e3b0a83ed43f1da62c32a58cb05161a52c476e52cf9ff24b3aa1fd49123fa365a805cd7520154ffe58293fe9a832efc6a05521aa5654847695081aa5642029b7d52b1f3d45166fc8df720f13fae45884f11fd53506b0b8d40a7ff2bc490093feab57334460088ad180a306cad59145278a31d4737951521ca4dbaa9bcb05161a55bc76e91fd29632bc4a9453ff9b2e47f4a48551795e22be29e5d109077a4f2aa0ed41d11494ece16b839d23053a0e1f38e82a83b17f4a0e528787ba4a1a9ccd14d2b2e4e626e7c8291b9d4d8e1ee9363276556fe2fd940aa64f1f1499350e9810e08b46ad90e89bcf37946f38deb9bd656faa74c8a7031246247c755879dbe3342937ca2f29ae2bc457c8b0d1152228c93795871ed655627bdc8a3010604647bd50598f560e843cd4d2f9a5e34b44518eeb015a4162a77c6cb22d948be39a8860a83f507c91785df29dd4b3eacb92cf29d14e6660c9399259542065868d96ac7330648a08c2b228e4f14b1c50a1a21e0f548504eed9dbe566a9e4c8a509064f22774c8b109324a3a69dd05b24e5590e24f9642a1232efc8484f498aba3d226fac5051be9367645183bd2aed4a768b8929ca48b229cab895b8a36f4a64b0d5601a23247f4ac0502597824092996c3ab2659523e186948ea02b443c3e290151ce5382645580ab1c11418e4558f251206418a6a3c4ef1a8d592e450932b0156592aa2cc49928b145b634e916cacc306a445353f998224fe273fcdb92a514236a7995289a83565ca74914ba2962f4a6a5cd4b1a8242326ecd30d1c813a56451808f1d2949b6272926c9d4b228c0278ea4a133571c453526d844e111c936535f9fda51fa83dc8b109e23fac45351918406464274fc3d5092e0b4474f4d45914e068c96b8d4528455076452882928394a268b89288abf3228c08d95f8a9bb1fd4a6e4d95a21e1f146ca54e790ae50248f24f458ac23d12a28c51928a13b3e76794e7156e40ea849d093114d365e5788d969b473e7c6cbd51d160a54a27bed3010cb2198c38e88bca6db22bc351936cabcb57944535113a54a5452806c8a700a609ec80652c7aa8a3a64a6b5515a46a545496355e586da0da4af24ddfaa523a6476c4f15a30a39140f99438a687228c13f93429f1322b418392b69b0354f46c0905ea46720a4919510b95e25882adcd18d2b71595645391a921454e4e453827b2725581e9f99606a3cf229441491e6ac47467498150b9a076) (ReplayFast.packedGroup 6 0x4e7c6009517160a588c57893ff2a6e4fdc8f08f73183244fc61591491a5e30cc9e28ebd25c649649f785ad2bf2286455b952d1db2580482a4ebd9f02222c31e9363154240d47608a2f1ea63acc6e592c7115e3e244588edf2c46228c9cf95172a6e56cc6008b2b27fe34bc6198dbf18ea334413f959b265a01ec75e4ee3915a3b7c9cf5071811e09fc76f90710d9a20a4445863d25061f142fe88690cea55ec9938ee310f61e2473387f310021ff410b87e70e1e40043518ffa9d7b32146088ca72c7254b49f795f89a5f0c1c69753639d663e241d588af055a3e0445191751b7e31d45178dcb258e3b04445863d2b663d4c13f92b3190a22c45958c11031a3b6c9b18cd1273e300492c8b052c4655246978c3327de16b4afc8a19156e54b46e28ca72c7134be45782ad0902228c8ba808f1a5e1e548cd8ebd281a3cf29b1d41726c53e264588f891f02304475995b3206e2f2c5958bb7145e3d4c76b8dcb258e46748988ecd227622c445192cb18023dcc89f8c752a0e30cc8a3963119a23b04653888b256632142d68a19160a588caa494f1183230ac9e29515254a49a4aa88bbf156e37127c4cf891159541e3ca8eb31146023c05688af077a541c697952d060e3e0460895b3206e2f2c5958bb7145e3d4c76b8dcb258e46748988ecd227622c49658c011ee644fcb188cd1194e31d44458c850c7a466c9c3955f160a588c578954915f253c45868c19292230ac5df9149208d372e5178f53156e2afab18cedf11614b2e31e8edf273d3b064588ec1204e3acc31e88b11146229476092cb2c6230046e58c730f8a21a444595a91f0228bc7a98aa329ae467492b90352a5640e476b91311656552489992831f960634ad9827f190a3044366944d114a3acc01f84890f8a0634ad988a3011e505c6eb8e2923d2554cb0586e10dd646249a38ecaa89b3344abd9081194e58e461990692936478c3c5944ca04f222c31e88ad1dbe4c92a26cfe123b25132965cdcb18e63e045178f531546535c8ce88a524ae18f481a952b20723b5c8988b2b2a9244cc4588ec11f963accad98bcb190a30445db9037262e529475b913f2c623004a788c19185645248a692cb190a22c47608fcb1f02304475995b317962cac5178f531546535c8ce88a524ae222c31e90352a5640e4aa48bb7294a3b5c8989133262e40dc75b913f1b9631cc4519631180253c460c8c2b22924534a0b91c718664f149cb8c8f193e42045df955124d24a9463c8c8b1936409c7c28f552a4e329c75752cb99a242045df9551194e4b2ab18c88b1dbe4c926e5cf8118222cac5178f531546535c8ce88a524ae222c31e90352a5640e4aa48eb32b662bc46f588b1031a4f247c48c0123c230646158bcb1ff23b5c898913327ee3b043e288692b5240dc75b913f2506526c61993c51cde372c5828cd111464acc6428ca72a2a4a9493493370b5a2adcb184ec191623b045958a2f1ea62a8ca6b919d115e3accb078af1260655246df88a524ae2be4445863d206a37ac45191750906063463a95b304fe32144588c111f020eac1568f891802372c6688eb1285e228a758cc331db63ac492c88a5192e54b48bc95f903d20ff498d4eb1994e58e2760cf8911593b6e76d88aeac1f22c4b078eb315e23e045958a2f1ea63b5c55194d7233a44c45db8ecd2b662f2c81b913b114a31d492b8c11206a54ac81c9549294a3adc89f8deb177e55448b491491162304476092691d623acc45788b11d82372c66888a31f563acc4588ec11b9633444458c850c7a4bcc6538c3322253eae8e38c33254a329c7d5560f9f1222b2a17d2f3238d3e2631e8edf273d4bce4528483031a4f24451808f04fe0e84183838d072e34bc28392f31f12526c89e8e391e36035c7f28db3285d372e45288a31b964d54b074ec18c7a3b7c9cf54f1976e2f2c81b94f0a08f4534aa892caa2a7454c8239268a0ab41547604fcf9f9e45727d1d39718f2329c9664f5991464acc517961d1bbd49ae7f99226a11b423488c5583977e554281aca2f156e36e297acfe11e31583e451827f2c1d540e19292e32a0541c644290709c5316b47144fcfa2323f3ab07c8ad0616228c452818d09064f2426a938729c25854153960f24a607a4afc80d52635422645788290c32186c956504b956e4da26e2d127157e56d488d8dc5209541565e09047290d519ea7993689d6716b44504e47911e3c3276dd2e3291e466c1f08edaa48f524488d930f9ed64436aaa9558a94753dc97551079c823f640a99106a2d330448b451938772464ca515169a2d244dc60c514b9822450c89f8c191f022ffc6a05137a26e452c88652959a6634c469588a1015a4a52aaaca450bc2290ab1cd3f723c23dccb1c4d9b9b363902a20cb05179630448409529177e51045e9910d183245a2965d2cb24d25552764c8a3011e0ef47644f47962e2c64a2386611e8d540e8af91092a060134987536ba54a325c64c8c27103a11349b54f8f808e3e3a8f0cbcb1ff247829bdc08706da4deab05d6652c15554e77f870b2212554a6cec8a3015a3672988c16f11464c44a4d832129cd499e1fa9266a387470c923533b914609fc45095f9011e391499d8e472c8e088c11583c71b614bf645088a31dd6391c7ce88d925f9391e45088a32bf25732845d24123c956a697195a89b5b011c6d68e68a66f)) (q (ReplayFast.packedGroup 6 0x372492c836d00f6524e1d6923cab27505c7cc93812bb2564c2dd8e470c7a3b040b7886b1a86222ca0b84990e6a490c75991a3115e49c44518eeb2937457c88493ef2279350e7598d43115a526c76094932c7e4abc1ea910f1f320c1c723816f09e2126477a8343212a22bc8e88df89deb22b445783a11c254abe183955b255d524e7598d43115a526c8e388a31f32524c0d48ef4a9273b04a4d84992ab611aa6fcc8af0bfa21a445683071bf2502c1b69370a9373b04447949b0c7a1e548d1549b8a0e223c7598ec1093213c4a1e8f991c8e4e34a4d93b5292622bc2fe88690b6642229dac8a304fe023c05693b4a937391c76084f1271a2454283888f1d66350c45683a1060e1264a1e8f9902de49c48f992592936524c736935728620fe41fb826f26ed350e7cc8e471d8213c44358d43221e0f5445785fd1e6d350e7cc8d430bfa391c76084f1209a21ac33a8ddb2ca63cda9dac3bd276a413aac9c5fd0cea594a6a1ce471d8213c49c68eb3115e350c2dd9592a09b21ac7cc8e471d8213c4826910f07aa22bc2fe8f36a09b06347cc86751c8e3b0424c8eb3209a5084760504d915e17f482693132c7616dcb294f9991163e628e6d21d08764732989c4f1114609fc04780ad2626358aa1ec28128794c4e989818d09324e34826848727693e662dd8f99114a3b04b1a935129c2391c760816f09e24e3c7a1935909320f9c9de938d282e22940c68f791d66228c047827f2c7a1a9c39a938922be4fbc72687cf22125434a81927d29b14d46456830b09e2228c95a827f031a05bc24c93511f8a404c851948503d6041c2d6933aac6b53847cc8eb32b6658d44568f81182240dc5e58b2b15463b4451794d7233a229492b90352a5640e4aa48ed7226244cc89d8c011ee644fc66888a31866391c2d68a19194e22b47c08c0125662adc9b491e115e23064b108c2b1782454ab1ac63d0e6a58d487b87cf27113e662dd955b29c222940c68ec10c7a3acc4518f991d66228c056827f077a4f840478ec120d2011c452818d09e21264a4082b52c893e668e38ee51f3258d4456527d87aa22940c6816f231a49f48e4927b2af1564e451827f2b2553862dd8ec1115e22940c68f0d1c8e22bc3668ec109e20f547df8eb31146023c452818d0906538413f9535282e33445958aa31da228bca6b919d114a495c81a952b2072552476b91312266391c4578feb179640dc89d8ec109e20f547df8eb3093249c4451808f1b3a30cc7ad8c75190e2bc46f58ca728ba48dc17482eb1cb216b49f795ccaa6b22b439a87a12a6a4fbc8274e478b76391c74b8eb3114656cc838502790061ffc3824e978b763accad98ec109323a5c451827f111622940c68e470f8a21a431e90272b52578c366808f09e24d44acc90171fc2394c7b68eff1bca3be2af1c18d1e193a5e2dd8e97111618f47239417264a22b47c08ec12af64b8c6008b0519a230cc5518ed1114a495c0b784f109323acc5958c11114628bcad9903504fe023c95a94d721024bac578919d28d24c0ca94954927ee47847b98c19227e30ac9e28e6f2bc644645e088ad1f023004452818d194e554493492a5246a4584902915d279251747488e3507560ab41748d691cb23912af1c27f2a02578caaf4e978b763a5c4568307114a063476084f11d66228ca4d827f011e4c4c05683bd03ca38e46b190f5023a0dac9758fd71b06421274bc88b114a3acc72386a71d2e06343e288691d8213c424c863d245e1fd440187ff21b241fc88885f5253242140f29311209a58b41f583e908364bec8c98e490ace4ac48848f3a9d2f2294a108ec09c8f222c72386751d8222bca2c83d50c7a3acc74b88ad23c6120476f9381269e4fbc2e08efb0b7622bc15688a3011e4bacafc966f29ee4cb480094e70be23caa8f1c5bb1c8e478c9a78c33176e3a5c4568f8118023b044578c751d662cac60888a3145e56cc6e592b31ea62f2c9638ed7206e1b348ce91311d9a44ec7b9913f228e3b7c66893ef0b5a28647d188a3011e38e4afc88af28b20f540b784f1031a3c147868eeb25fa3c2c72295cd1b924b8c3c496652c8e08ac1d6940524753e8e55090351da640e4aa494f1183230ac9e28fa3254a49a4aa88bbf287e2c1458651e39d2e22b47238ec10c7a3acc2dd8307115e0f542788499114656cc834949b04fe023c98980ad077a478c8e38fe108624be471c90f50f2a1b34283811d06d6466c73a91a924f2427c72e871b1ece35e43864e978c7a3b7c9cf4e47915e3b04452818d1c8e22bc760863d1d663a5c904849902de22bca2c8edb0b76228a904c5bb115e22940c68ec11e1a505c66888af1d2e22b47c08c01176e3acc452818d27922a8c76892571d8231d42788b2b182228bcad994d717962bc48ce90371ada4c0c57c913b2a923dcca78913f183230ac8a4949b186640d49e28deb272e2efcaa89269254a31e465392cc9db722bc45682ad075622940c693c904fe45d476d92592bc63912a2cc3d509e20ad42179458a9370c1ca4d4e97914a06347608f0d0c7a505c9cf55df8b5a5982760c5bb1d81406680c95df20cd3fbe7f78e972412157438c8fb29d833b0475995b3114622c4838863d11623b8c4578f891d6636fc63a8a2f1b964b1c760888b0c7a3d4c451827f256656cc64288b1165630447c083ab26c62a8481a8edf19a2) (ReplayFast.packedGroup 6 0x3acc89e965f0cea17f44348d6b093240bc13a816f09e24ef4a62924d1a8a528a817cd6b0932222c89e965f205e534c75981a30f8a357489e8d6b0f8a3acc762849910d218f4b2f85fd0cea40bca6981a3040637dc74492d72532477c31a8f489abb4c9c3fa9203253211ca6b5c88b227a597ca6988b11ad63b7c4584d6ba64e55ec99ec7490e9647143e288690c7a20a4716933c9d8b16b44504f8b8b5a2282917d29908e5597e7598fb911494226456873523d9430e02690c2a05f3acc120902f116216ec8f288a2a05f3acc89e851310d218f428e94d3264e55ec3e2874b205e17f441490891c5a4cf2817ceb31f722292a69d13d1d66068ca69902f116213c4b2f502f911644f481788ad10e618f43e2922f1f163ee47594f8b914a19d42fe92331bb61fcc7c58ec4a9a740bc4568eb3227a1474289873529a635ac3e79388a05f44f475981a30c7a21a4817888b1aba597c89e8eb3232255ec993874b0e9243348e29099227a17f481786cd0f8a21a431e882923ce3ee475951e7a3ce37cc99f921b2cc21ff440087f30e161b7c3f350cd9d663ee4452502f9d6609d40d18241205e3acc8c8851d227a55ec3a4874b264e18f412090cd0bfa4714abf8fb91d6555fe8f3921b1cce50b42dd88a2a19b3ee4452502fa05e22c282cc479092211ca963c5570df540be24c816f28b240ba9c8cf1b286a135c9c8502fa05e5232762c86b208a50dc721523d83fe532a89ec5bb1d6609d445793ef0b5a2284afc88a31a8e023c89e88af1d661b342d688a11f7222942dd863d1dbe4e7c65388ad2b0e434c91e513d9162536c862849909e205bcad7927123e64f8408c8d9d221244f439a915eab0f16b44508eb30c7a3b7c9cf88ad22b23e0460085c10b863becac385bb145e3d4c76b8fb915423b14963919d2262286445192b31da640e413a88af27de57e4763808f114a222c84c8c75182214641208c3320b209042e085c31df63b7c2dd82750b5a2284afc88a3011e222c88487892a1a2154866957f29f63fb282cd05925c64cf472693e523ca2adc7338c852afe504476096110232427a82cceb30a3230cc12082370c7a4e7c4568f8118023bec04788a1111622bc84c8bcb27de304482c919b219a3ef48f295372afe54646428169226a4adc5db9175291d53ee0b4948ea26b31d489a9317294a3dcca7d93989a8f12746a350d388fe136c1d690d2a47b22bc7599099194e40dc8c8863d273e300445181a315e228bc7a98a192bd656d457c912926063b5c89891c7186633447c08275011e4fbc71c92b311162f2c63a8c11247a321424c816f28b23c34b0d8d471ce62a8423c8bb7241644d4a9b913b29e23dcc60c913f1856451c9e29397259a31e495292692aa22efc55b96552b4a41bc939523d915e3acc84c8ca7206e464431e939f1802228c0d18af1145e3d4c50c95eb2b6a2be4894930319a209d404793ef1c7257e463a8c11247a11cc248849d27be22bc75990990346304463a93ef04ea57e48c88cd111462bc45178f5322522864af595b526062be431e939f180240dc653923d08e612440478e39093a4efc76b9131238e30cc8ac8f81256654b4b1c88af1d664264653903703462bc45178f532bd656d457c912926063b5c8988bcb27de31d4608925722f607fc7b78bb7226a44ec7b9913f228e481c9cb93c518563064a78956f1f3e2adcb0e56399542482ca9b91332c722adcad28ac924e6074c7f38dcd09ae57c291eca2f1ea63b5c89491311146471c6198f81011e38e45e58481090611e45db8aa1226a482c89d95371ee653c489f8c19228e30ac9e29397240e54b49f0807b06da0f1c91e509f945e3d4c8ce90392c3a54b476b913111464acc9398af1296256948999638abe322bc15595f1213d4f7e03d836d247936a62228da908824f7ca30539998ea22bc81b952d2731520e1e2805329053a8e0458ea2ab931204ae44ec1915a58541539379068a0d347ce504f91460214093904e9d673acc31e8ec109e23e6433a888b269e391c88783d507ce468c45795d925c61d2c3a488690bfa22b4afe93ef2472228cafc808f256a59447dd94c49c8f3e6433a934f1c8e58f4760816f09e21264759938d277a16ec451808f2b2621a42fe963f0e6a350c7cc95930bfa16ec45186751c8e58f431e8eb3033e069ca9795631dce3c5c8804d439a861cd42dd88a31c8e3b040b7849909e24ef49c68eb32b823baca4d563f915a48e4b1f819f273657e4a628fbb2ca1564e76084992b2613c42dd88a31cc6391c0b793bd28564d3c75988af24e247cc77594931d6616ec4518e471d8205bc24c84f1277a22bc9388eeb1a861cd4a4d5493a7de44f645688a3011e4cd471c913d06da01ec1a894931ebd564e31e8f990cea222c9a78ec102de13c424c8eb32b2622b46e483d508ca468c45792e30e961d2443485fd247257f49f788a32bf2023c95a96511af6428a6e4d593115a3e6433a934f1c8e58f4760816f09e21264759938d277a16ec4518dc9011e21a42fe92392c7e067c9cd95f92c3259426e4cec109e205bc72388af23e6126493893bd1d66228c7758dc91d663b0424c8e47115e49c40b784f1277a228c775942b06a24fbc89e4dc9ab264d3c7238ec109e23acc9f78dc8ac7f228c9de86752b824d4cb28cf0b1c8a5944a624dc99146023c45693351c72))) (q (q (ReplayFast.packedGroup 6 0x2edcac155c1ab82504c89e85110c7a146c4348d530f9e1f34a0395c1282644f4288863d0a3621a46a987c51162443c98995c1282644f4288863d0a3621a46a987c51162443c283850d114a19d42fe8ddb233e216c27a93b52719469638c91a4a82744f4a0995a7227a22c41f3863d2895569ead395c12396473cad3818d23a6228c89e86b925fe44f48e786b90f8a21f4434863d2b4e474c45195c10db245b49938edf239d4c9e9938de10b46501c33596610bea34fc9838f3aa5ff4bfcaef8f3a9bc344f435c8de12bbe3cea8e7d5a72b8222c4aad91ce9e771efc79d55a7a3a6228c89e88a50cea17f46ed95a710e616ccae387bf1b5646e48b586b9246640a46f993e52cc21fb479d4dab8b66229433a85fd1bb645bc6d555a7ab4e504c89e55a7ab82229445884992b4e461c45688b107420c4c274903122fe0ffc86e55a7ab8222c424c88a50cea17f46ed91d31052569c31e86d905be44f48b688a3114a50742d991c4a83b44f445187bf10d222942fe8675283a59846fe85952056381c7064dfd914a19d441485fd20ea37f489e87bf10d23c7483586df237d569ead3846b1bfa388aab1c7bf0e19474e8e99563227a57048e9887326161a9cadc908707ce577c7ec935511620f7488791c11de2392c0c687b92b8e1ae44398f3b206652a4a4c92bb23e13bc61f388b10db20b7c3dc8eff0e323bc47cd55b9a27a56e498591f724ee063435c92ff0d9a1ee4b218704ab7349dc98591cf116149de93b930b2b82474c3539087031a21cc89e86d905be56e48fb916b0d7234a46a491711de6392c8808f1b244a5704985913d05be474cadc86b923ee1b6493b94151dee37849b987831e754896912922f1c22529c8ec8fd10eca3fd2912c7b91e7637849128ec31bc64b1aadcd5c105ca4c2c84388b1093205bc27493bd2b7149de98592772b814c2e8e9930b114a17f433a8ddb227a18f494d96531b5722c489e87310bfa21cc6d58f36a617474c89e930b22d65282985c8a50bfa19d46ed930b23a5528645285fd0cea376ca50882920313bde89e916b294220a435386d91dee419a985c5fd10e622c427496531e6d558e89e87312ac5474eae091c711593526843818d04fe4d541898fd91a921b343dc86b90e0a47648e94e4f9dfe580c387545f8aba517a8c3d13d0e82558a6a8c18d04fe35428e9d2ff23d2474c8c39170a58f1b3c78e8ef9258d5706ae085bb114547368e684372439570689e94132b8244f444588b10b8212640c6957104fe170c72783e7261658f48c652498f721b3492455c1ab8e222c45286750bfa376c89e85c11c9e57047894e4f8c7a4392ae0d41322793c4e2dd88a511620f9c24c816f09d24ef481885c111463c4c0d491c52b82393c04192449e2722c4451913d2bde22b49aa827f114a19d42fe88290f721b341f384991e263d0c8a2888b1bb650e483a8d7d1d561b947a74eab8e1a1c3c7558fcd1c7e54bc7388e4f29413aae386870f1d56455c71e51458e3245143864e3d9c7a57fa7d8cfb11ac947fe452855d23fd37a692e94f31bd23c72851d0a31e9640ccab455b984fe13a40b7818d093256e48c68083011257848839364ab834d4cae08e449a53081c6945573956e55ccac08b171632511c88a86611fa953d6a7a85d9283d44f62dd913d24de0f9c31e888b23461d24776874b238a443c78788ad11460f54457886928aa4b8c95a83eb1d660fa473b827b273e57e42fe86750932068c9a2882928161a8c7128fb91d6538966ed8e252436394c7338f1521454e7e2d688a09ddb3acc7dc88a4a4df22c431e926f115a21ac39a888b1dd949be937939f115e21a431e88b1227a443c445933d281e3bf4716957aa81f3acc0d1940f1f1649bc9cf88af11624cf413a93ef247218f489e910f10d2222cad483f107de131ca5e8df522f609447568eb322b209d4457913d221e068c24f94cd20ba4f5caf280e71c253ab63de88af0d9a593c756533da73e22bc9378f8b247218f489e910f10d2222cad4940f11623acc941933d114609ec047948b0156068c1f784c7297a34dc128533d9dfa4cf4abd539f8b7622c431e913d07ba4e7c600910f1e06222c6ab8eb327de0f7c8ac8af1225e42645e58f3d04ea33441f0926f1f02321460888a3145e57e476496152a1a45d47a98c33023244245db91291cc21b342d69131194e2864af595b5260642ec97194272af61e6c43d8fb90f3e4f34550920b296244d285dd13d1aae3acc8ac8f3d114601349f7950d07c20f7c13a9615116218f41ee939f1c92503c869926f034642ec22e95f71e7a228c02683e1092211746e684d71ba542ee445863d221e42ec79591a1270e43ca85dd0bb27c9374e2728dd29aaf16b4450540fa4de18f4458913d221e3acc28e851304760904121940f1aae22bc43485fd24724c9cabd95a921fe1d2c3a491c51c5a13d445195f9011e50b4a8c948b1cce3c2c90d90ef1c92366a716c74b0e92471445788690c7a16dc4148e2d1e55355e2dd8eb324de503c89e84631162456436681a31e7a329c4518d57009a4eac2e090492b0e20a488b933ea81f16b4450526f9d663ee44525555aaaa49ba8bdceb3227a0fbc1f88fdb0406248c8bd88a507ba505269bd1591fb609d445195f92c2a023ca8c804d1e16036406f8d3706be5054a0751a5915e4694adf8ef8a27b) (ReplayFast.packedGroup 6 0x4e52970d2e111493f0e9e98c729bff456c6ff55959f025652782cf81228150f624e943c9d2b2a8450b88a11cfe3a52ae1c3b32b854c7eac19486a8cf112cac6881b28ce560a6a8d05b29914fb628e93ecabbb127c0d195dc9d47228c13d80bd1d454e8e2d8920e9d4b03047524edfa2523b5a7d0ca451486403c2f18fa09cd304b473455dda0ba3e1a924c5ab2491570e1cd8398a49316a477d5505a23240929b5d337180947760d591dca6a731d44578c1122d2450c60a93c5228e4d4c9b58f84a5cb31e4852928722423b549729122a0d33dacb104f578d4e20a47ab53b3860e14649d955c798f642926a9d2351aa54a1e9cb91511f96321a74ad00f1db14f4e7ad93d29f0b31d44578c79214a49d481091231f0a45929eac08f1f220edc9ea8e95024a54b27d0c5e51f413e9e7c08fa6a1bf4f1473792352aae448464f90df22c9457e60088ad2626457aa4ad4951c8943de3a490f6a9a33904a4794d0a38722c48e18e40a2bf47847b994069f1f07a47c75633a9ae58cc7674f8f84f63e3aaf7d03b2c6636e2a03cc111f02501aae0d1272c663d4aaeac5a5145d43a6456807b06da42ca9a0cbcb176e5294ac19340a20b1d448824d5fa24645926accd591abe43a2a4ac2b529294236b31908c9cf3095473c546d915607fca365341977e452c8b49352a80f44fca03500788f6401a6d8c8ad1cea36c48595465a70251926f6c16503e637b274cce991d9d588e58296232682500a69dd5291a76377aa32c8ab04065192862cc2118460dfc1c1922ca70316ec9c04f7d9efa1c7c9805381a27a4e0439690c52baa44f49c095c1115e57bc89e87b927025704457872d22be144486292872b8e19d435c88a320d2556c31e91c710d63f848d595052492570caee55ef914a4a1caf755d591165752862d13d27024314af75407a28e501a862d5c1115e22c424c83d521894e069c0913d1f263b7a9c0c5bb1162570445783d52702228c45888a527463544451888b227a1d043dc9381114a57049f988ad263e18f42d68f05115e120c24c8fc32b9a3f940b792429a6734c4699929520094e8e4589381114a5704457818d09064e8a9c0c5bb27013b7e3a0888b0b823b7a9c0d5b3227a1d0444593811f263dd29c0d381034618f433a934f227a1ee445187410d9a4fbc2d688ad263e570445790a11162352c6958d311a66394c03d811922c63decae690af046e3f8482491b70cda41d470f85f11df24e248d7870c9a9722c40b784992b8222b49c081a3269e44f43dc88a30e824fbc2d6931f1a9608dcaf488b102de126494788ae9a9728bc7a988a3256644f42d68a19203a46749c087410f725704457863d21424fbc45690d31a9657147dc8aa11da640e4a55866d186622c424c8e9d2a6e22c4456941709aa3e0c96055379eb6321c0d18ed7263e300463a91b72a6e44cc9898f732152492c728913f194e39cc8a750a9916205bc24c95c1251e22ba7bac5c11dbf3b7c88e55c59162228c1c495c51eea3f72ae2c8b102de12647974d4ba70244f43a087b92b8222bc456931f0b5a228c9f7934f116205bc24c8d4b116205bc24c95c4abd3492c02395e921514e0689e874111164e048188edf0b824472818d03118022f2c81b913d0b5a286444595b722763dcc595863d269e28bc7a988a3256640748ce87b90e821b349f788ad263e570445790a118ea22c46438f5b09323a747c1952f1866329c6ce8d2b1a6234cc92a8f7b2b9a44fc7f08aa1228e3b4c8a69039224255247aa91232042327ca6193c5242e4784a21904a9b3b22c4ae088af093205bc6ce928ea887510c6f4552f91621264ae088af06220e3c1c883152a5e3e1a7c1c30b115940c64459381227a1d048188f830b824472a7ec7f929fa3c627c1d13d1162570445788ad02de12643dc8741263e57146ced34f27de36727bac0471ee940c689e863d269e1ee43a093ef115a4c7cae088af21423b7c4588499206210c46ce8f829d3b228c74e92c906aa3efc93895769aa744846a94fa7a28256549a9504b9656412a74cce99231d3946728867518423e9c19585f726b64344853501da9ae3a6480e5379854e4de2851d1512145453e8a394f1229a485c89093c52986453a943c51107ba228c056818d250e4a5c918905901120ca41049545093a4a349955407a42e501a8cfd1231da93e167c28ddba2a24e5c7ad8c849a3f31e468f5313979640dc89d50c5a4e24312a03d14d278a4484a618d539eaa327c86f5353a28e4f148a694c3214744848a7cc9f1daa437e8109122a4d71d4c3aa926aabbb2294aee892d21bd3dc66138f70a46b48d48a750a5a46a32429cbd397229d347e9cb8c90a28730648a15131983230b276bced7226144ae8959130a2433344890512599a24492891ccd12245348e6918d1f2a5e476ca3990a4a3ab02f48ea5243ab36490a6b2cd652145537627a94dca49b238c926543d89de50f2764cd231d913c360c68f0caa43535ca9053ffa7fe22a2850c3dd2141567605e959ca1a7142486954c99da653228cac2cf23294c3668f930ca59f4b3c8f04ed39d9e3b4a83eca2f1542535c4528a19241641f26a5cd4b02364d4c11a90acab930f5424c95c89b3b228c08d80471cd14316451808f218a3672aa2c8a3077a3e7280ed01d2a89504e7b99140aa272c5c58c95012a253a1e1be8e86ab07)) (q (ReplayFast.packedGroup 6 0x32147868c72a2c75234a0488a922c654ec36688a10f5248fc2d4930f10fa3e4c8b78c751df63c0c6538f4f1102221c2d28a2f186630044568b2d115640dc5e58a17224e229c55b8e9915e246749818d6d2a9244eca788f731e0a451c7a88c012a7640dc5e58a17224e229c55b8e99233a22848b1923f0b4a228c5788b2d1ada44ec7b988ad26065524a788f0515f222ac3a081a30f721ea4366827b1d764c3c43e948d281216a47c98efb1dfa3f94454916f18ea22bc7818ca71e9e22044438a2f1866495c7868c851f4e229c0d1827b0d721ee436681b7037635947ef8e6724823a9c6de8f089f4f2a8c81d8deb2b063014aca8fa71a96562c6ff8fb51ed13d464528aa10abe3d4481d8fb5299250fcac18c052b2a4f147c28dff1c6a58848fe9119160a377a91fc8ad1f023044600953b206e2f2c5968bb7142e449c455948d15e23b7c766913b1ee644fc89488a122c6169451788a3186622a4a0488a7156e3a649818af92a9253c4ad293c51cde329c91f8ca7115a54ec6008b2d142e449c455948d15e244a44538ab71d324c0caa494f12b4a2be40d18f81182240dc5e58bb71dbe3b3489d8f73227e08040ff8907261e22848b185a5145e228c61988a924ae3cb46428d4b290e560c9238b05161948fe4528aa120763ffc976cf85290e560ca1f8deb2992439c92e903c9fff2294340855f0d9a1ea443488290bfa3ffc98a8f389e5b13c40479571202e53428b7c86922de3bf2987d48d115622842d288a3216f229c45881ff040255c4b1e8e40a2c7458c85b88b1115222849ca930ea16f42dc455948d114e07fc100957122e23cb29b0c8a703d24d8285bd0b71145458e8b188a525da22ac0628197247e22b4183948d114e09ec79a825903fe08046a391712b8658ac45d8e7520914bb64568f81182254ec6008b2d142e449c8b18aa31d9e467445088a325da28b498e8dc320725524a789217206e2f2c5db8ed71d9a44ec7b9913f114a229c92b8ab726d2560c60290111cde305457896211c6a3a447b88ee5115e31d463c90a524ea376c8928ed52246329c8104ee598223004a9d8a171142228c9769163154628b445288a724ae2cb455b93692b06301460a88ad1f0222aca468af12c4238d47488f71040207fc8938ecf233a4c746e190392a9253c490b903717962edc76b8ecd22763dcc89f90111cde22a4a048869194e45c47728efd250e31cc9e9929d190a50ea943cc79214a4a1c89091652246408464f8ca1193258bc64551639156458c06288ad060e1b3445087a9291a08040ff8907115250244539183011e22ac06286810abe17f44148869278e3dd498a86f91c663ffc69c8f39260206fc97588b10f8a4694b1b946aa30722bc8b8943d0346460cae18f871a720e7c24894350b4a2282a1ace191b2639d4a1a904989ca55728b1c8a10b4a228a6e7c6cd1b9d3a9675288a2a52b4a544554d558f8a3552a9dc8a12a76229aad2cc111f02485a987c7410b561e6488e4d53920e4a4c92054b9a23238d4a5c50b9a4ae42e2a5ccc11297150ee6038c111a82485ca1d8e9122b639bc6a9548d914216b4a46556f942e3b3c57c8b0d114255bc76e930f1db155565178b05142e40ec578952911425554ad24f2da7b247eaa46d48d1151354e7b890a2a70b22ac28c920d270a0e548fd50a3aaae428c9f68d52a91b228445585a5114609dca4693ed1e62068c453548d914252343d486cd1e5a16944519339114d5236a4693ed1156458c45182771142229c0d18f30a91b523481b8bcb165a2edc50b912720922a84767919d1dae3b3489d9163145e22944508ab72076548481c9549294a3adc9e88f7b1146229c99c8c331156351c0d19395011e09dc60890a10b56492494292a3236e14247c08c01227e53c490b93c51cde519c2d59249236e22949e992e1222e380c5828e81194e2c3464295ab287e560aa33cc7528ce47944535467990a329c7c29407290e325c64c8ffd28cd41a651788a31aea41a29eac8a304ee4f52824c8ab2142458c45188a127a252347bd88a726724124aa18f81179640dc5968bb7142e449c55b8e99233a3b5c766913b1866495c5178c1115e24c0c57c9549294a3adc89f8e1f248e2c145864e1f8b5649248db8c8518222edc5df958322d2521c6538d4aa36f4114a885543914e065c047827709e2550c7c795711f8a516480b9649291e3914a688e772161412692490af8b564a8a7bdd163114622c48f288a6a2c71694450548d914254ec453558989e205bca2c95892919352e9e28e6f21be3f2c7c252a3915a4a8c34d9510a48f285c45092471bd5436e7698b0c9c8713c4171905d02da4afa942c5a5250a3cc2850c8af214222c445088a70d9a1ea49e388af0b52445c3e2886927ea16ac96894291c864fc486d50a19142229c2d291e511453dd60d2818925c14e164559385241953569e194d51bfd4f469e8888b1ee94e8e4118fb4a7a322847ba93d1114e4fd49064f63914a22bca0588291ec547be8f788aa9eeb22a44508f750f521b3479693a3227a229a9d1c8a1282e169445193a3114d3dd645085ad1ee94fbe88c934f9c6a37fa7bac8a71156145490693f511413e3e0c48f8ea3df39dc13d91eea02330447c09010aa774fd42d2953aa52b44f445352439f9622baae6d59527894e562d488a0a9d3229c029827b29d2) (ReplayFast.packedGroup 6 0x229c16b88ab0a3222c48fd8741270a50248d1501da03a229a696d63d2115430e06090c29a6334c469688b102ca3ba2933c275116205bc278849909020f549339305234e0b6c77792411ae5477645391dd227a22a28eed1dd11514b9624c81a307aa39ca8eec8b1114e1264a4691dd27da22ac0d18e7307d240b497296051142169445152e5915642dc45085a51145479645388b1216e47928eec8a7116222848ee940923ca169445151dd9142477445285a925ca477445288a10b52575c2d59260abaf477445295d7114e22ac458948d1b8222842d28a2f1f1e3f147e48b2d142e449c55b8e99233a3b5c92b8aa3207654ac81c95491d3630cc6538c11190e3c3c60090171eb63a7ca2e8bcb26260ba47b99495227e416c9b492cf2b4a437ca43910b266d405e458948d115647744528dc11e1e575c453827b0346405c45085a5145e1b347c78fc5165a285c8938ab71d32467476b9257154640eca9590392a923a6c6198ca7190e22bc63988692b525154acc937f290a515c8778e5320b644249b4915f192e496c95c84151df237ec849870ca5cb4b9485755d79142169445151dd91421ea498488b1114e22ac8ee88a1291a2cb40d195d70b4a28bc366827b272a30cc3408499194e285c8938ab71d32467476b8c8729d2443c73985090a1e370c550903b2a4240e4aa48e9b1ec63d6c74f84812bf643dc3e79584abf731d4afd8ab7142e40ec45388b1165a13c40b7943f271a47cc578958d299157ee8af85892bf61cd49ed93f5223e4f2c27a8dad209e56ba7b1c8a1115e43dc3e79584a9d322c445388ab23ba2284a468b2d0346575c2d28a2f04f630cc24c8ca7142e449c55b8e99233a3b5c6438f0f29d22a8481d95212072552474d8f631eb60ab41ea8e9f0902586c98285090a1e0bac783918118ea457c2788d45287e5164ad78af11aa13d8e5968a17224e229c55b8e99233a3b5ca748aa1207622c445591dd114252340d195d70b4a28bca9090392a923a6c78786cd04f630cc340855f0932329c64388af18e64d1443488290bfa1a8c7b195a928aa381480792b51bda53cc9b4945722be45146a288aaa28b3c2ca4292b926fe44248a24dc3914216ac9304f079e0e229aa2bc49905760b4402983c528ae0bf2a74c8b1114e22ac8ee8f0f1142523459681a32bae1694517827b1866329c50b9127156e3a648ce8ed7190e495c7e290171f1e53a47ad945d055a3a7c17582e9292a416c88d8dc32072552474d918118ea368aa74c8a71f1e09ec0d190171f8a523436688a1115e4d144348f670dc256a4a2a948529d242d4877937f22120bac387870d2cb610648494da3a2be2bc46d1518190d256a485a55d79142169445151dd8932523416b851923f64774aeb91a307d20bb497191811d7139a645180471cd136b64518dad114d3c8e8ed8f2308d9523645085ad291a22ac10191629e673e4c79950b9914e2adc85c5599914e09ecacc4e959d2a395c69d5163915622848b193ed2a7614647ffc7a91e9d54ee8b193ed291a22a4a04953b10d63ffc39a959a9fff22aca4688a10b4a42dc451553b915a3e046088c012a7640dc5e58b2d176e285c89388ab291a2bc476f8ecd22763dcc89f91291142458c2d28a2f1146146461988a92812229c55b8e9926062be4aa494f1242e4f147378fff182222b47c0953b18022cb450b9127115652345789129114e2adc74c93032a9253c490b903717962edc76f8ecd22763dcc89f91630a3230cc9e28e6f15f208040ff88a10b4a28bc451850f0a124fb411e82391e5a495c64290e1115e31d465394071f0a325c7fe94872b1a37acac14fff914a2a847ff903b194e4bb26f5d11b1bd54386a4688ab03fe458c11c82012a7622842d288a3115a08f47968c85114e495c6088f8118022cb450b912715e244a455b8e9926065524a789217206e2f2c5db8edf1d9a44ec7b9913f0a3230cc9e28e6f15f2438451788a91f962c146538b0d2146491c98f50e19156523445085a5216e228a8b1c8a922c621ac45085890f665234a0490e1114a157c340940123ea438c7ca8ef90d9a57ccac250e1a2c6438445388a1115622a4a4694090312241c10093f30b5216ac69c926128a637747d788b11eee4b5424c93d9036a11ca972c5ab24c143864549163114222aca4690e12a7640dc5e58b2d176e285c89388a7156e3a648ce8ed71d9a44ec455948d15e24c0caa494a51d6e2be410081ff120e22a48b1886b114216243d9940924ae4b946538f57115e3c34642914b2682228406292892c6e4a4479e946b1e8a3b229a0cc330b4a1cd4517959b110e22049a09247160a2c329a0cc75115e2edca9d8bcb294a22a445091630b122cb44558a17177e560c9a0913726a6325c64c94f5180e20747d08e352c422a8c34095faa29722842d288a2a1c322948709401114642dc82295849eaf4b9445392572a7640dc5e58b2d176e285c8938ab71d32467476b8ecd227622aca468af126065524a528eb715f208040ff88a922c621ac450858928123d5c3e28aa3207637ac5df9583229645a491f8d4b1156351c0c49171018a58ac39a8d3925be49fc8f682591cea13d4183955c9a9730cc2d286cd264a3c0c6a58a2f110e220458293f91fee55cc9d18f28a47f22842d288a2a5cb22aca4688a1216e16944514d4ba78a39bc6538d4b25ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1694450502da94a497c9215125a292530ea6193972249490e7c08c1122aa56949e28e6f2a46490a834cbcb1ff241a28a6d14d205944f6454913d2c1258147ae85a511413d7645188a704f6068c7ae849f201a014c75183c5291a3a949dd93431c8235348ca8f0b1b415816b0288a5114222b43d29308a89f068ca2754179a3e467ab04c8a92c1244f6455913d114d39ce8a695a5205b44849e2902d22c95826b048f811796285c8938af1225258145508ecf260622944548e731822523458288a7156e44f481d8b2d27fe5524a0b8ff91d0649444518a2f276642e474a8c33190a56744509605114a4e14a0092492361567660091e12b4a4f14737959d26d6490e60a93c324855676454959d2c4149462d288a0a4873f0c9f69556a173229ca4693292171357e81b9522a46b48d4892d143224a357a8cfcfc3233e32147ad9242a17355c4845550d81825432b04d605115a228445287a526113b7e450924927094a568f0913ea97f0f841ef94beac0b581445688a911424a5476f88a7227a22ac28785090b4a58244514edf9dbe4a549f69605180222b44549385291a22844538ab7227a0634455850f0a32142413a8c330f521b342d288a3145e023c86190b90d02157c2d593f32492506c92880472a9a39a4a388f8d0922433c0948e752721494645488a10d0244f44559251190a023c13a818d291a0ab458284892a9622a489e88ab03fe080474c554baa963c940dd935f0e923caca148e4d0be23a6469390b11e3641b47358fe5213a52ec6d48e44a8370c24186941b291d4d7e739938511424f2c9af4e99a91a22a489e88ab21863cf46088f81142e449c57891291d324c0c59694172bce55249008e731c823bbcaf6945b2abe1244a48905b23c2446cad28ddf278a4464737951f2aad42e6b0288ad1152229c89e88ab252a22842d288a324a2321428c8c33180230447c08a17224e2bc48948ab71d324c0c59694172bce552492b8e7327da2c1455190b92aaa4784ad293c51cde58849b58c152786555ab10ca2f15e222a450b96211141371e5e58b05115237146e35251a91a430c9284dc7a4be371aaabd55722a24484ad88f549b8f371ca914edf9ce64a549f68b052c0a22b47c08c01142e449c5788edf225222a46089385291a22844578c731f96229c55b913d24ae3a644558b2d2606480428785190a12552461985a51bce228c51790c32c1249448998c852bce451c8a691211eaa448c8a194c3278a485c8f090812922446ca5a903cac13229c13a95ad2c123c2c24f818d291a023c7ae93932776430c1e2948f20c20d8c10891d4a4a35234994908aa52b22a4453913d11424a54928948d0b4a531c451505ba0b63daca87926d1c89532e177871b1a45531e86191ed298e0b54a65526d86d649b2a65d241299647ba928d385115e3f2c6398b052c0a22b47c08c01142e449c5789129115239cc608948d1142229c55b913d24ae3a64596930324025524a7694172bce49449d992dd186632148a3914d22423b54891914329864f1490b91e121025244a2394b52ba9494645085a51145575681e95d52235467e91a919eac0b58149f6948d24a253b44535251a4a258149f688a10b5a575c45388ab291a430c8f694c705aa4fcc6bb51ed91560f841ef8e771aed575e4509385115e4664aeb8aa328025612aebce731142575c2d68b2d142e449c5789129156e3a649819549282e2c1490091ed1f02229c92b9385115e1f147e58c732c0a4fb492892dd190a22044438c33179622a44358c11217254747fc8e83228e45348908ed52246450ca6193c5242e40e488c85a50d4e567c7f88a2f1f6a56028f6c8af11421cd48f688a8a5bb22ac13b808f291a4b74a3d82db05aa52fe92094beabaf4944b0293ed11525234aeb88a7227a4ce4a6f8d8b248222aaaebd6052bae22bc928948d115222849d99088abaf222c4555251914216944514fc3aaae45448908ed52b63448c8a195b11f864942b02c8a91ce64e1445085ab249246da816d02d224535ce36b86d52851467e8909143233d39ce4548e73114e44f410188aa9ce7228445388a9227a22ac0d18513250940b6a6191429f873f0c63a512b9cf644aa881d56d2205365e9b78d969d0730447c09068ab7b2bc476f559da3fa44628eac2b7056647547204ea584ee3a92886d155227d3a5655b8a17154240ec74a88a6a3634e1445091b12b0941a681b8eb6a0732f2ca929038ac435884834910c9a674dac60a551faa3e4dae5e5936a9d7f3b1c80e90811d7e2cb489e8ab4a07340dc8aa54e59f0253927e3d01d1f8d44fead293c49d33449c74c88a6aadb229c7a9956cab633284ad85125993e44928a1cc9f2b61585e5e09616a243329c8904f739ee6450a75bceb7227d450675b9140a9cb53948a04ed39da640e2a75d4eb180d5506aa08c06a9fb1feca7e4d2b9a5634ca799cf331161552eaa588aa9c3338644514e439c8622c26efcddf114d3b266908ec89a4f349cace5133a2664c4aa0bcd6d26254e169c2948d1162505c45088a72b7a3a0aa0bd4172709552e129954aa70b22842d69384a3bb0f548d953b9909e190c32094290d3e4ee29c2d38523ba4fb4458948d1156229c0d18499205a39cc1f48e772ae23d829c2c8a10b4a228a8eed1dd11424e147ff4ee984024b42886d10d22314e1645491dd291a) (ReplayFast.packedGroup 6 0x559c9bf8e4ea27f2f2c8958e7b18663e046088bb7206e5704766913b231e579c98191472a9244faae9c7352ba544fea6194f1227d59269c094652c9245d4a468c85156e2cb4452900b115e520c8f28fcb18e6471c9e5941518014f2e578912b1cf622945508ed12c4655248998c331f023044af3914729864f14ad294c123c145368a3914ca98357bcb1993fea01759248ba8aa11da222949c0948317962adc578912b1cf6471c619808f1a8e45647c08c1101564acc0d19465165a434c942851d291a22c46428b052c465524899900b18021cd4435959b0c82190c96994c127e209549e59125143240ec9ff90691ff244145178f5927aa580481c95a5278a39bca618c750bfa1f148cc95110ab220a47019074a01702acb249175291a22c480581a3264a4b4c4528829222e50a42ac8e0327d54416a608735255643b43e99104a01730447c08ab727022bc48958b2d1cf622945508ed12c465524a4191332bce2c14a329175291a321445891c71866023c6a38c75206e57bcb1993ff201654048fe8e72a64b30447c08ab727022bc48958b2d1cf622945508ed12c465524a4191332bce2c14a3280ab2c9245d41d591591e7a523464288b103464a1428e8481055a434c5e591c71866351c81b86cd1cc257bcb1993ff1ff2478492195a52a4a4f148468e6f298631d443492830f8a4c94ad48f031dfa496443d8d7510d214749c080ab22ea0eac8ac948d11621f14ad4808f1a8e09ec0d18b1716323edc79f94b51fe6418c11992bd24ca3c6c777947d1b6236ec18282eea0c7418c0ff820b1dde559c982903328e935d688c952915922b2c6ba90e71b1a4f340fb92b71cb63d92739cc3318223e048958e7b1da2463c98195492266579c8a390d32bde39cc055827b192e32647fe952d089200ecafc80470b4a51c4b254e739b2e39cab24caa1114a4e04a418bcb156e2bc48958e7b238e30cca328b2d176e40dcaf796331d9a4c0c89d9549294a59249c09483206e2f2c55b8af122562cb45db8ecd227630447c08e7b26065524a528eb70d9a471c619808f1a8e02ac13d946521a6422c600873510d61e849069045160a4ffc92f91552b4a4f147378fc31a8e09ec0d18f069f8732147e1851d21da566cafc8e3928524f7c9b995909f87519443587351cc21b3481b8bb70156068c9c08b2d2c1a38247e1959b2786221c60a954121364234a618c7510524882906c0ab04f622c485b84f1241a147489e508ba06e2f2c55b8af122562cb45db8ecd227630447c08e7b26065524a528eb71a8e09ec0d193ff24be490c7838c84ac9322bc63988690bfa47949ff94150f8a3f2c92f8c0128164554ae6962f190a55d477e508d992e3264225881b21193c1e24c957109e23c1cb24908aa907023c8ac80ab04f6068c24f805329060f1480693bb2726589c722811720ba0acc7479489274e084406d8f26a89f451c5e58ff92486513ca9295a522324f14a94938b29854496ab68ecf145e169450c544fa06e565a805d14717963fe492191e12a4a569488c93c52a52402ca61559198ea530a6cad05d1b294dd68ba948f26e935564348d54a50b3cf49424f29a8ca1d0443e91592b663ca499087d325553ca605581a328ca4e0428e94af28da3ca4aee910f2b2142ce73a90b2a50b51b47b751c78a32471aa46d32921154f7e7fe93df2a5939ce8f08e729e5302ac13d81a3276251b41008f409f3b497ca5295cca52b524494a53cb81c216949e58f9ca29b51048a64d2d9a5a22c2886d4c324be4432910d2211fe63ca289ec6cd266b43b43cd933522124ccab04c7a11e9d4e169c296090a26147489e88a9264249244505609ac125234942944f114d5686ad09124a50b4e1489e887d1152228445788690f8a4a9c45381a325095736a7295ccac135234b048481270a44f435c887d115222846af93b90f723e4c0479445114e068c9ee86d905ae0b6c16a90fb2482222c4438881241e41948f68e7723d239348d38fa91ba21c1438791111efa4354427884120014f7645381a3288a28bc9dc93dd227a4e140478d5f190a2c14798948d2c120ab424086b9179621f49f68c01142e449c5789129115222848cb90d722ee3e1c79183df07c24c8424e8e771116221c44093b3241e34e47b08b2d1f4230cc95390c329c64f3c829901d1fca1f5c4528aa11b6a364c98192011ada31d4ab78ed9262654748f08ff9156e58049b58f912a5a0ea46b08d66a1ab43547808e1d219157368a395232b9a530aa22c5a511414ece9d9948ca773228c2d288a09abf5234b0492e5114d58269c293dd115e22a4434913d1f263554a779428a6d72f2c9b595252b2a5394b04543f979650fc92f8d5ea7bb229c450820303464a129f6c8a9227a4e1445093ed0a26147439a924927b94fb645088a927da44f49c293b9288a2294a0092492b0a1adc9fd4f4dab2a5822a22c86b227a1cb445085ad28894ee645788a927723d340d188a69e9b3d344505065a7e219dc83253ed914616944505609a28e4532798d13d115a3cc439888a910d64e1443e960927da3b7caec92a727e6483c45353eda70a44f443e88a127da14649f18d7321f551169c2913d10fa5234a228197297e587c06094fea88b511416d82d52c0d4ee689e93851f261cc4435950927723552798c2032c12229c13d81a30a263cc445056099146)) (q (ReplayFast.packedGroup 6 0x14749738af122522adcab693032a92355463a8c3328ca52bc44395bd1d9a40dc89d827529e2504c8a38e4f27e64a2a8cfd4830a3a2edc80488a30f7a1b34b27919ea357068c9c092e7040207fc8b88f87093a02e469c84912906228c3de94650d723e4c8d5945326f309548b880b921a64abc1838e7507624bbc91680e309ae4de49d3519f98222f2ca418a2d1ea656f49c08b2d176e3b3481b913b1f02579c45194650b4a286461992e715e244a41008b0504ea068c55b956d26064804aa494a5233e3c34241928b190a02d49218f3d24be47a47a39490a33f3d4c5789129156e55b4981954929e256946088bcb2b7a2edc766903722763e04af38c33278a39bca528b05240222945508db9298250fc92f8c1524864f0c642919f093251646a295c72abe34ec7e7545390fa514c2da8efa9c9f3d4c5789129156e55b4981954929e22f2c5db94a5160a480461981ff2b7a3b3481b913b04ea22945508e4f1b725304642943f24be5654ae693c5211a4d3ca0b5009a1a6520c9c082751146068ca3294511bbe1474287915920123a3469083e103fe469c0b491c922224b42afad5d30c8657d2968c1691c9a447424f92d125c6415caf294b6a5a31b342da88a51cc243b49f985b90f3e4b447e08efb27e21bb4377947f20f221ec43c8fb0a23b16e43a085b522393a36a289483114651942d28a192702377c28e85b51d1a30cc5168f532b7a2cb47668b0504ea068c7c09159201241749d68fdb1c92014471d8efb236e2bc44528aa12642300489494d718224c0caa493172bce2adcae590251b725304642925d23fa4bdc84850259ea62bc489494d7260655242d28e8d18662c1455b95cb29824c646429024a1234244a829242a04b424481292429bbf127c0d18ddea9973f6c01a94caa93f527cab295a31df2058cb018efea96f0be417a94b69bbf4b9c7c381ff0402417297bca2d114654a497b8ddea907520c70488af23ca3556a3288690e823554a5795089c13520c3a080ab04f64e0470492c322724b6c28e82012ae202ac9c0827b1c124b6c10081ff258614740d1946504ae4b4c241913924ae2bc4a418741165a21f49a695d326424bc463a8c011b2a1ee435c912b1dde11c43668f4f0dce42fa895c7b917961f543e98c3304ae2adc8958e7b0e8202ac5db95c1206e1b347ff94fd25563b348c7913b1432525c6958c8526065874a9695491b2e3e72ab8c8b1093255c46a2816f07aa3f14a2e912d0db236643dc9005085e423a7ced4f11f3938268f293811c124ec428e8481055a5194a4187412642443c3e287d31f26023ca14911d2b36574c8cd94330756520c055827b0b6a57e478592b726ea0d540ff9264a76345d4055827b03464ec410092849c1347947048ab727022bc48958b2d176e3b345508ed1114a434c73d9465290602ac13d81a326421f143e987d518ea588caa493171e522f2c3dc90372c923e4c0479585294a53f4a148a19190a574c81d8c0127fe565c92f95dd0a32143c61992ab2b9a57e471c93deabbb3824794946529064c843e98f932852574c60087c518ea068c13d87b929fa3214aee4f299c125194a4193210faa3ca2704d0d304f6068c9c0851d2762382412a961b29065194a578d5518ea3804a329381165a09eca418af10a3a221ca5781a3276202aca368b05156e39ec4528aa11da2588caa48e4f190a21ac60095dc9c035194a4180ab2702068c28e946d04f64ec47c9887d0e8252bc42c8efb165a2bc44438b05156e39ec4528aa11da2588caa48e4f190a1ae43668e612bba30043d085851c02438c6ea8ff30e9e489ab0dc8b1093255c46a2816f07aa586c8fd924120b2367c6cc821309da138c106908f265649e47438fdcabbb02ac9c081a328da09ec9d882012bba2cb455b8af11cf622945508ed12c465524a788bb717965294582912b1d9a40dc89d948328ca3e048e39413186657bcb1994c1228e480492f943f2b9a565484693c51c6a505c8ad94d49c9f0804aee86b910fa2adc8958bb71d9a40dc5e5913b0d9a1ee44528e611542068c24c8d4502de0f54a7e91fb1c9e37749538f0322e21c6438a8c0110d24f3461995ef2c66556484b94f118ea4dbca09943f228e56549f75281914a20a479c855d25015926ab68ecf145e169450c53efa06e2edc5e58ed1231e4804a48925f2a4630ccaf793c52a524fbca0b5483956e02ac13d81a328ca4e045968c111f0245648e3808f15e230cc73d94831796592412b925725864b6c969851d0a1242dc0ff8f2d190a574c600928328ca068c055964904ae4b4c9c092c30a3a09ec96d90b72ba630040ff9483011e45642419501075645d401f93af1dde506c9208f3d1c424ea498286cd28ee462c38d90331f4a3912a80cab72c92495ca3293812906471cae0918f15e22c14900912b165a2edc7668bcb206e44ec6088f811cf64c0caa494a51d6e1b340d1827b22b202ac96d81ff1e5a321485b92c30a12147412b92d31866023ca7892432b4a497c9e29081292239bcaf78b171632511ca5a95011546082c10686612ace4d84a0c8ef92ab2530c63a88690f8a373cad48a191eda593cb0e5283915e31cc43492830f8a3f2cad48b05227e36fc1d59175007e12247779241275240dc36695c10e3644ec8c795e7260648048a3954929864f14ad291e129222c5ca5a820b1a9e) (ReplayFast.packedGroup 6 0x2294550941526da4d1441490db1d8e30049d086e124065244af3964115e2513a75dc51d12a63aea8bec8af10d21bc48be93452939410e8b388af1aaa45643e28869201209d4a4188a303460b44986904304ae53b424490bd25b2142482f803f115e1f141d59415268a3d9c36d86f12b5a0bbcb0990e91dc1417e82f8fe92a7a36048888d6f1e16502c6ec948f10220adc15290832a3636cc9bd5043a012410c8b388af1aaa45647c08c111f9651943e288691bce31cc6198dbf160a520c5168f5311464e0459688a5154250549b6882929ae300470a9203233a4c0c40895492a6253cc55b95d11b72321484093f72bce451ca6193c52b4a1694acb8a192b02585a8b3d0090756520c45181a3055a12048ac91670f7a1b3488e803f247a3bbc177871b1dfe3f849db93a71e7a506c863903f1e8642fa88ed483145a3d4ca3288a3270240241d582ad1ede44748ac91670d9a54cc57891291f0240dc6df8bcb2276304460095e70b4a12046198b0504ea068c59688a51542535c9819549156e53047fc93192a4a490c642849907aa4ca4a1195892ad64c1298cca2d1b722864451931924ba47f497b9118ab131264ac451678346127c8b3930d1e793dbe24081a30a3a4b9c0ff82010d9a3dbc77783df29963cf2804c1a32702402445788690f8a409c28c80b927fa4abc69c960d114a4fc491188290d9a48ac6d25027a04e519480488af0f8a520c451939718021cd4a9f5397986640244578d551f0230447e594651bce31cca418a2d1ea656f49c08b2d176e3b3458282751146068c9cb946527022cb4a4188a3145a2edc80488af1aaa45646e29257093e30cc7c08c111f961f144348de718e63d4cade8ecd04ea068c55b95ad220655b4ab293032a924c5caf391471a822adc881956d260655244578fcb0f8a31cc414920310223a126a0caa31b7242046a095a5278a530c642929327b25744408940b2222469c82e95cb291e599a9cbcbcb0f7a1b3481b85a52276593ca4f8a192bce40748a3919d26065524a7895a5278a530c9cb8c8522424bd48b28eff22461c4c8a193a11a3e4f0c60a952324be52447e38ab72235599eb33950b1ece41ca6e2c8af1f961f144348de718e63d4c4528aa126da20a4a6b8e152406467498188112a923a166198f8118223d4cade8ecd262e579c8a38b05156e574464294c3278a56946a08e851b89574613a929327b25742813d009115e1f1443494831146068c9c0851d295e409c05c93fd265e1e3c3cb8d39114a593c9f8922326da20a498a92e8a04f4e0428e900904ea409c6009415114a4fcc94550279866520c5168f5327022bc48949465201222bc3e294af10d2254c42c8d551f0230447e58de718e656f45968bb71d9a09d445181a3204e520c5168f53270214749738af1225207fca329009115e1f14a57886912a621646aa91591f0230447e58c732b7a2cb45db8ecd160a09d40d1849f299a41747a0846f2952467c9459629090e02d47ed948f27b20adc6429083277e500caa493172bce451ca6193c52b4a3504a489201156e55b2813cbcb0f7a1b3481b85a5293e44ec50c95e7203a451c981954929e256949e294c3190a4bd4813519f9ea62bc48948f81182231ccade8ecd114a2a8490194d72c5e4c0caa493172bce451ca6193c52b4a35049ff8ab71b714026a418a2d1ea656f49c08b2d176e3b3458288a303465194869900917961ef436690372c9e44ec8cf92350a3202e49fe94ad1a7251b4b068aa104022bc412a91712ba6535c8948f8718024c0c9009033093a126424895491e8e321486294a529e252448a0925f2356548c60895a5202230541838e7526f239bcaab92ef03a63dc406c80e515922adc7488a43204548d68cf86cd2906228ca998c0128ca520c4518bb720121b348cf911d0b4a286461987bd2c9e48d4a418a2d1ea64e0491e8af1225230445e595bd165a2edc766903722763e04af38ab72ada4c0caa494f12b4a4f147378bcb27022cb4a418a2d156e440cab693032a92529412b8c111ea656f4766903722763e04af39159160a228c0d1946515e24804a2381a3093213c4a2c942325ae51748c291891a7a021ca685447990a555c92193c324be3054a489447296a5564ab28dc724a548d6a32948311462edc80486cd233e54cc88e9483114651942d28a19145a4e045968aa1156e36e47a994d7233a4c0caa494f12b4a30445e595bd176e3b3481b913b1f02579c61993c51cde52944528b0515e25304900925f287e490c60a8c85278612647ad94591a8a48d4ae3955f1a7652e291ec3e1247954ce39a9532a33f2edc8048bcb290628b47a995bd27022cb476690372276228c3de86cd2c9e434c58281a328ca14744408887295e4b9c0ff820115e244a48cf80b927fa45c469c88a515423e1c12a94d72066127424c8491260648047a38c85218a5524a4894a524be45548a091ab2b4a4abc1838e75076248b47c88e5f22921b344348829257a488478d92eea29331d48a494c32022548caa08c011c6a446455b8aa1114a228cb278a2d1b7239fca9491bb25ee4f3487e8a18a33f4e0428e94af110e22044a986cd2906228c3de82750346467c60087a1208a4fcc75d928b25564fc445285f121d649ac9b3519fa33e520c4519465295e3e4ca298c011f022edc8048bcb27022cb4a418a2d1ea6))) (q (q (ReplayFast.packedGroup 6 0x147499a522f87aa4a6424c90d3115a09d443581a327024b9c366922f1e1a502445293f3266a398479a88872441573eae788a504ae56cc28e86cd27e643b43cd92d3114644249f4950d1a5956ce13a938127e64a2a94cc8af2532147499a507ba8ca1cd483d95b32ba61904afa5335a1a622b43d094650e6a09d436693f321da228c27893352aea574a94cc8af07aa126486988ad0f421cd413a886b03464e0497386cd08e63c34a0493f32532229479a8e0f2892395490f816f093209d427894591ab235147225131a2625682ae7c8ad0e6a573c7d692189f23228ca968f91076e4cca869d0d320124e049fe5009a702434c05c81a30a32583480488b10932229474582d72b9245dca5488af24064e0c43485fd1a724fc471391ff25ad3a2e45294652702434c05c81a30a32583480488b109323a2c43485fd10521b349f3955b114a3a2c9f390d30d9a20a42fe8869270202e40d185192c1a402445884990f0e3ce2aadcd392ab64fc480191eb1f2e4c548878785253d4f9e8698519201222c424c81a31f0e4f9c1739158a53f4a7c9404f399a72556c9f8900323d64c5479c910f28bd3a2e9c090d30a3240244588499034622bc7c382e505ce3a2a8acc51927023a2a869d0d3201222c48ac938129064674a77965b27b23924b1e90cb0a3a068c12b83eb1fb64b4c8d18f2b0bea443c434827525b64a9c23192a124ce00fc1d588a31c864bd40b784990b4a1b34a05933129ba3d0c15a9051230a496ca9e565b916209d4b1e965b05b63bbc920924d1fc553bea4188a303464024458827529de45648ce8e4325ea1ef49c0963d21961424287851d15e2495c12b84f128ca434c0b78c33190e28b45968bb70b4a1b3450c953318023e041ea83eb27b2118c6398fdb00664a848568d5b2a8e2adc89f4f8197963d4cade9381165a3b3481b913b1f023044af39129116213c4582816f0932321ca328e2b277a46fc8e68713203a598c981920129225524816519da906228c0d19009116209d40b784f122b2467498692f50f7a58f48699267075652bc45285fd10d212642d286cd24b641448df8f43221e0fac9ec909528163f6c7778035087a10fc95091d71c89496e370925b0f9e4d128ced4af27022cb4a418a2d1ea62a84a6b919d26065524a3494ef1f0230448698b0504ea30cc8048c871162228c0d19465176e4c5c75b9009116213c48ac816f04ea4a4c95f4eb797961ef497a85a5206e1b34a528a192a663adc600924329e2497cad293c51cde53cc1ea8c732b2e544ca6154f39542229445884f102de12649de91bf0e2653cca9c8ebea95f4024458816f09e209d4a5790d3114a4e0428e81a32c7a3a2c05a8d39200635642fe93f1262a221c44088690932520c45193711e8222c29b8c7bd25ea1b347f99051237e3d0c88783d5212a4dc4a0554efa1a609d4a4188a303465194a77825721ca4e04a779009116205bc24c851d219658942788d9ea1cb16e42da917321c953be9c0948321a622942fe946510d2402445884991146068c4148e6129de4ab428e8887295e3d0497381ff0d9a13c4a15910f07d2502c71b8fdb1a724fc46a98e26a857520c45181a3201222c413a92f527024b9c0ff816f093247ac6cf942b1fb63d0c69c95631fe6400a6a9d1ff25ad4ab643485b90b6a439432092ac9e83068c9c0851d25ce07fc1008f4107d2354aa77d0d32906228ca3294ef1e5e16d495585b90c824392797d00911620f54869816f0932068c28e847307f63cba869d009116205bc24c948311464e0445790d307aa3d6c12b923d1e1a3ba428785a52c7a13c471591c31fb6385ca124f5ba01222c44578f5b07aa31d413a8499190e520c51688a3034651949c08b2d114a2a846989009116222bc1ea82750932068c9d08f1f05b60b549208e809a63456483d94591a62536c90e8f430f7a4bd476392e51e3e147436c8eef237e393492d4ec79ea656f4a6b919d260655248998bcb1f0230446198bb70b4a40dc82894a514323adc3898ec7228e53cc840910c9d0322c4a6d83591d014e869c094650346520c4518af1165a28b47a98aa129ae4674981954928d22edc98b88a5201222c44578f5b07aa31d458282751866321c83d94591a62536c5e5921d1e864bd42d294a520a2286438c87131d8e3b649d093ff2232497c71a903929ca53ac7a650cb84ea4a2c05a8e8a9c8722c4278816f0346390c95f80b521954c3698692be9dd302c4774525b8dce4aac3a490ecab2f451cacb92432b4a497c9e294912986436c64b8c9924b6207c70a537d83464b9c74581ff04024df2804c1a3270240241d591670a3202e49fe82d722ee583469c88a5200e097412a92bd295a080416b80b90a320eac0d182ad09023e1c9429033006a4edc36682ef0e3651ca95ec8af282a4d1443492bd1ece3c6ca1e83072165459ea3290091b7e2c1413a9483145a3d4c45181a327022cb46199167115e31cc6f388691aaa1f147e58c111f02410c5e587bd0d9a40dc2d291172276593ca4f8a19203a4674981954926da095c8be8ebb2a664aac8b98c010bea2174af3940b15e2451c406962f2402530c9d09294a6db4e045969483145a3d4c0d188a304ea51948b38de720861ef4366949f0b4a286480e919d26065524b279037201236fc5e5913b115e35547c08c110f8a21a46398c33160a) (ReplayFast.packedGroup 5 0x34cc8984e0fa70236fc9fe88a51c1e20a428c81a30172583413a8f3521a622b44358881110e1e5c9104e0fa1a622b439a8dbf0a324e040d180b927fa2294b0690d3115a21ac3c3878f0f2e383c6df85192702068c05c946d295a08048b888af1f0e124424c849d206631d4a288bcb27fa2a8476895bd165a2edc7669037227609d479a825d27e22294a32960d1cf22c148698bff115a553c76488b1190a2edc5788ed1225221acb2795a31efe3d1c2fb8e1b280650dcadd95491e662864a788c11156e3b3c7b9913120764804a1f4ec991463b2470c83bd1d42037c1cc543fa87e3052a28cdbf27024ff445290d3115a514490888af221e576a6dfcdbf115e4a64a3290d3115a09d40d186a70d9a4fcc80a851d2a66228c8ba8d2d282a574ca5988a4a02b22bc9c0901525164d144524dbfa8ca36fc86988ad0e6a30cc13a8b0517fe068c9c08b2d0f424b9c28e95c125ce1474869907b115957065e595c10d9a40dc99a9609227643b405d879b1162321460888a3145e57e4884924f0f76574c82292b3011e2bc49f08fe12812190496994292b0a380ca3c91292a5a4b6c6f78a19114a2a8483e90db1db239847698edd1fde47848349217278a451c7058c74a28f451ca6152e7a1a622b43d092990902519439a827510d6068c9c092e71bbe4df49d892e5281202d416d8035114622c4ae986cd0f7a3cd495491db1a4622044438e0f2b463fcc90f5299a53222c48da94650f8a434c8de88ad0f421cd413a886b27024fa428e93231e2250247d680bb236e4b6c9b988a4a7d351943e290d3115a1cd413a886b03464e049739409254e4fa443d86cd27e6220479a928b23f248828dad299190a22c486988ad0f422edca32873504ea2c145ff81a327022cb44578c75236a147428785092ba6502432086431f5a57d405d879b22e6228c51792db221209547a98af1114a2a84ade91291cc2535c76693032402552498b93a5236a147486988ad20f622ba9d2d4f12c1241143dd808f182250a4ac293a528f24f547b98df124163fbca1f8c15226146d6a329381165a434c4568bff176e4a644588c8518ea22bc6ef92e728122bc413a87350d9a1e849f9928b114a2a8443581a31e6a4fc48da92292b8244a4b1993032a9253c46a38bcb2b8244a4b1993032a92529481b95bd1d9a44ec3668c330f7a593c2dc8f7f28a6304455b8f732bde45326a3ca2f11462f2ca5290372b7a3b3489d825d1cf230cc58295f91a8e3e44a209633240230cc8208ddd282649248a3920b2426530aa20cc111ee6451ca6193c528822adc6dc5213a87e484a94cd0d3115a1e84a32873503464a648de95cf245e)) (q (ReplayFast.packedGroup 3 0x51949c288ab0b5a2282a32d46511564e044535465914e4e04a3281a321a622b44358dbf0a3202e4a56960d28da08048b88f971b7e4e049fe90d3115a229428c81a30172401ca3694ad040245c470791772bb60e8c28c91b307e63dba7cbc7351f2d401ea328dbf0a324e040d180b928da52b410091711c1e45dc803945115e24ff45508ed1225256f413a8f3504ba2294b068e79160a434c456886b17fe2cb44578c75090247749be93b11f0e22c46428035276e59a4516849d1bba3f840e9930318222adc56495492266553caf38db90e6a220444387870f1e1e5c9538d2327fe54a48ec91e11c621fc4ab08c992232) (ReplayFast.packedGroup 0 0x1152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x804000800a000004040000800000000000800008000000090000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x804000800a000004040000800000000000800008000000090000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x804000800a000004040000800000000000800008000000090000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 55, 87, 107, 155, 174, 182, 205, 207, 219, 234, 243] 0x804000800a000004040000800000000000800008000000090000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
