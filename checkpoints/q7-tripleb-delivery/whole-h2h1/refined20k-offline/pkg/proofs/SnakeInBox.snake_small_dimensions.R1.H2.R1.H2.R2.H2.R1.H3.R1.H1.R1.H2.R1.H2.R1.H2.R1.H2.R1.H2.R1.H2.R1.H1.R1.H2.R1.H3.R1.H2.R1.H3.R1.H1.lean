import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e460881)) (.fork (leaf 0x16625c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12c8a8)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xbcd722e2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x124e42274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x20238440861)) (.fork (leaf 0x16a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x133836)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdb5af24a)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13e675282)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xcbd9031e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c6b8c7)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x115623444)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x14585a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14c868))) (.fork (.fork (leaf 0x109147) (leaf 0xfb5ef25c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4581300)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12c651278)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xe05b9370)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x144e82502)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x123816)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x140850)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11a804)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x138840)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12a824)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 42 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x5a034)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf75e725a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x128649276)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1ca2d452825) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10de14426)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdd5b3364)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x141e7c284)) (leaf 0x1da3ac5686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x122814)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3ac738e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x118e2a26c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1468dc)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14620c11803)) (.fork (leaf 0x1722844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12f8ae)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xc7d8830e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1622bc568ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227448821) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x124818)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13b66f4dc)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1398c2)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12b826)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x157ea8290)) (leaf 0x1ee39c6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf55e3258)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11d88a)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x126645274)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x10ce12422)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xdc5b1360)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1428d4)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1025fd260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcdd94242)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11762726c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14ce92522)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfc5f13e0)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13d84a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12789e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x145e84506)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e821) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xd55a3246)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13a66d4d8)) (leaf 0x1da3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb5d64234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ee36270)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1488e0)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf95eb25a)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc2d7e23c)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12a64d276)) (leaf 0x1da3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1131a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1348b8)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x142e7e284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x131832)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219422825) (leaf 0x11ae2e26e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe9dcc252)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x150e9a28c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xff5f725e)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc9d8c240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x114621440)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe45c124e)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1942a845)) (.fork (leaf 0x15629c51883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10a60d264)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd8daa248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x1418d2)) (leaf 0x3b8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x122e3e272)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf15db256)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x15a6ad292)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x85)) (.fork (leaf 0x1a62cc49883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf45e1258)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbdd742e6)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x10c611266)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdbdb035e)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13f677282)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x121892)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1346614c0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3ac668cb)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1368bc)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14c69128a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2402803004003004)) (.fork (leaf 0x110197) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12d653278)) (leaf 0x1da39462865)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe0dba372)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x145683504)) (leaf 0x1de3ac738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x152874))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd45a1246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x139e6c280)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb4d62234)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11de34270)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x1546a128e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12964b276)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10e615428)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdedb624c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x104a07) (leaf 0x14267d284)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d81d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x103e00260)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd0d9a244)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1378be)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1298a2)) (leaf 0x3883906a0cc19031442044)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x14fe9828c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12222408809)) (.fork (leaf 0x1b22e44c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xfedf625e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x120810)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x13165b27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de3ac578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x113e2043e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe3dc024e)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x19226444809) (leaf 0x148e8a288)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e821) (leaf 0x154878))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x13be704de)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x121e3c272)) (leaf 0x2023846c8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf05d9256)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1498e2)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12d82a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbfd782ee)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x13b846)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x14167b284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x102dfe260)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xced96242)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x14d693524)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd214424809) (leaf 0xfcdf23e2)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc758723e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c578a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13583a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x146685508)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e891) (leaf 0x153876))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd5da4346)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13ae6e4da)) (leaf 0x1de3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11fe38270)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xee5d53a8)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x156ea6290)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc357f2fc)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13c8c8)) (leaf 0x1ea3a4728c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2b7))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdfdb836e)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x10e1ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11be3026e)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeadce252)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x1478de)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xffdf825e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xcad8e240)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13365f4bc)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x128820)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd9dac248)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13de74282)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbbd702de)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x13a844)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xf25dd256)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15b6af292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbd5732e4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x125643274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdbdb024a)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x10c177) (leaf 0x13ee76282)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x121812)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13466127c)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c668cb)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13683c)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x610a212422843084)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x145683286)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x123896)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1408d0)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xb4561234)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1388c0)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 42 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x5b036)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf7de825a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x128e4a276)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10e615266)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12681c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x141e7c4f6)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1035ff3fc)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x122894)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13783e)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x129822)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x18620c21803)) (.fork (leaf 0x1b22844c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xfe5f525e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac568ab)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x113e2026a)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x148689288)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x20230440841)) (.fork (leaf 0x1822844e821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x124898)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13be70280)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb8569236)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x149862)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x4f01e)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf5de4258)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x126e46274)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10d613266)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xdcdb224a)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x140e7a284)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1025fd3f8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xce595242)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x11762744c)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14d69328a)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb214424809) (leaf 0xfcdf225c)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13d8ca)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x146685286)) (leaf 0x1fe3bc758af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422744c821) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13ae6e280)) (leaf 0x1da3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6565234)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f637270)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1566a5290)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12e82c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f23c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13c848)) (leaf 0x1da3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2b5))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdfdb824c)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x142e7e4fa)) (leaf 0x3d83f0780ed1c83305606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4d897) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1318b2)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xd1d9c336)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xb255d2b8)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x11b62f26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xea5cd252)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 7 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xca58d240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13365f27c)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x114e2226a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe45c1380)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x16629c51883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10a60d418)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xd95ab248)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xba56d236)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12363f272)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf1ddc256)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15aeae292)) (leaf 0x2023f47a8ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf4de2258)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x125e44274)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10ce12266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xdc5b124a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x142854)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xcd593242)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x134e6227c)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x116e2626c)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 8 3 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 29 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x640a813024043084)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfbdf03de)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12de54278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12781e)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x145e84286)) (leaf 0x1de3ac738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd4da2246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a66d280)) (leaf 0x1da3ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb5563234)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11e635270)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x148860)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf8dea25a)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x129e4c276)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x10e1a5) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x134838)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x103e003fe)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xb155b2b4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x11a62d26e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe95cb252)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x15069928c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xfedf63ea)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x120890)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x13e8cc)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11462126a)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe3dc037e)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xda19426845)) (.fork (leaf 0x15629451883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd85a9248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x141852)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0xb956b236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12263d272)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf0dda256)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x159eac292)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5702e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12d8aa)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b8c6)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b452825) (leaf 0x15787e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14167b4f4)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xcf597242)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11862926c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x14685c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12f82e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc758730c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1358ba)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x144858)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13b66f280)) (leaf 0x1de3ac5586b)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x11b806)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x139842)) (leaf 0x1be35c6785f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeedd63aa)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1576a7290)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x79072)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xfadee25c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc3d802fe)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x12be50278)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xe05b924c)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x144e82286)) (leaf 0x1161ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x105e04262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb355f2bc)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11c63126e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x152e9e28e)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133e6027c)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de39c678c7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x11562326a)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xea1cc2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x12581a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13de744e6)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xbc5712e0)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13a8c4)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x12c828)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14a864)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10d640784a30a0510ce1158483099a11fa218c5e90d35072e0e8886f039510be35188c10d4110b63f2865d0d3510ae0b1880e88531c3c3888200884f19343258224884720541c9819b025a071a209c6df0dc620aa208c37f0fea204a201c6ab0805102e36686c9105510160dc868908071abc1124401847207fa1ffc80f0a1a22b428343fd819a033c11143fb8fbe1f341b143f78b9e0fd63a9872a87e7196c32f82008373206434281b90d110fc6146828b03fd0fbe13d828104450fb664b8ca6867b0cf457d43eb867a2be21f4c33d15ed0f9e19e8af484c7098c50543db84c628221e5c263140d0f161318a048783098c50142bb857627f21dfc2bb13f50ef615d89f887770aec4fb43b9857627d2165c2cb13bd0ede16589dc876b0b2c4ed43b3859627621d8c2cb13ad0ebe00589ce875b0c444bd43ab862225e21d4c31112ed0e9e1888974874b0b144ac42d985b225221d1c2d9128d0b7616e893a86370b7449c42b192560c6c158891c87430c6c48c439f900a12521cdc8090845087e403821e81e7200c0794075900e01d21ccc6d11035086610c85d310390e563f283898bd61d021c3c49d0a150e16287848709e90dbe40e85cd0ea61cb21a4c0c510150d1e58685ed161d0cf6577800115e10cee4f0848f13c50ce60af880e86571e9c3d2880f0092205a194c06900c90c9e389871504010096124802504a10c6640684f5111e13ca16fc95112a60b5620888108597274c11589d4857727c44f980ff8952203c07f84ab10250a865068a0f050f049c40684cb101d098e4ff822f14010276223809d102902fe4df89bd10aa264a05bc9a7016e26a2005c00b1372269c4d4826100160bac18889b9017e25ac4bd898b00160c4416289b9017e26ec4cf89a11326261c4bc832712d10986429897e817f26a44d389611096258a005c329017e0c444be82eb12de0b7c4af82d9129e0a1c13182a105760b2c130800b194a328c46f400b801623b2130c26111f50b2e165890485770aec48942a18542248a131c26312650a1e16a8940817f0c4417582c505b20b744c7899112fe25ec4b5896d12c2258c4ad8949127602fc15882871236247448b890b022e242205fc92b124a249c05f831886530c4417582c5134626944c98323131625ec4b6832792b2254442389528647264c427897e86370c6c483822712110c6e143890a8633117c405431192e208b44b942eb858a0b7c4ae42c585d60c4416282b1050e24b449789271236247448b890b022a2422188c2dd12790bae16c894a85bf0b7c16e82d5127d0b7e16c894c85bb24d4001893685b3250c114894485ab098c162893084c70a84131892085430aec150891085770b2c15d890285970b2c16a8ca31942237216ac00b11d50b2e13088f8858b098c158891e84c70a84131890e85430aec150890085770aec1628ca1193e236a162c00b11d10aee13088f68563098c143890c84c70a8413188fe85430a841588c9f193a2362158c00b11cd0a8613088f4850f098c47e82870542326c64c88d48543002c471428784c223c2131c263050e327464d88d6850f002c472426391e6098640388ee8017200c47040098012223400542578012222c00542538012222400542458012221c0054231801222040054007801221cc0054005800a20ec003422f800a20e4003422d800a20dc0034003800a20d40034001800220cc001422b800220c40014229800220bc0014227800220b40014225901220144134223900e200c4124201900a202441141ff9006201c41041fd8016200400441fb8dea002a0f2c601000d076e2ff800683b317f400341d58bf6001a0dcc5f9000d067e2fb8006832f17d4003418d8be6001a0c5c5f1000d06262f78006830f16f400141758b76000a0b9c5b7001505c62d9800a82df12fc003416d897a001a0b5c4bb000d059625c800682bb12d4003415b8966001a0acc4b1000d055e257800682ab12b4003415388f6000a0a8c435000d053e2198006829b10bc003414b885a001a0a4c42b000d051e2148006828b109c0034143880a000a0a0c401000504fe1ff8002827b0ff4001413b87f6000a09cc3f5000d04de1f88006826b0fbc003413387da001a098c3eb000d04ae1f48006823f0f9c003411d8782000a08dc3bf000504661de8002822f0eec00141158772000a089c007076e0012088c007076a0012087c00707660012086c00707620012085c007075e0012084c007075a0012083c00307560002082c00307520002081c003074e0002080c003074a000207ac00307460002078c00307420002077c387001103b619e800881d708bc00240e5845a0012071c22b000902ce11480048113089c0024087844a0012042c2230009020e1008008810307fc004407f83f6002203ec10d000901ee085800480f3041c0024063820a0012030c1030009017e072800080bb038c000405b8112001202cc0870009015e042800480ab020c002405381020012028c07f0009010603e8004807301ec002403580f20012019c05f000100be02c80048057015c002402580aa0012011c053000900860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6be0d78812836306c440941b38366204a138c271102d18b6396881c8c531cbc40e44f389e62032276c4ed101913d627a880c89df13bc40646278e622072312c2570ff909e613c881684df09bc40b461d80121ffa30bc7bb103d154e2a988108bff1c9c40e43b58f82207a061c0c310150306060880a86bb0d7440f43a9839a20520e7c1cf1029072e0e58814873b00241ce42dd901a13243c784f281230ed404889c7017e26f44df89c908d2202c4d489ad132e0b7404e897e84c325fc227881a812317fc1d489a9134e09841d489a70bfe024416e899913020e9c0b182df07460c6c2f983a1122a20fc48b42619326265c13082dc812302444bf4609975e157c5d8423f9022103c3e6848f0aa508f611e823f03fd145e297840282f3203c07d817902c10ffe52185171489031e063880a870f203c287838682af203c1ff81570a260892303c02f044517ce2f9892887530ea44d8437386e631aa300c37318d117fe1d489b285bf0b7c4aa416382c625922fec7a10ef517ee62387a9189117e65b0828316c517de54b857f153117d64088579090e156a2d7cbaf0d622ec2059c2490166092a2d3c0050445169656a81ed15a515a65528aa7152e2a6454588711505116e5b0864f16c511462b4881287c71b44365823504910cce19987b1102d0ebe128883d0499017602f805d06710eae10a8818874b012c1f1880a82cf059c4074323903a1f343e88819042a0b82188c6ad0d5220aa0fbc81d042a0dc417041f1899a134c10041ed83da07c40fb85a5101d07c62d3880a83db20540f681f1102616bc40542eb833a066c0ff42cb901e129c1f242c5854e1ac440c427584ea205a15dc81d05920c5c170426389b6135410040b79022156c4548556816b12142a9400b8bea17dc13182bb05b227bc16583ab074a002c16282eb0622273c4de89d112fe0c8c05a89bf08a2254a05ac95912da02dc4bf89bf137a25844b180b508b6202a05bc97b12d225e44c6899f016e26d21d2c3a5130e0ebc05f899a87570ebc05f83ab133e26dc00589d08bef0a8450c45f59456286a1dbc2a1142d0b661db85f5075226dc16c83ab134117d64e683a91362269c4d489cb137e215c4de43a985b226744cd832305bb0ac44c142d985620e944c442b1875217d42fb82d905ba17cc15845f785be255a2fac16312cd17ce2fa85f3101624941f189268beb205c2fa85f31016249c1f089248beb203c493804f124917ce492804b124d17c6570800715c517be58d80051639179640d8b290c462caa2edc81b17ba1b9c5ed44ab901a12ac40e8c3d0f2e30fa255cc3d064a30fa1b9c37318ce162c6324373903a12ac633837318c912ae255881e89bf321c12b8c88875b323c0048c9087570e944c683ad02c60bac4b543a58756137c16f83a489bf058c4b442a1941a0a8440a84df141d06b60d688128bb320443e585d7891a154a0b1c96100e6258a0afc9bd137e11c4235822480c3203c0af806102c5175611682228ba70f2427b45cd893a14222e5c3730f6e0d922dac6510b6916f62ac88108b7712342ac45b98ec61d2a2dbcc2105de308a2dac655044916ce3c487788acf03fc0398567035916b621b84390401168e40e872d11761cba2a8c68310310a262a8881082af203c1f281570a0d0a161448285044506d60da88128b331dd445a877c86e70dcc2c5881c86c30d8440f44f18e021c0c10044d189e22032143c28709a220522c5c7dd102103961288025103a0ba417080e500f6088a2c4c5eb0d49013630b861d0401012e026804b101d161e049809503fd160616982d103fd15f640c868911761a2a2bbc3ef049515ce34288188a071ca440e44798d4a11e434d41fb98421d5c611417382e607ec41543e58a06203a026c04d07ca205a0e0ca9703822a622b8c47308ea20aa298c52d0a6220aa23bc67b08ed159630582008957319463384ab0f9e20622afc6bd0d6e08922aac7590ebe20aa2a2c70b0e120802139c273102d141637585048a83292452f4435898610d2295c7e50cea148e2f4851f8d4a226c34f40c98192202a28ec68d1031146e352889d0d4507260e488148a330bd4414450d8e8a22fc3a445058b621ffa27ec4a30e8113ee3f284290e8913ae628824518a5032e40581e9019511e60a5847889d320540f3849289cb0b241b244e39842308c3b187650449138640581f301951366065880a89af08942e5868c883f1b9421740c590162124062407380e6107c40544cf970a2e62265cbe704622fa225fc7ad0efd12de63884b6897b202c0f780c4897721fc1b144b985920d72129c25318f512de1298c788893130c2518448896b1f9c24f874082bb2034278815d09dd12a63f284a88967122411244b18a22142a257c80f066210aa256c5110a2a20aa255cc6506f2319a254c5eb0d35094e63a825318ed125e21487ba892b1b843514493902a064c0e3449189921dfa0b4c169101d122e2ca88108903140c458850488fb227c22c421f8bda087a23dc80d09de22c4276447983ca0892202c4051031071e0e3881488ef19e410044678c121dda210c60f0eed09de13b88168717094c1c5407380e6108440941d183a2205222fc35f103d01d6409842100e9115e40683cf0f1e13ba22ac237046607fa200c23b08011126115853f090611fa223c7cd0f7910ee292852b0805)) (q (ReplayFast.packedGroup 6 0x2cfc5aa4529948614a4522474d8e9a205a3dcc80f093a1d240b6850a8f6f2034243852909e91ed635784150d411ece6028c148f3b1ee43ba475f8f3a203a279c75f09e51d660ef87588a43290c2908a448f6329b453a41458296051431d414d82a2053431d41918b8a19120c7c18f032207fa3d4c6a502961a6a3cfc1dd03ae20a23cec4a70f4e0b2c098850a8f37123440645bb901a077c2dd8810848b1e6c4054181830209123cdc1ef01811e665d38bb88f2b2bf410b8afe8f2320540f7878b824a071a10ec21d04051ca6406875f101a1ca440a4781902e177c35281d90c691de60f48492884f205c21382250bbe18d209ac4ef026a13d23b8c7830f1a20aa3b6c1f10ee90b7616e875f914a13423acc80d079a1e3c28984d08e9b17ac3d286348e7f0b1411147378f561872398c57b04491cbe3c784c789921e9c3bb44c38986131c100472d94ea2a2a395c52f09d91ca627684f303be0a1c0e54727880608942ef86a489af20642028403081a135a392c8190ba21f6c2b94721899220320f1c81503ae078c0e5471b902a075c0f083a886f31f7c1bc88188e33154c0a685bc842f086410b881886670ccc198863c8e2b06bc42e81b08e27092c43b824e8e2318a40ea85028e0b1bec37e82008ab71bec2ad46f58ea61bce3aa82248ab717242ad46f18412080a377c20d0405162e07e80e686f3162c1bc881c825300b409486308da31b4415b88188dcf300c60b46dd9806304a1e2cbf717a60f1236bcbb317851b4e5c68ba48d932e345cf45e596ce2df22e9cb3b16a10ece59d8b5687430e841d945cd953a2aca2d2ca9d157113ae1dc8a8689bf29c454344ab94e22a32194c32914bd12665108a3a808b011451a4425944228d21edc3c10bca2a7a1e0c3b90ba62a221dcc3b90b9a29ca1dcc3290b4a2982194c2a10782292a150c045077228da049c22900260fc4194404587620a845114027801e0034113804508aa009a032c229012601a40c8806484af165c12b86d70f321f643fe42c38f6612620fcc7f9084901de0fc807684430b0c11042b185620f6a16fc2b1135a0b7c27589c487630ac41d884df135d0dce25583728bdf17bc1b9460189561802363c5ef0c011afe60e8c2e8d33307c6164697983a30b234acbfd181d1a465fe8c0c8d1b2f2c1f3468b975a2efa344cbab177d1a1e5d68bbc8d0b2eac5de4683970a2e6a33bcb5d16e5199e5af8b728ccb2d7c5ba465f868e2d1a19ecabf0679195e560833c8cab2a545544653952a2aaa328ca6714f9002e0058a5687b726b41d842b187b60ac44c243db930226621d6cc7f07590efe63e83ac876f31fc641431b98fa320a048c091147d002e048800b14810b6618d8a24812319441db83db077e024416c89ec8ca30c6c514464f8636289a1d6cc810759094e639825286e7318c1b9460198c20dca2f9cc5f0c0117c662e8600895730ec25545ef987212aa1f5cc3707d5176e61a83ea87d330cc1f443e797b20f9a1e5cbd70795132e5ea84cb0bb62f82265c4cb17d90d1e5858346877b2c241de43bb960e0eea1d9cb0307650cf6568833c874f2b3c1d343a3959a0e8a1d0cac90741179654285d394de173652e85a5948e0f0651983b98542287a1d8c9c305bd0a8627582a107820ee44f289c107610a861508a1089d726ac26fc9811329058e48b816287db24540b143ad87da0eb426f8c8c875b0eb464a43ed87da13ac26f8c8a89d70eb464944ab89d6313c2558c4489d713ac62c43eb87d631342558c4287d713ac62b43e987d2312c2558c4087d313ac62a43e787ce176c5f243e789962fc21e5c3cb0bb62f8a1e5c4cb17dd0f161e285db17bd0f162658bea868f0f141e5834716310f2e2f78b26878b179459a43bd877a0f141a38b16878b17bc59243bd8bca2cca1ddc3bb077a0d1c58a43bd8bde2c8a1ddc5e516610ece1d983bb068e2c4a1ddc5ef16410ece2f28b2e867b0cf41d985a515bd0ece2f88aec874f0fac1d385a515b90e9e2f88aea87470fa41d185a515b50e8e2f88ae887430f9c1d085a515b10e862f88ae686370c6c1e5809113d20ef218dc2a114290b7e16f83c507760ecc4f342df8542284a0b1c3a702c60b7c1d1831b074217ca2dfc705090a14fc23f42c18de2202c16086ef102d0dfe1bf85888b7317842dc455b800218542f385be88cf203c28785cc87571e3c23342e98f9620743e887cd07560ba2282c80d0a26174a045c229011601c403243238f960c8a272c81f06e21392004c0090a0910d621a880e870b0e1440645599036228c36341cd902a072443181cc86cb20442ad88990ab10d7e40f836510de0d7a062c0c50191112638884488a0f141c407436386c6207a1adc35b103d19361b2881e8adb15b440945578aae2042325c55b102115be2b788128ad715ac40945098a12203a285c50b101d191e27b880c852f0a5c40c4645800216fa321c72b1039180e00286028c7b18f440b439784ae0e5a320c68b103118fe3438818873701cc1cd42038002080a31dc68910310fe600183f88c6b191c40b42e18d8e206a163c2e11039039e11580e6852b0a5440c42998532206214dc29b10310a7614e8818846308c416344c1845e1302319c22900c918c61138026867f0ba440e42e585ca2072171c2e310390b9e173881c848b091419f416182c2203a23fc22b08fd) (q (ReplayFast.packedGroup 6 0x21c620182250bc61a920a7c14f08b10b2e40785a905951db661283ea8cab1e243b646538caa194c54b8a99151e2a0c4388a8086bf22441b8835e912f18843ba48398326208234ac80f0f5e10d2348c897103d0ade15b869487cf0f9c34a43bb87ce1a421d1c3a307751e560488a528d2b20e434a43bd9072302a1a3c3bd0f2a0d1c5a448a5877a2d123dfc3bd16850f2e5e483ca89ef0f4427b43378f4e0cdc407443f813a10fc405444f813a113c405459b8b362042278c4f11149170e2ee85c28daf041436b479b820203c431088888c0b0de43df41df83be1e6c27a41918c0a0642461c443103522fe0ef879b09dd04a611d812887ef0fdc40e4093801a024a447c107111d212617c8848839f073c40a455b8cc2156a296c52d1489126619d8498917b10f440d487d8c1e0c8443e48bb83da07a4228c45110252146310861f040103263f283b48187202c064885101850c86190831f105122de40f839306b922d62c082029163120c2a948ad978e0f2a1f2c3df07c9229e386870706b9011e0238630914b080413184a10a6a1212451c6ef03fd22861e783d104910f0e40683c309711216242847e913f1d4c2f187448a13144c284489d8fb2189244dc5e30ebe089244bc35d0c66224244ac88f0401224616682cf03fd221640888850aa5221e443881c911f040c07a85350fe9026e04c809b03fd0f8615b8690855f0abc41442ad855a16bc40c404f809e0f8440740c79016031c42084d890772ed41edc83b178a0f6a298ca430a6229120c2ca43030a2912446c80b009212f238ac71510251e06289878090fb188c30c8251100e205a28bca43148a14a428b416d82da0892156cbaf055a2ec206bc9bf137a035c234880a8fab1f5431247058c3221e22e1c7050b86191236bc4f10b921912308cb6110fa2d8a1e2c6d707891596308856491170124407485d901e049442e456f8ade22ac2b6437986f220421c4c7a5071122263d382630ee5221e24687890a05221645b828881c7038c111488190262a042fb887f95162a82411c80d079e208a43cc81b11420b823e8c7cd0fa121d63e88818864f0c9c30f864490e719b4338820090c304bc006823b005a2182435c02d0491213605080a501660ff22b4caa70ad22a0454541cf839e21340e348678dea1d22431c09b0c6121860ff85870c61125e29c84968a33308461185b70a311ac654b85831531092e126887504950e2e358838a8aef0c5c2bb448f891e2032424c2f704461d8c42447bf8f9a1efa42fc839181121761988338853721d414d485b80e61a6a42cc6e10d35215e3f487c2908b206414e88450531215607e81ac8f7f206442a82150f7e207242ac819056a0a72321c6431039214e3a588ad0e89213e01f80c48c87190c45386268aef08d42bb484b8f9a154a424c0030449211e40e821501c920fe2f48644835f204c0d98849035d1f3e024880a8c9f0ad432746f98c1e1f3a1cac7af0729162637085888d1b11dc3e1453b8df21f943e14039869200e406041958a760654409464f842a0c5c12445fb81a2034c41440eb81d6088a2f7c80d062e2074246879709dd12e6406848d0f1213ba1d2c81f06e212e2027c04f074a205a24bc81f0fce125a040c08100fe10aa265c8190f9a08621f6c5fb0bdd0ade15b868c878b0fb415b83c487d317ec1f443db856e132a19dc33b0c9d0e863ca83a087771e541dd41638676058c1ed8ab8877b1e541de465f8f2a197a16cc33b05b1024619d809089d70cec0b184ea87830cec0b183c0808b058c19d8044907b058c19d83db15650ca619d816306510a8619d816305410ec619d8163076102fe19d8163017d0ee619d816307722a32328c00b0ca11b1e2fd86c686e717ec1b946018bf618021f5c5fb07d5176e2fd85da8d2b0fb434a469187da1a421e5c2b707950f9e15b8bcd07cd20ee1f68bf890730fb45fd48378242048c0ff4835825a04bc0ff48338ad229ac53a482f901a14141e48513105d160e2c28583044920c640885330cd715ec05b41918bce0642334c6690cd60802417c8a709a11f4636787d0905b0a04018824e904f105c34f4469937e11a44de41478d5e051c3504825901a0f0c411c59509dd208640a81e9011e0ea2404c16306760a842a0832907fe28c2403c27d04fe20a2400c8170bf22dba296ca430a5a20322b5c2530be212dc40044518ad622dc228453b8a762042402c78f0ed9200e3c3877c8fff1724281400b8676286c3ff800a87db2fcc3868bf48677203419d881082c720340b183d107d90ade5e882b7179d200664283ac8fff0b6404847598eb2132440647fd83be1e6c2a941d98316076435147fb824a049c3ba47f98fce1c1c3e14197889a080209ec1970e91045e09e811704011fde225844d04010b76406851309920b723fac2010a8a129421947df814a027c14b47dd8dfe1f0a10cc81904321f4620785728f9f1e3c24847c9901a1e4c246847a8f8f0c9440e46db902e1eb41ef863c856f0adc36d8818827303ac1568222826f04e409b8458890312044074197832e1d023e2c1ef10151f06406850f090e0e1444886468f1720540f3878a8f03143c112414b8d361e04352814b044917066158c1118290b7e2e086448307290c0c18a4485632e445d18bb4817f0ac405f82de8f7f1f2c408479b8f3620423decb6b0f77) (ReplayFast.packedGroup 6 0x10b640688b1101610e42d684370e0e0cdc40b8331101e132421a85e90859118e14183ae885b1184232842c886b203c32e87e50a3e055c3da86af08c614ac21a82008bbb1f9c32644a18bba0b7a23fc4a108fd154e40684c90f12013a1e9c6ed11d9055e1c3880f044a0f4c0ab42e5867e0b941bc855292131d8c3a1450f901a143c243864687332034264840f0f12013c41784b908060e6445048278d5e209a483c49d0eca2302482c8110fb62216246888489a3203428983c909a10a46147829106b9180e3b186029207111421e8779101502d63ed80b48f7b2d3440b8b370bf21ef2381c4d509421c0a480c5eb0fa11c96207872491fb152c1114875980a21d244dc81d0b9e240243acc150ed920f61168224829b06e40a68224807700a401d47b990360c1c1818337117a11043f7880b0a8a1de43c8880f094e233c22885e9082e098c3dc889a825704ac22c464d8c9a0802404c5c910e917c63b182248bcb17c425b436d86d20db4414454786f21f6c163409d8a8e027440445698ad217920b1c09d0a8e058a341c5690d05133e2b484ce89d702742a384ea878302742a383c0808b02740224651813a151c41e4329813a151c19442a1813a0a8205fc09d017d15062a385408773151c04e83b88aff151c328400b8a8e002c5338a7e84a715fc12944b78afe12da479c569170123c62a38a649113151c531486d8ad22e0a392c6d90e4919362a284a50e8102de05b8556833f04dc2018225033e1902318c7ef0dee17ac3a5403b807618c21aec81f0c9a21b41ae416f893a05bc460486b893a1d5446048538aae1cc62bc87309067111440d47d18fde233a2abc55706ca0de447841658fa20a240b281551181154e24785528db71bb436d47d182b205bc3a3456b8afe18042b545a58b4a0e8a321c87b048d18fe3c4877a8c37174447e4611969618445a6457f98da1fc4637456996ee206c3398b788a9f2a442b4454b8afe06fc409454990321964367863a8a8f29640ca8a5a88d3204c5418a8f106500be017881a87eb207c31f835a858700ac1114143982a2ed43e8402f831a22240a1802e83f3217c60c41538c2a186c100414382a61e9c09e402f82860624017881f031a0fd43d3813d094e050c0c4802f103e0654088810d05860c5c1648469005e1e9c09e84a7031a103c0fc44699032178c42986f50ec60f421fac469073e178c429439f8222043437a8763103a0c5c479439b876a09220fcc1950a8e15240fc839a8587044c1fa81db091e153c1cf85470586152a1cdc1110bc619641cd4143831a050c444864289b70ad443541438f4e1dcc0c4818d0f4e04f40a984db0bc6050c1d84901903a1d4c31342bb903a085415d48898bc6050a39bc5cd074115de11180310aed00be408866f0312150c01788db0bba0c9a1e8c81d042a24021dac3d1101900be08085430cde06340c48111021a0ed444485e310a61bd43b1881d05920c5c39b802f12030dc419f48ff842a0942444c8890c871e9c42881530279076e40e87530c85062e0c581db10a523ce1b8821505920cfa39bc819081e11a21fac3f51039079654b81bd153106360c681e510a5147e2f1885303ca147a375c6eb0e6d232e30c88fe8a7b1a7c465869c8763080443986448737147c1cd869e84c30ec404ec97f04c2027440541d594ee2a2c4794189831207544294195832a14f440a48ff8dd21922464c7bf16b1154640c86d9081e1542441c37105920e94436864c8287050c0a0869e8c27183430982008c7f220c1b0446990321544464863e87630ec405f8469135123f640c86cb0a3922de40a8195116d23063a388c10e9100be10b82150f29008e011802f049923ee5b0828516c523e61d18aa1156d1f461ed8c048d1f1b3c34747958fa2206202ac29700aa0a72347c40f0d1d15ce40c840f0ae50e8e3ca83a287431e541d043a78f2a0e9a32bc7950cad0cf63ca833c8ae720643e6857291ef1e943be48b19022103c45848f5902a079c0e348578cde215a0d4c1a903460ce23c5c78b1025111e40f8663088d1ec6405804904891c0e38184848e2f2a942b485f70f610c9619287170e1a0b1a284c80f07ae14222c1c583102114be521852f148923ce5518a6b09bd05b609a816d09e90f7630d83dd0c7923363a088cd0e8521266108c230eca2122478c2c7091f123c40848ef9022101c2a1855291db1ed4393450787ae144c28348eb8a22145420948e9800a08920d8c781091a0c62031c81303d206c403181ac91cf0284052824891cb207415d831700f701ec19f43d987b20b2a471c6f50bc61d2a470c057036113de24785930a2213da46fc815024e13a2420c06f018d09e640b8279108209d246ec28b0002204440c881b081e110422182011162203246dc53f0a860802260c4870af2143c26047f98a721fe246cc44d1035235e192881d0f1220323cacac50b362b0a048c795012221a451c409181222942434ca43148a28c44348a2e909330844248c22866f0cdc3d2881691ab20443e585528bff207424685d10bfe2334281453d8a7a2042459c77d11661dca458c8110f9a165429f88b081cf0bac44880e6873320641cc863a8ef31de440a449780020414175818f103e125c40946758cea10c2469c7ad0921013e406850f091213d2025c04f0096202a467c4a70f4e1d02462c32b0671)))) (q (q (ReplayFast.packedGroup 6 0x1084494c8d10ee9249e3d3877a910b1c343d388b2808f20dc023429b90320a6c14c471794ea11a4548871690db03fc25381ac81871ebc4364035806a030c02c8051053100d601a8041053118fe40885951109016e40b86e10c3217ac31e405380b6014c14c43b9850e18fa0eac261067628e42b58a770772075440849258f121dd2328c0730d41058e1e081628be72a0c3284183901601c42f9417b9486291440683ff101e060c0bd47d58d9a1f522ffc5ff1039087e044821e8db31b641e784588a8314bc31143f387e6150203dc07b058d13ee07f84fa8f6f0e143db842a810b09cc042826e924701cc29e46398bda18e413744b3826a12ca0edc81d0b9e076a244c81d0f121bdc244489b899e1a12189c31304fe0eba244c81d09121d542d143bf8df60efa0b6c81d1022241424687db081a168c388816c904f1fbc41345ff8fb617fa1b2c5c9110d05ae408848709ea05ac1b244b3903a1bd4314889b096517fe40e87930bfd05ee0bd822292432074281c7890dfe140a07cc177105103a607480f9002506de0db8806923f0b0421747dd89ae100c3ee423181a608c2486c41d0806178c3f786a68bab17540b642758bda17ac13a487f94ea21fc23e484190160334420475d8eba3082457caa1074d03764df89bd01ba22ba463c70d0ee522be06b890d01bd1d1e3a588af0e8d171613085c48aa3231c2a8491d96de1a0a3f6c7370bee2042275c81109d61fb222dc45b166d1fb62fb87368b8b12642b54325864a1dca1ecc3d9101d16ae40b8b4d0bf217121d6c6e30fda16ac30e425384a60eb2326c7cf103516961bc87cd06b9037e06f89be82c71694326816287972ed41e54199914a2d62045c1990115246e4df857113790efe2e4883e86370c6c1df486d894e21b248cc49d0e852206440847c922f02fc212491596de2222481cb9d0d9123f60388632913322f44d4403b807607fa436c7ef0bd62332430c5ed11991fa65d48bb88fbb2264320465f82863092073c7e90fb9005e04d88bd1015004e00b801301cd0c9e0808105064d170e08081050b85195e008800f10c10d1e32b8346867b0cf41a343b7867a197a129c253076d0c6e129831a8d0721b434148f190da2e5a444c86d1729024604888f0874f2af41d34883949e22220cfc19f103120e647e881e86bf0d7c40f44978202125a3e7c44f12051c0e441881e8dfb1b8440b82c10dca1f3c13943dd87ba205a36bc839102914d608086d687ab1bf41ea408d8a6a1c0a013c08d004d1c9639288188dd716c437548038886206a079c48f01e50e8640183a092270bc417983fc8a8315142a0447988f2308239ac89111f911e661187350eca11e2427c80b019e213a488c07103fd243e10d8202816b02d440846518ca20e82486c2f305e2088a2a5c54b18411d763ae8c228cd32a842d241d58cd20752485cb9d17450e8e039842e82c7058c1d1490980720fba47ec37107e20d72479c6f50e9523b6370874c919f1104221820084ef205c1f78223043609da382c81b0dc21c122dfc4a30b7d229e37b881d06e20fc445345418c260c0c10044ab8a8212aa17dc10f05f50ac65c382b08d1f1f6c347485388822142401ca6b0ca11b6e40b86190db51f66398856c8f7b1bdc40e47b98fde17a438488ce8db7205c2f586da8eaf204c3f7841d0b52129c22846ed96da23ca334c64d154103864df80dd1379037e4de80df01c119362fb8a828c931bdc3bd45cd8b9a0e82311cc211846138c17c82f70ba906f654b8a99037a23f22f0c7530bc21d2a2f9c1f301810ac615883da837f2a5c54c81bf037a0fba1dec3bd1831173629585cc87ab14d41ea45d7966e205c5a685f9060917165aa826881ab035441445ad95760e9a2b5ca4d111109a65b588f284cb099413483ae8ad3188c40d45578882206a2a5c437184514de2a08a76864b0c943bb452b8a82137a286c49f0eca143228fc3e9096f17cc25b450787b62cfc5da8b551746122e5b588f31721121637a874688c7217c62d846288fb2adc1d144658a8229dc54542cb80960b2c4054463983230a42ed856a81c3038441444478dee200a21cc7bd11e510de17b82f9044510d66108757184510b6283880e87ab129424241298086023409443d3890e0d921ccc7cd0ff1009e016802686671f643e9882a860b174c2b443038b8a20fa08cc1190a890c0629a853704010bee0848403082a107a172c5cf0e650b7e40887db0bad013602684451035064654b854b153101fe0e3807f03910136408880d009a207c1818307087e064440784e91026223c207848b120a0cc440b830105f617ac40d843d0882110c42886590dc2202c100854506661d343c882df0266065442941918322196440d419186060c1417d8301009a203440f848b0322132440a8811081e0cdc1cc81950326155c17288130fde129c148873109a21da446785e91036110422187f4873310fc1818307009a207c40881c703da206c22189030f72204a148c5e31211064640684c91022103c48287db0972204c1cc816585222282026c04d088a206a026c303060e10fc408804d0cba206c38388150f9a1fe4409877903d2111c0ca81c6809b1c1c40688b105f60c1419b880b086e10e42d68669085a01342f38645032220443e68595081e14ac3f286ed02ca19f41e983c907aa11f432484630c79) (ReplayFast.packedGroup 6 0x42c2c141d5879a18bc31581d48b8f182c33685c69057194c415433d89662abc4ad8a7b067a16b4535871692c316b419e482b90560cf23bac78f0c1e1dd24afc0bf0675167e4098a810bee167a443c191003214bc443495d84220eba347c68f088a206a4adc00b14f6194a347c68f067602440058aaf076e194c5358a788d1f1a3c40d478b8a8a1dca3bfc8510efd17ce1d085d6894b128c252878b101d0f061e085f292b3111440d412b823e04aa4abc21d0669216e1fe83348fdb12740a5c133029517f640787af085a0e1c112433586920b0442d41f583ea0afc19a45f38fda17ca26dc21509b502ee4058049030502e63c185fc80f302ec05c807907f9169e06b80e10b4e057a350c1490de904e614a81390d41252e405808f03d22102487c835039d2416405808f109d148e32d852289df00dc277462d903a1f6c3164133826618f247ec811081a241247bc80b011e0ff406546ed889e11140e3447f8402120c23f45d384d21bb430885d291eb1b0c34d47f5902223d440d81950c42187c22087f5101923d640d88130326111440a44cb9032197426545b38dee16ca455c235024a081a257c049095d142621688ab0a1122a62cd858d0751222e3f887e506b5160e0898582831f063c47e4319901a1e2418c485d969a205c2fc867690b3186447b483d901e28bc1ff869290571c5c2d64801906e23d23e8c07309290ec62f483b08e93252c06443dd902e17ac3d783dc8d6b1ad45d74115902e045407846678bd62162332c6650cce18445ac46fb843a1bdc3e846e9902e1ba42f381530c79109613084248a8f190410b85468d2728e42b546278c4e2072347c0bf087a26a2101c23904051a2e11d84da83d71f9432e87c283c307840f588288c5b207437d87fe8c271d1446887428b631a4c347459f951e2a92260c59f0b6220aa24dc49b098116ae37b87a70e91163e297883c896f1c3407f874487d31bd43a3401d803a207a1edcb4d114a2d643328801099e22245d3868b07c21a5c5dc88ad10be306461485db06e60c6c25b83e9184a305460283db176a16ac5d14575894e222c42e4133826618d2162c58f058915961128731082e15d224fc49f0eaa1bdc3a24205840a243a036c2010aca01b21cec6130ee90cd619a839c8c4f189c454862c8b572cfc2d544f9891a13e2497c1350de91e1e30787870b212466439870482c729ac0b148c5866e23122d5c5ab17211ad635a8bb09173186445c488783ca169c358484386061274466833e8b971c2445943e587ca203a2dec793091a208a261c81b0ce61c120bec17d10510dd610a825111fe172a154c8d7062e1dea103c31706620c3a0acc81906ea0aa414a404d862e013418740f5840e243a078c0f101ea054c370863c82ab05540ac85bc88ff130c23f41d383ba074a3afc1910ebd1f263f887e507e90f3e40683cf0f911d7e2fb86b11026000c0f2822286c7207437b888686071d9448c42c38e120c0a0b4c1ed03de1d7a03ec07d0585025640f87f10fde0d8c0c98812805b105c35786a680230254016801082cf203c0b3884302d1107620e87ef125d25563be81f112a618842c8477d8e12187c3be495383e215143bd4951903e0df440f839103260d8a41ec529107a05ea03cc07902c10c9630c84c90f5a0c924a7c4c90f4e1dea489c9130bf50e5e0ee839690631e942f044f3901a13243c084f28c67182400180c88bbf100c2ef8659126901b643985c680cf019c0368632858b204420488308427084c16282948e23207424687890e2112fe30c84be83bf1e240ef4945902a20dc27447bd91ae16443bf83170f7922e638386178f4a1dca00ec7e5003a22e430b415d8b36057242ec0ff094e2172481c3db12062eda49dc3110d6a0a6a3f9c4c9124d027604e880c82a3054437a439b846a0e6a3eec59b0b1e0722259c09105b2286a1c0c8130fe60e02194c4b31019058e0b1881082db05b440641d58fba2062023c32903a900460088046926f0ca449b416b82d62032073c66f01cd22de08389448c6f18dc40e473f927620322e3c6fb0b8d09c63d282708cf310f440d43138a7214cc45b40e9846a0c4a007c00f01d1186e22288148607196c18144bb8c362062009c00f00250d6e40f84bb06b515be2b7881281170a34045426f8ad209ba31cc2c10c710c9e33c832681931cfc5d7401d8192207a00cc01d003205ea010c021003e05ea2e5c8d70b21104620885ca804b0c5c012494d9022123446d859511a9252e117860890ab204c0f388549293087427e4945901a07c43c789448e7f2ec4156873e91c7044408687a711c5251e4068595097125162418822925300c4123482f8e0e1f1a3bbc3fd037617ea2c8c9290eed13164068591098a20ba4a1c81505d6026c3c848b5916a07fa045c069011518de24687cb0c5109be2f6863704dd23fe18b88fe9283206c33887048f8f1e9430c88b28f2f1e5c3e3493f86f21f2c1ae493d858219bc43c44fd8e161e9c27e46b58d6a1aec41549278dee249a49dc5950a1d171e2e3883e8df31e9c38386f8927316bc5c448cd8f5e233249bc1d508f924d6370851a90b7216c26c49338726206c22288149263207410a88e4925f1b94218484b909620423cac8190cc61e52496c6090789039602a80e492571f2c43dc66f0a7509c640b8337065609bc43d82708843)) (q (ReplayFast.packedGroup 6 0x23c30c87a504da16cc25e80cf0f7a03aa1d5c81b102e1b8430c83ab0ce621e21d5c81b10320ad44b4880b101a20540f7808f052e0a742c1851b102e1e9430c81270b660eac463451b815a072a066c32101d500f640b85eb0dc2202c3f7851b066a00f43f680cd013e08bc109822285472ebc5d882a305561e7a15bcb910f322e8c456883b056e0ef434b88f290cb300443247a988c61ea4610437398020dca42dc81d06e2211a3d4c65307c22e8c34488ad03f21afc231860d1846094c3b285e50c661ea2345c8750bc91706006881907e2221a174c80b000a178c42d426780e61ec212cc31705d108c6133825904610dce34585c10bb617941b9825282fb179412940f982fa000c07c49758bca0c6a231c65317460f843448462852f206415a82969253003c44148c7903a085415a8371102e17ac3d286190dc218d446387bd00f603ac142892892db00c4140824692bb02fc50d44638d2e22b42314865980a2192479c60d18520c6c2ed85e490cb300434585c10bb6179418d837386e6217e60886be8f5320ec2ed8c050b811b76602868a88b72d2c40b867708b6192207ccbaf1762032415582a301f11b1e36e8c268d33217c34c468b90be306a344cba91775194e5d386888017002c329460d98b61b1a300cc5b0c01179662d85e4890b1c3424243b1876208022c1c8f31031039e29c80e6871f1ea4408406380c6204a0c7c099031d0416082860c85730e3c15c42e385c62072008c10d0b05003600680108c7b21944bb433b84c20cea01ec80b019e00f419a4119902e1e9445981190c791a1e16083488a4b133c34344ed8c121494276405b80b6205a0acc3ef100e01ac0ac43cd901a0f3439543978abe14f21bbc3f1127d07d61be81f4862b0854345416b826a05aa15cc31506ee0ae41cb48e98c3222ac40b48af85421ad2374c95d0e6d01164ba8045115e25b20dbc1b707dd14be294852f11d1184633286110dd111c64df8471137925ee384877292ef2d2c40b819912ed25e61da824a82172a640858a9692ef245422d865a92eb286c13048e991d205ea173c5eb05cd23b6476881692e722bc54546318f4a18c21b3c37b06cd20ae3f7841b105512ae255847c92e3174c5c846b595061ad24b7c42f06fe159a0adc5eb0f4a1d2c0ad8388915f0cec50d4719859201320aac1550e32089229bc5370bee22ba4b4c445103514de29b896881c720641b880e292db2a2c3df496b84d21ba24b4ca83151625ac1d344ed89da1822073c7cb01cd23ce10a837100a9221e441806990320ad4034829690cb066447047bf91f2221c23e4541803215023d4ca8312d2204a32dcb3f0cb505f65d78bb10e920aac151817c81c7206410a829d11fe009402a80e28d6b14dc43246a18a6e12aa293c2a702f513b629386b482a31ea447941318d42054208fc131023e13b232dc65b0f7d25a6535872d12d125ae535852a92d311f444388f8853b206410a837105390a5e40c821506e20a5a031c19300c524ce405806f019a13623e1c81d11220cfa32ec65d0f851216164848510391f4620187d091c317e448a4865951611f216ec3cd05b91856405881300de1852387c6731035016e3d2805a8c5f167c53687168c3b2cfc31742c5858a2042103c2c9040d185647080c68bcf1e8c3f5861c83a70e340e944b5833a20d223bc737110e0e821d9cb4107650e561ca8933103611dc4ac8815024a113c274447790261f9c40b8101020e206c30a84770e1e179c25a87a5102d12d625a87ed92d2205a1d4c08b10690e56407881b102e179c3878101020e11dc30a88170f5e1f941ca86e10fd9074640a81d110ca0ea2143c2871019259e130883d1439174651785d092bb163c29547bf922a1efc308c61116a9220e00881fe90d309ec4ae474384f60844126469d844a1e041e4813708e20fe22c6c59b0b1a07222f8c39305920c3a2b5c48f091a20741b882ba86071d0c18185f084c309842b5888310d2109223eca6b102223e423e85f7150614aa1b0c3790f960d820a8c7f112ce054434e46a18d42259a4b4c6e10295259e3f8874a92cb1ed40ab496386f60df4403416b82d61c64172c2250dea0b924b0c80f009207bc030495b943602fa04eca1b013923c619b83310ef523161d08304916f100c29e48a5893211a21e7c595079d21de212852a905719c433341ad80e6106420d880b102607a40c981ac8e4b204420787db0c7d0b9e2b48235102e1b8409942e385ce21dc17140eb87a201ec07540bf817e15ac4418869122d17464af8a39110620f450e89168aa3154440c45c5901a286c1ff85c48aa317443ed85510e4915fe2bf882a9113002c24c86530b3e2582400c00b0932194c23489608f7f2dc444446e996e223c2341cb710d0519965b788f08cc72294332465b914a2d6a324c7bf0cc918be3df8b5a874f2a8c1d3447d954611f2259c4b314f1137e2598a7a8123024453c4499812229ea005c0910015027604e84de8677027453b426184c212620b1c261067502fe05f8498808f011c0b1462b900220520c7c00d031d11fe180847e8c1b041c3744207846a081a109c21310310e6633183988a13142440744af895e203a305c7a50c9103c607888168bbf1e9c46245838226177a04ac7e50129004611b8010858718341614103820622da1dfc65b077d003e090800e8217) (q (ReplayFast.packedGroup 6 0x1cc29f85430cea02aa02ac031103a1bdc0fd8969102a02840c9880b101a1e245ff881b18622e2440c89a912be286c05f849903de023c5578b9d00aa2e74018881d0dee07ec40588190142022c4b4880d0f122ffc40d8c31171226a44af8a1b017e126440a8aaf024e20dc30589270002205c5a68a31122e1e1c44b8bc1166e17e4347867714d6304426787170b5a232448a8463172210e41c78441112901560f181cb09d2074c1c8894f14d62f0442c8a310e2e29d42bf8817169a245c2d6894b10ba304426780a512d2202c406881d0f121bdc40a808f10b2205c0f780550395029659b82b50bf2232448a8463172210e41c784ab030a05ec2978075041e102405680a5052902ae4288654814f1bfc4b4880d0f12205409387fb112e187c46d892a814b0de431f40a1901602840248031103a1bdc0fd8969155e26a44af8a1b017e12642cf85ad111220343c48bff103630c45c4881503de023c5ce80a50396166c5358a751102198c267885917822d3431e80a7103a1bdc4068789091a183c1b781bc814f10e45c88c1108c502964b4880d1026223c018881d0f12206c40a81270b22110442840a18062207437b89691016204c4068789103620540f7808f102e1e9430583b909a6072c2cd88170f4a203444786f70f1212343f7805b0bd61b84439811f02a1015630789691016205404780a700aa027e160888c80ab040c43c880310e500c640d881912d2202c406881503de023c018866f105e1f94383881700aa064c045809f03c6072c27481d307220d4c1aa80a112d2202c04f880d103600c44178815011e07bc0e58817009219bc307807681430ad414b80a10156003c07e81590bbe1c4c2b488b28143202c024881906e207bc047821508aa17043ef8956813f25a4405880d103600c44178817102a01544a588190116012438387e50cde0dc40f7808f024e048409188370eea0fc44488001041a211415a845501ea087425e882d066a010444b822301a2034c3ef88db045e1b5c4958391014101564058969101a206c018882f102e01243f2866f10320dc440a81ef011e204c07385390ff2027c0f181cb0b360ad410a800d00aa202c0478359033606741ab82eb0fbe11544ab4055839e0e441a98355052e181402a87df05aa0d2426c85f505820af4039842f014308541b8855f0556000c066409f8cde1fe441788170fca20641b88969102a049c090812307e201a415a82150b8211544488001043a12f428d879c80ef029c343887880eb0a7c1528828807b1fbc40b805b0bd61e94025803d014a0cd2020c6a50a7a0b04133403190320dc440d89691016203440a81ef011e0ad410a83ab009200340bc81e303960104274808b12960e4403a867305160fc41a68929045603f41f780310ad2183c428882d0e2606b411180ab0142084c48f8348806301044b48815075600344058819011622440bc880d1036023c0f181ef039613a41c8807507e203f42ef894b051624a41f78bc1173a2abc4d48a1b017e257c24c8a6b0e2e16b460885f90092085415a837118622e2445986f709862d340188969101620540f7808f02f2072c40d83ab008213a440681e3072201d440c800d07e203f42ef878f08822552018cb371192245403b84c90f7a091c01880ab01d60a5203bcc011712257c05f8499155e2054535857f10ba133c32983e114ea20645188339122e0cb41518799115a0dcc0fc8c050d7e20ec3068ba304a62e442f284390bb612ac2a08c2880eb202c40c808b03ba00340248215056a0dc40f7808f052e0a741af87df015603bc4b1834909b20af40d3887d06421e7c123832d0f1e131c19c404192d2205440581ef011e05e40e581dd03c60eac608800d0092206410a82b506e2206c40987ef00ea19cc145828d07e22f04175892911222e740e78391013e056403b85690c1e20b438980ab01420a541a484d900820af411182a510f901de5c48969155e26a450d80bf12be126440a8a6b0e2e16b42bf8a751102198c2678b4d03322384329880b0092204c3f7808f03de0ba40ee8c311032203403b88130fde25a440a81dd0b36202c0248819042a20340f7808f0f1e164426481bd01f20cdc220895481f3017416382e3063e090c4898275066901de21c8b9117461a2445683e700ee30c43c481fb0dee1a5c2cc88b30c1a0cdc129842b0bca176c61483bd107603e4064831f01da060203bcc010f5101d640c8215056a0dc4405808f053a01a42c1835f0fbe03bc1a484d9057e01dc03a41599032085415a8158837b20343c785910992134c40987ef111e12342e3844700da0c0419b85df083610ac07f83cd0fb1027e40585eb0b120cd404f821307f901de1c08077070505e64b4880b075630442fc8815001a012440c8215056a0dc440d8c31171226a44af8a1b017e126440681ef011e2abc093812107e2170414e80690b060d7c00082cd046629ac3f880ef0dde03d410e8b9d0e2e29d42bf8bc10b5a09b45a6885d099e12f443a860f166e20b4464854b0446245428d881315060d744a881bd01f62a2c1c688f908722e442318c01124e1bdc478817902c217ec0bb85b3069121d64b4880d10320dc415a8215102a0eac006812107e217041668233097a049c2c845b3857a21f228dc621111e2254439841b11e912f63c4878f0f2e0392136c80b0092) (ReplayFast.packedGroup 6 0xe341c880a703de023c0568813129601e42b486190c3e188409480bd0fe21fac3f080070fd61fc4406880b091a1f6c3c486f701121dec05c8739019a168c08a80a8800f2074051888d018e0b040398071085e220c35480ed04161dc43cb8007075e201c1f7836903760bcc1c540bd806202944b48815103601e430f8621025218642b480a7015a204c4a5880b101a0e4c09380ef0246048432c804903de023c07a8569014e25a440a8813129600c4052881b0cb20e341c9880b00922034047848d0f121bdc3bd80b911e21e8c04480cd0082038c137827501a202f406740f5903a028c063833501c601c4076888311221e5c10580f88153103c2a440a3814e25a44058815103a204c4a5838d072221bc06880a901461c4c13d827f07de258c3bb80fb035d03b601885af173a029c2fc8b370d1e25a455789a9143602fc4af88a50b5a19245a688c9123a1a1440a8bc118020f8440e88131296203435785171092015435a8595122e28c42688385080501566008b3717820e4c6188b3f087218443cc88ad0d32183412985e50bb6015461440cf87de258c03140898d9a165c44e407992d2202c40680a5102a0e4c40d8127015a204c0538123024200c432c838d0722023c2c887890f2e207406787f10fca045403c881b0cb21c1203cc0f5081e1b3c43c88c30aae152432082c10a8a0de410b87b1111a02ec3b987c3066e1e9c1388089122603b403c40cf92d2202c4068815014a0e4c09385910f1220743cb881b015a029c409894b024604840188659072201b4024808f0e0a03d402080e3019e03440ae82c10176115444188910c72082c13b832d06da01ea0aec0311036196443c411587e2022c1af40f592d2202c4068815014a0e4c09385910f1200c4053881b01de02b440e87830f1a1e5c409894b0246048432c838d0722012404786ad10f20b0420980bb109e001c07a40f9875e08741f7834300f503d622a88831122082c13b83af00f60da440340ef8f1e183c21040ad901a223c40d80ad08822142056c9691016203407787970f1e223c40a81270062029440d86590726029c047844110f202b446182c10e120ec44468773042e02a405182710492095412340ef92d22054052881b101a223c09383930b22110442840a5806225a4053881b102a202c04781ef0092203400680f5014e17e44b48815001a2abc4d4880b143602fc4af8499011e07bc53587170b5a29d4018881b0cb20cf42d78b9d00da01244068125024230c45e080f910262a0c0c986d70e362a2c0ee80a50f121e3c3cb881d18022cdc32480ef0062206c32c870481df2d34464891d0d0a0f8406984390cca1e6445680ef02ba204c40580490116060c6088b87057e04520aec4551106224410588dd043a239c3f2833481eb124c07a8812822b14641ed40d3822a15a403b40a5935225a44058a1b017e20545358a7501f22a0c54588130dae029c00681211782049461881270bf22abc4af84990e2e16b440d833d006216bc5ce85910ad21864307861f0c422d3442e8b3711922474342815d006216bc5ce80a70bf226a44b4880b143602fc19e8aaf12be126440a808f03de29ac38b85ad1036049c09285910c3221743078b37169a232448e86850c42187c40680f91026064c454800d02422f046188659091a1f6c0fd86f7014a249c3ea877b0172236c51887a3122e03341c78c1101a5057640e8c0107c2045421c86650f3222b407781298f9a1c1c46d81ea81df207407782b110c9045647c81bf016202bc38940f9814e202c4b48815001a206c0188049101a03d6447865912d2205440581ef011e11044288077015a125c0e640ef81161cd2071c80b03de223406382c10ca1034e069808b0e6a168c39c873b0081034e5c384bb122a10e415b40cd901a0c442c9843b09e902b62ab88c31129029e40b881b0062196438240a5901a12343ed86f70f1205aa016c5eb0dc200b202acc1103f100f62bc83d2806300c44b488150726049401e8055040e2072036c80b011e0af4069888c80ab00c44b488150726049401e880b101a1e24246808f0f2206740f78423047a124c40985750662072c2cd88190fde01b40188969102a0e4c092803d101620343c4808f0f2207bc40d81950396124c40987ef101a123440585750b36015420d856d014a1d641e684ae814b1bdc3f7889f0e6101b609482b5110608241f88581040a20b410e86fb0dee1d043a28961113e1dbc2ea40558b8e07c4036403d92d22054018880b011e0e4c3c8819d03de108c02a80a500aa00f440e40a5903a0b2440c837102520ad4200893107e2038a01ec8170bd600c44b488151016023c40c81ef07261e4440d86e1024a124c40987ef10560b2447483710396203444787a50f1e00f4099870f0cda21cc0f88227022a05741758427041a105c1cb884480ab00c44058055103101b63c988bf07aa0f1c0364055902e17ac4b48815011e07bc21183930f22067440d81250926204c4158195039620343d2878902520bac1f885810002015444a8115117d02866148ba30c0220ec345825280ab205c37086190726134c266876f03e221cc31a81330836076434d8731082216ea018c9691016203440a81ef011e206c018881d091a01543e586ff1242085c0738813014e072c2748355068a1f7c4178817111a031c43d87e50582))))) (q (q (q (ReplayFast.packedGroup 6 0x22b4208883b173a2e8a09bc8190cb2022436785950992103c28983c90a0a04ac09b83f908de0adc220848304aa214437182e088c7206c40c86590e09118637088130cb208bc3e8840306fe018a0c3c4050806151a08ec81909921e9c2b987cd0e0e07ac3b98187023a236a15bc3c9025604dc15b4319891a0c620a7c595090e139c0a7822488431eec210444790a621e221dc0a9087323e4283442788861b143c5441d915a1072210c48b0f322e8c456883b01531b7442f836d0152094a089c8490225107641d84119802104220bc6cf10350d961b2881c88231b7442f836d063602a62f280a918221eca1e1c46711260e1a069c81d17fe07ec06941b1901a1e2426481b0875b23243dd896b06d20eb41f08b890d2e16bc1e143fd915a08440fc87b3184a0f621d6c48b079e083c1d643ed8f7605f21ecc6bf01520f620bec96b09160f3c107817c87d72e24245436792d609a410788ad03f20e0c1b38ba307c21a5c1b5831b06de309413a87b2865b1f5c19643db92ba25ca1ecc36f06d6094a1eac36b06de0c6a050c48b0d2e07e405043d3984a0e5a1e7cb9d06cd0eb61f083ac81a71a5c06943ad8d2e0eb20bec3e1115a05f21e6c8ad04220f1e1de86bf06da094c2f281fb07050eae3cc836d115a0eac129417d83f21a641c5838302f90f0e3cc83ad86da22b418d83ab83f2044e1c185e4810b0b043708084819b043408980cc873b30ac30040a9985602a21cbcc2b07d50e2e6148600870730a40544381980e30521b9cc050dcd0dbe618851e86db30c4306436b98620fb21b4c91d0ca50d9e341865286bb133c3294359923a1a1219dc33b0a9d0d5e2e98b9284d309a45c942a5854a203a136c53304d90306060880a86871fdc40d433d8e6a207a0c6c18d0aed0a5e14b8810807b00f4408418f887a206a044c78d0111005600a818e86671eac1d6432d8daa1e1431241039036040c401891885e7206c428865910f2230c10085c90b6214d2177c5d7182a0844602400f9852003a174c8190fb6198440442e5966e141a0a6c80d102220643ed848d0aa6053414442c78b2a1b3c15742b788da0fe2158c80d10321e243ed82ae8547165415142af9032103c1c284d10809013e4068595091a141411e87490c120a04027850f0f2e25e2155c571018d0a9e4c98163114a257214fc80d0b2a0a7a152c50909360892151c513079213e214fc4d307850a5e204866a852b008429485a683e717b418141a988c2055a023ca1b101a264c6108c2305ee1d943b1815f0b1e011a060c80f03e606a4060429386762a2a13fc6b50f7505ee0bd83a084f713542df4277887a1f143764275907624e4108425590320c4412a426f9026105c2bd856e84db1fbc25385a10ac9099e3d785eb10d61274386888b1199098e08183f284ab0ccc31d424786e20a4c348424386d60d9a109c80d03e2084a11ec3cf1019089e40681030f1e0e72109c5bd101908463698902841f242c344420d902a026c3bc420585da0bc441440d5886e0bd417780d483c712dc19c41858f1e255201dc455007505fe40c8a43148a061403a817f055e0a7206dc43d103503666108c230b6e152c17a80d901b5076621b88c081df206c30780ef10f2110433681f083a70e4c0e940858dfa021430341d3859222aa0dec0910015063618b8235042209ec128415d937e26f40af847302b9062e26480ee831306340c4818a837701c41058834836f1d6c188418b8bc6062c30140db81b620a20d7c26307b1069e51781a7101d06b640d86590e09069e4068a1b07fe21da0c0c80f0f5a13242844055978220ea007c055001d05e607084710e9105c61e286c682db203c25387af07be16a4240416b903619bc382415d88ea155208ac16312cd03e63e685390fce1972003c007003a206a07ac75f0dd1038e5d78bb1055a0a9c35b817b01c503b610b8215103a12343e58502803b207c3378707003901d65218a45030a05ec0bf807481c71d7c2e6402d8cb200b2069c1f9186223ca068c6f7091a1f6c3c486550b921ccc45986610e761912067c48d0f120b92066c6e50cb22432016c7ef005902fe3c487f2817b16340b640ad94360982054cc310bb5029e0b88288814b186430b40a3837606da003c679000d01e6336841c80ef04940938590806330ac018406d903a1c043ff400f87d6003a02ac4350e92197a018c76d001f18044ba400d8896206a003c969155e26a44058a1b017e257c24c881503de023c00381cb14d61c5c2d6857f14ea078c01880a5103619645e0838d072216bc5ce80a700da01242fc807910262a0c4a58a8b00ee1864307861f0c422d3442e8b370252232448e868500aa17e44af8a1b017e12645578815011e29ac2bf87170b5a206c30c885d0c1e2cdc5a688c9123a1a142b48813001a078c5e0839318620e341c8886f101a1e240fd86f7129e28c448b8c11071e10e43328799115a0f9c34b860d04a617942ed8c2903f20ef45ff883b17462e445c382b501160854448887d06f60454007858b07de028a02ac81d1802146406983e100a901de0538969102a202c0f7808f000e072c018881b0cb2012403b40a385b60eba03cc81b101a223c03c844110a101e64b4880b102a07bc04780070396206c0188659014e012403b400792d2202c40680a5102a0e4c40d812701de048c09080310cb2) (ReplayFast.packedGroup 6 0x7fe47c83ac829720745ff81fb0d32051e0fc836d070617941294055901e203440d818b00a9032e38788730f9213f205cc5eb1116056c0a54055903601543858709119d0156409881505ca202c0f489a904aa011c407880d103602fc40e82150b2a13241ff87a713260454517877b0ee602e415480a50f1a15a430f8817028e0b944058815008e206c00e880f101a1324052881717822cdc557899302c6045445285ad169a23242fc87a70ee6187c2b480bf103a0aa412a88010c920854600859507fe28bc40982b3087e233c2418b9d1436141421286b50f76015460881f10c460a0401f8023049a032c01480711121015640e8817173a08ac2b489a9101608541b8880f1026254402a8281007e008c12680cb005201c41f8835f03fe1fc44a44055902e2f042fc881d18021d246088054828f22845ce8275081e1b3c32c8459087e1b0c46784830e7e14142018147085e1fac3f08073055509d65e08c01155e2e2450d88170bf22cdc4c98163114a16b45a688c91002192448a836907c22a0c21286b50f76122c1078ba3115a02a441d827502f217ca172c43d1035098e3b38619169a232448a836907c21344304842084ab203c406881b09921e9c38384490ee6110442840559326058c08a8801114a16b459b8649169a23241ac83e1145e203c541896b03e21e646108c230b6e188c45682f501be148402a80a882e72a0c4c9848b041e2e8c45683e701a60f3441d85d7175e2ec4156817902e507c64b5836902fa0f845c486970b5e0eaa0bac35d1136196c5d78bb1055a149c35a41738a4e0e8208ec83b01a70f1c06940c1874220ec2eb83571745015641d83a11746175c1344047955e264c0b18819170e103c05684990016206c367880d01122e742d78659087a110422189a90a8a011c2fb8399111e11b442883f305d22cdc60083b700aa2a0431785ad0c92226c06085f917820f840d6844711662d3437186df0f42232412a891503fa1e6448d88ad07b610ea083c3b312e1030640c81ad102d015640c880d10361104023846d0bd200042218545111e21441d8843d087e196408e880f102a118c02a8049088e22cc1608337017620dc06040559032196441387ef0b2a1b3c207881711da24d4333819f0cfe15842b184870ab9011e40d84430882151421e843f103216bc5ce811d102a118c4068993146202b45c38aaf02c6204c54188a5100216b42388055035a2f045a6885d1136011c4078049003a204c0c988190cb207bc3ca81290fca0d3c0ba81070002187c19a8615088e24f445980bb066e20dc4b08339010a03f422a4047982220642d78b870bf21104221854504c62cdc46489150f3222b41f3843d13520b9422980471032196404485950d9e103c3c482e90afa254c0f886ad0f421e8c0b984f8808f207460085f9119224543cc88ad015207e441d86bf17460db424582530f7617941c1804685cb20642d78595081e2e1c4c989bf0db2011459b865b0f761e6424588ad17460f9c41d82e501a5098e30782c31009034e60080a880ab20642d78b9d170e2abc4c9811d146202b40b188a50b5a206c2208443003a204c1318b37101e2034231843d1352286c21282950cb61e644008649113610fc46f84710bf21514052847301a62d3422987bb128e122c6008ba307760f2c02a841081a711c440c811d101e206c21f843d0886204c23985af173a2e1c2fc8441003a098c59b8aaf132628c40568163114a16b42a288df014a2d3446489150f322004324889b14362a0c4d4880d137e01143dd848b17460f2c1f38bc11822034a14aca831026264c05686b5052a0112069c0d3103216bc5c38993008a0d02239c01d0252000430f8945127a02ea238c81b088611042a2880d102e1e9430c88b288df203c0f78099013620dc07e85df0e810d06172834088c722f440542e5903216bc5c3855105ca0f1a1a0c993180210440fc883b10be2e8c1b6848b06360ecc2f283a10a820e0a10ccc110d8d04763d3880d0992206c08e888f088221444bd846c823b206c08e870b0e12233a08ec8bd1016205440981e91036007440c811d035a205c5e0880d031621bc05f8c01103a196436785af0b2a13243d3840f170e2abc4c988b30f3602e415485690c3e04a42e28137087e233c251843304322d3440b85f91326058c4008677166e22942d688c9122a14941f08a830a9a2a64535872d11f21eec24587e9115a02a441d8b9d1745086610c8405045e143c1da824d07de1854483834106960cfa15bcbc1169a205c2fc899302c6200433b8b37114a16b446489150a4a0f843f587e112360a8435a87bb09161fa445680a910762e745d14147828e21c208ec81b101a04743dc846c823b206c08e870b0e12233a08ec8bd1782206440d8659101a022405f86cf0b5e13241ff87a7081e2e1c55789930ef61e3c3c18463102e17e450d811d1032203440d84c90f4e1dec50d8463102e17e45a6878f166e1e0c45e8bc1017e300404485af07fe26a45c38aaf1326058c3f587e50fc2246c4ae88a5100216b433b88c9122a14941f082a10d6a1eec24587e9115a104441d8b9d174504762e2811d026e0adc4df89bd08ea11cc23582550dc6114c39f887088db223c4674187830e206215bcc01169a058c4008677166e22942d688c9122a14941f089a905421ad43dd848b0fd2)) (q (ReplayFast.packedGroup 6 0x5c1a8828f0882110c2a288b3055215a442d401780ea206c00e8015102a06b45a68b37155e264c0b185c5114a16b446481190bf2200433b8a1b0cb2015400d805700e22e744d4880d017e300426487a7000616540238371042a2f041c683911026064c0f38a83014a01d440d801d002a20540d68b4d166e2abc4c981630b8a22942d688c9023217e4400867714362034044865900aa006c02b8071173a26a405f8c0109920ffc3d380030b2a2f041c683911026079c38682cf059a221400b861f0d86233c24184a30a0a230404181f10f761ad415089bf137a114c235873f10e21fac0ae40a588be1fc421f84410886151445982a90d8621441e8807b0106120c2518907052207c428285a70d621eec14988f88107212406c86af0746031a03aca6b103606b45a68b37155e015c40680711352264c0b182a70b5a232408c85f9037a0edc33b86cf081e01545ce80bf1802000c024859517822a0c409822d032201bc4ae872d11f21eec0f88c211846138c3b18765025610fc34e84e080e310f440d4021950608b40c8803514d621fc3dd400380aa046402b8049101a206c00e804700360dc410a8815002a2f041c683910bf2204c0c98b3703ce2a0c557899302c60d541a9834f02d610f45a689a90006206c383880d0f4e1124459844110a1000e51880ad1822229440085ad0cee2324001870712561e2429f854312aa2144055833700ee04042f4832706721c8c27d4003943610940018047102a015440d843d0cde1f94383811900ae01243e681eb0a7e150c21f8443119e111c42883b10bd20b0434089230489000e0108b9d00060a543dd4003971230045a68b37132625ac24583cf041e0f8445681f91746000c18f80751842308c424854b01ba1d9408480190c120e8441d85d700e101d645681f90d7e264c1fe8383060a0dac129836f184a1ecc41d8baf02f201d41d04003980222b40fc8b89169a0dc410a8b3713260f4403d80830006006407083a10bae084436483fd0f66308c1ec8765125a1b1a041cb891326088c2a582f105da0ff406f817f118901c63d986c902e20f6202bc81b087a202a029c99302c6257445285ad0c3a20043248b8915061eec24583cf006a05f410783e1021222b431180a900322314108403597122e7448a836907c2122c0be820f1746212445682ad02390086409806f00a61c5200dc81b178204642fc8813166e2a0c557899302c620745ff81fb0dee006c40680bf0f1228c442c80ad169a229440086770b5a23246088021171222f424487db03b626a40af80450f762e740f84021903a1bdc3c48859169a2cdc557899302c602fc51880ad114a16b446485f9122a200433b81fb17fe05f43dd8a1b084a1ad400c8021019214941f0814b115a2e743cc401b903a1bdc40a881b003a005408c881300aa079c02387e50cde0d541a2892b0a7e150c42882f310f20b04372880b0092203405f878901da02ac459863700ee00d400085e9066e177c39e896101fa11bc1f780bb08aa1bf200ac8151026206c00e819300aa011c21f84e911be048409188a7002a02945a64015955e264c0b18813102a015440d801d032610fc50d826110022cdc45285ad0c92005402b84e90242011c09183f107ea0df41bd833d039a2e746088215023217e4541810b009201c40338bc114d61cb400d89931026205402a881b003a064c21f8a1b04c22a0c023801509d2048402b8123067a0fc40858a6b0e5a04645e08071155e058c45285ad166e232440086491072229c46f8b9d1822085440685950bf207ec05f8789091a0cb41dc84b906320b5c51881350f460ed421284ed0f7e0d643dd896b0f3222b41f3869706da094c2f28383077a20ec5d1848b1712091c32188a08037300400d807d07de2e2432c88bd048e138405d808305820af419082510ad221e200dc01b03ca152c0ff410b917a202a03ec8c9180224541b483e100fa23e454b8a99021606442c2863310921e6434b88ad028d01f6600865b075a1eec6108c2309161d9417c820f174618cc20e4057802a203408c85f91026206c00e8b3700aa2abc4c98163103a2ffc0fd80bf0f1228c405688a5100216b4324843f11be182c50d8b4d084a304403e8bc1117a26a414a805680fb22f44054057973a0eb200ac80d0232206c00e8813102a01540f380470e0e19bc076824d06e20954024843f09d2237c09081230556204c40d801d008e093440a8055087e13a4091812107e2304408c8255178220344178b4d166e2abc4c981631436098445285ad119217e4400867701da19bc3f287070b2a064c0f38a830ad2188430f88db025224ac5c48c01122a005430f8449119d00565188425087a1b0c46789a9173a120c219829506ba03fc3dd83e10916083c5d188ad03f21afc02b807100ce00540da82d50c961614424852f0285015e40a881309d2048c09083f1032607340fa804906e2079c3158891043a1bc410d8243066a1a6c0418073048a06d415e826b00ae0c840b0807d0f850aae4598879127a01dc49283370dca02ec062803911ae224422a807b0109004e0f3812101fa0174009414393260d9c1c185d707aa0e846128179028509d648381890449095640d843d10150936406881b003a204c40a8055103a1e24495853f0a86214403b87ce8233206c40b86190dc217ac40689410231) (q (ReplayFast.packedGroup 6 0x22cc4064041902a10f43408040802f206c001880d111e233a00ac815033a02640e3400b8036205401d880f1462206c00184410fde2abc37b80e7101a286c14f8595111e005c44a832d10a221cc59b85e9077e20fc2e18b8900a2127c0af8c1117821e9440b85f91326058c056849900160edc5a686770f461e2437b81fb03de01dc43c85df0dca1b7c07f89a90e8a00543a887230b5a14c45ff88c9126e0fb2028c81b00061104406829f112a1e243be4045912211541f888a28077206c01d870b0e12233a01dc00310361e9c220880d111e13244288772806b2d341d64023902e1b841ee4021887a202a00dc81b087a202a00ac16312ba126450d833a80271bd424d4003902a204c02a81e70006206c00e860f002a20343c78441002e207433c80ef031610fc081818500ee0b0440b83370656018401c80c50306004c00cc4550109005e22085c70425005606d880a800701544098047155e20544c98163166e206c00e8193023217e400a8bc10036203402b8003002e28c40568c11114a20042d6864900320a2c1a684c3173a2d3446480210046300450d8425006a005c518899300320464023881500ae206c00e80231436109460080551026064c00a801b0e1e0a2c1a68021155e058c05688a50b5a2cdc2618b4d11922e7440086491822000c4068bc1071a0e442fc81e7117a26a421f82950f7607c406c809f010500d65c48175122a0f841c78044804700642618b4d1326005c51880ad101a2cdc5578a1b084a008c1c787ba80472abc4c98163002e28c405688a50b5a2cdc40d801d008e005400c84c3169a232408c85f9102a20342ca828b00aa0a3441b80570092204c0c9835100360d34010803b05b6162c22a83f110c60ed425c84cd00462e2448a8b9d1002192450d842502ea30440018bc102e610f44d4402388820bca010c81303ce01bc42a809b0cf2185200cc81b00321c2c38488ce8033206c40687c7003210f44d44019955e2cdc08c85f91782006c40680031326005c51880ad00ae30440b18801114a16b432480231802008450d8425169a232400c8035021e04440af8b89122a0a54029404597121eec01a848b021e04241078ba30c1222b408e40358a5e09fc01a4019955e264c0b18017146202b445285ad166e2d34464881b003a046400a801b101a015c01180211436109460088010c922054608800317820e341c885f9150616bc45e89a9052a2e743dd835912d607c41f08799184216dc2a588ad01ba006406080d28043203440d80210e0a1f1c336870b119d00865a6802080472abc4c98163002e28c40568801166e22942d68649102a011c40d801d023230440018055101a006c1b8801517820e341c885f91026064c54186f70f8e2d344648023008a008c557899302c6005c51880ad114a16b459b881b002a203437b87c7169a23244008649102a011c00e811900ae3044001801b06e22f041c683910bf2204c0c98a830b5e22f44d48b9d06b2014418f82d71436117c212837b052a037c3dd896b0f3222b41f380d310762e8c134830508ee29ac04e4051955e264c0b18017146202b445285ad166e206c40686f70f8e2d3446485af023217e440086490036015c45e8b9d06b226a42ca8c1100062f045418a1b084a0a543dd896b0f3222b41f380d310762e8c134830508820bcc06884cd0ad212e41da84530e8626fc0bd40459712245401d82d71436117c2128b9d06f60da40bf86b50f76122c1078ba3115a0f9c06983cd10760c1453580e280770154409881503ce206c00e8193023200541c8838d101a015c02480170dee00ec00d829f00a215a411989251166133419b8873002621e422a809b0089014614f880d0f121654023881b00aa092c1da84b9088213344aa885110e60cdc37e8878808b0b0437280ba8077204c1f7807501f6258c0bb816702c20cdc1dc40239036203437b87c7169a0086409819101ae0ab4557899302c6005c51880ad114a16b459b88c91002192408c8c11000620345e085f9150622f44d48045173a1eec1ac896b0f3222b41f380d310762e8c13483050e6e29ac04e40179822205402a881b003a046400d805700e22e744d4880d017e300426483ff0f4e000c2ca8047002a2f041c683910bf22cdc557899302c6005c5c4802306a20a3414584c3106e17145a688a5100216b433b88c9004200ec4c981630b8a22942d687a71506204c46b82a90f7a0e1402c8263038223e4535872c80770f4421f84410886151445988510456128c01d81d8805315a43de4023802e2e2440a80551036007408c801b00ae01c45ce89a9101a02fc60084c907fe1e9c0018595002a2f041c683910bf2204c0c98b3703ce2a0c0238aaf1326058c028843f0882110c21389550a8a1c1446b878d0f0622cc5a685690d86214424184a31182286c2e28505114a20042d68677119224541b483e100460d2c03a824b076a1cfc32386090a021e6415b85e7115a04f40ae80a90d620a4c21c4023845601241b8821508be0f4403d87f1086e0fbc27e8023049608742708029122101d640983ef01f6028c0d940599326058c2e28801114a16b43248a1b0f4e235c18f82a9070a037c457826280a301c402a811900ae012440d801d008e006c1b8881300de10fc270805900a20a6a00bc80d103602fc26487a70036007400a804700ea) (ReplayFast.packedGroup 6 0x15c1518b9d009e1024358889b0f32011c33483e1115a1eec05040578dee238c0d840478dee204422485d90a861dfa021c8130326000c40d8043024a09da021c80f1026010c0f485eb103a00cc0c9888b119a206c4068443094621cc33385670f5e2044001856b0b2a13243c486f70546011a021c81b087a202a01ec80f00060b4c168870d0fde250c3c88043032a0a5c1f486f5066e078a01dc81d103600ec4098811101a223c3c488170dc217ac30c87a50266014437b84410c621c741d8829e8077000c01d830b0f9e206a01dc81700061e94406881d0f1200cc408856b0b2a064c445881b0dc217ac37b805b0c320a7c08f815b10620894204803d102200ec46a403d86b602e409886730079015640b85eb01e2046c41240478dc217ac40885e10e961d540a88131044a19cc204803d927e0a22017c811000600bc1c9801d103500be408802f003a206a017c003007a049440787a7000600f41438125101e00cc408880d0ad61654282812f025a0fc402a82c906e2025410a8317008e000c01e8287024a203c0198811101a15ac2ca85051036110c097812d07e201541648371012a103c38185a511de22c4425842905120804017816f0bd208940a488b6808f204c392831303ee08fc02383a4807b000c02a82c900660dc404a8317103600f411a823b0472015c40b82eb07a217ac32687a5102609dc173802d101e129c18140558006015411a803300b2206c221881d101a1c944098003050e20443ed840f06160d8c37b836505fe251c10b805c80ab015440e800300b22034392881303d22044207859505be06543ed80330ad60a241438125101e141440d8659102e17ac37087af04ce100c2c4849512de222c0a4848480bb25340b24059903a206c40687250f9e204a02bc81b1022103c0018569047608e41df82eb0c9a204c221844f119e0c043ee80b480ab22f4405403d8006085438c40338066204400e881a8067206400183930066049402b8813007a081c40e8725101900f602b881300aa00cc0f78003024a0e4c4088819081e205c2f5880d0b2a1c9440e82c90f4a206c36786590dc200b44748635033e00f40ca86ec80af064c02a803303de000c09283930dda206a019c80f1022203440d80591022203c02e8003101a1654264881900aa015c20b881b0cb20ac440e82c90726019c1bc80950f9a0c5c60088bd13522f044c9816314d6024408a8717037a0ffc5178a1b084a1a8429b83470bf2103c0f48033089e206a019c06f060e2e7460880610806061c3208589091e085c22b88e50b4e00cc4198aae80df1f3c40d40679022203440c881b0112196440784c90b2a1e9c20780030a9206e415786ad0f061dac09b82e1080a053c20980a7070d00ce59b8b4d1326109440c85af170e29ac40887bf0cc6226c1f0863d0f321eec1e088ad0916175c0fc8ba30d92217c41d83c50f661b1c1ce803304a50186407880d0992165400182350f4e08bc233838500961dac38282e10582006a02ec81b101a13242ca84d10f0604da02cc8130f7211b202bc819035a205a02ac8bd1015014e1b9839d04a6179410c839680131f8c0044041902216e4286804080a3207437b8811091a18fc388862908121bca023c81d000606740cd84010f4e0654164804d096a20442078003103a0c5c253820b067e02dc101857b03e5010639882250812192a01dc003072a236a00bc80f0896005c278403992b6137a019c3970bc9000e001881080571d1c3a280ff0bbd006e484827280331a8423e4017901e1e9c0d740158f32083c2d783ea8007000c222881a8017084441d80e30bad000e40a80470006206c00d87ef003a00ec40781ef001620741b88017066e1e94195881700a20004336861f0bd200541468079106e177c030842b01fe21e400c83510c2610fc160881d101e00e41a480850056115421b805d05c5006600d88150076203c0f7801706560cdc0288001008e206c00e8015051a20dc030800300f2187c33687a5102e21e4160843f04ee00e400c8348802b011c40d801b00061fbc00e803b0016005c02880010cda187c50d880d11a220fc2f488150f4a205c5e085f9169a0cac3d187a1103a0dc4600899302c628c40568499101e07bc2208aaf002a0e441c6887905821b944d48041024e01dc0e28837044e1e3401c83490f6202ec0198b37173a03640398a810b3e222434f85ad0cee1a0449d88c9171207f4296891512360da449b84eb07c21eec182848b041e30441fe40418cda187c40a8879058209c4372838d0722234441f85e90f4a205c1958337103a0dc410a880f03de177c030842b01fe184c21f81cb00720d243d880810056021403980d5044608dc34f80870d020a7414d824100661f0a00ac0471036006c00187ef003a00ec005801700a20004336861f101a286c468883f0bd220543d28817178217e45a687a30f4220741b882151802264c0b18a31015a12644078441155e21e416086e5135200540938121024601dc41b822701360bac3c6806701762cdc02087b1173a2a042cf888900e600cc2d686770d3e0a6446486bd0d7614bc424891b126e13ac3dd85d718220d9a00ac66d0c3e21e416086e50bd21e9440b832b066e205440781ef003a018400a843f04ee0cd401c801983360062028c81b0006203444788ce802f206c00b87090c3e)))) (q (q (ReplayFast.packedGroup 6 0x20ec3d9839d063617941e98c2118460be4016880b011e07a441088410162063201dcb4d0cee226c3dd848b0fd22e8c45683e710760ef435f803b03f61f6c37b838b10d60c6c2f283d307020f1436485d7007e29ac295403f8e6e2a5c54c875f0b0a0434067403b800e28bc40c80410b5e2e1c01e881f07262abc5e08c01007e1ecc1e2839d0d920c6c2eb85e507a629ac00940318dc208d418b8869103219640df81e503221d7c1d7818d0d56085c368837f07f61472016cc2118461d8c3b287610eba203c26482fb07be232c2fe85b5098100ae40c8659058d006600c8819103a1f6c246878900da001c407808d1036022419984c90cb2129c1b187a70dee00ec2e786290ea21d3c20583110afa10340234019800a00b440c85af17822e742fc8b87007a2cdc5a68007101e0ffc40d84c9103e1e9c02b89a90ba229ac5578a2f1436010400c87bb09162e8c41d84b30e2e16b446489150f3222b4347867711360f9c40584a70fde0e4c6088031077a2a0435f86d703d2166c015838b063617941e987b3180212343c485ab11fa24ba018cb9d0bee001c40783ff103216bc5c3803d103e0e4c5578bc1145e30441de86bf1436010429587370bae1b241e2803f070207ec01840578fde196440785a90dca03344b2402d903200460038181101e1eb440d80890666132440d86e10cb2001c40787ef005a129c01d80110e4e16240db82a4800b203401e881f00b2205c003880f0f5a206c30c84c91026064c3708819072617ac36d805b0e9a0014099880b009613fc0f68461011e20843bc893303be0bfc1868285103a21341d781bb09b1001640b8007085a204c0c986e11032196440785eb070e100c1bf86a30b120fec02b80730fc21fac0f4806310da12041f2850b0096145428888f7081600140a285fc80b3001c407881b102e1ee4011882b1129015640b8007101e008c02a4057902e203c40583df0d2a04143fb4055800e05b4405808f101e129c3d7802d0fde207424680590fb6156c37b830107ee11fc112841b080e142445d87fd09ba072a00bc81d091a1e2431686f7000e203c26483931036009c00b82eb1016023c05e4027804e0b2c32b403d9036183c01e880c805f205c3d7881f03260e4c18b82c9042a0d6c3f885eb005d014e40c881f06e208541648317056a0e4c097812d07e201a42c184e5053a22d407587f110c1003e21a800e807b207c01e88190ad6001c40784c90f1e208a01ec80d007a17fa023c11709e500f640f82c910361b2c1c98007101e014c32c8559012e0b84405877903d2203402384dd025e04b412b883903aa1e3c01e872909ae1f4c4754053901a204c40d82c3111e233a028c8db0d19013e55788f90041012640784c90f4e0f0a023c1e903261de445482870f81010e40f819305921c0c1ad828d0516069448740419132245a01fcc0100a500f616e880c8077203c2ce84b08067202c372880f02ae105420f84310d661ae4256850b089e12943fb402b9016023c4a58c21184616dc2a582f705ea0be401f890511ee0af415f81a10f3e0742010c5d1145e203c4068a1b07fe245c23240139842308c17b876301e9000e4ad818f13510006001881100020e4c00e881a80030004408801d1035000600180130042074c40780011022206c3dc880d111e233a010c81b0006004c164802111d200040198371012a2044001880d0ad6165440b86e10bd61e940998441005600ec0ca803d0ed201542a2403d8bd6000c16483170e8e0e24020839f02aa1c7c1e8403b902e000c26183a48057205c2f58003072a110c2ee40218002206c40b880f004611042a289008003000400980331026000c0c98125040e205c0b584c307490006409880f00662044001880d0ad6165400982c9062e008411a84c90a0a1e9c015881b03260dc404a8215007604bc0968307114e20e4224816b0002204440685950f12015c2048046800324c415d833f01e609d407b822d04420fbc46782790002087a01dc7cf10350086019881b101e0084009402f902e0b241b883a50ce6210c3f640218006064c1648371004100ae405843d1035008640b87af0bd6008c04a821500060c5c30c80cb10861fb2009c0331022000c40e881b0076008416882d300561104017809b101a16542b58051024a0cc40f780490f1215d401e802b0fde00843868003103a00ec017805103de15d444f880d024a1e240248033102215ac2ca82d305a208d423d8013076a218c4a1403d895e010c3f7870d0006227c408880d0b2a0a7c027888f04020b142f4803c80a32044015881b103a01744074013901a131440882c5002609b2017c81b087a202a015c0031026206c010830b0f9d0086019803b0042206c408802f08821fbc0018235103a1bdc015881d1036204402e802e8057203c092833103de0c3c257880d053e0c742ca856b111e2254439804310a217a432280510e3a00aa02ec08d0f72233a02cc75509350086010881a805f000c40d8813032600bc0928276809f219c112876f0f6d010e40683c90e5500be0218b4d0066204c0c9888b1506264c0b18a6b037a024408a87170e5a069c1d3834710ba2f040178b89007617e45358a8313260454396816301221c5c0d383a7103a203c408823d166e232448a880d0b2a30440018235103607ec5ff80330dee1e9c47187890992) (ReplayFast.packedGroup 6 0x75c1118231040900365a687bb182207c2002c003001e0ad440e8215000e203c005880d09921e9c00c881b002e00845578a2f14360b641ff869309be11a42d68801166e19242fc8c0115062f045ce8c110026001440d800d0f8e11342a24005969a2324008801f055a06441ac83e114d60012008caaf145e286c16c880f101a0ffc34984df08d216b44008649180220745e0854b00220eb2009c81f0016204c40e800f18222e7400182b5042a001c407880d09921e9c00c881b002e00845578a2f14360b641ff869309be11a42d68801166e19242fc8c011782202c4d4894b011e022c3bc80150a96006c01a4005966e2d344648c11180220745e0872d11f201f43dd83ad171225ac002804104d2004c2eb4021905a00a44b6401b802e1e9c264881d06e2085430c8325110a1ef402f8455108d0066557800b000e28bc4078003001e204c50d82d9101a0ffc34984df08d216b4400881b102e2d2c22d86db0046016c40589a900960f5c04781e9002a24cc0cc8b9d0bd6206c37086190f4e132440f881d06e208546008bc1002e1f1c44287bd166e151403d87bb0ce223ec23c8c1103e1002e0038003101a203c3d3800a802f183c3974011945e203c4068a1b07fe010435a400f800e203c40688191036003c3ed84c90f1200aa007c80d117a0044003800f155e26a400a4011973a20640078b870006001c6008aaf035a205c5a685f9117a16bc5e0880f1352257c2e88039100211a433b85ad113618f41f08799115a02a441d8ba309161eec0088b36802b2a0c4098a2f101a286c01089170f7d003e007880c800b3044600881d17822e8c34488ad000a1042008c81b0c1e1cba007c007101e1ee440d888f119d002e40d888f088221442e588cf103500160fc883b0d7e2ebc5d882ad06da1b04089825280072abc40f8bc11036001c517880f072600f459b868f00061c3416482d105a620745ff8587182207ec00282b50016204c54181930022203450d880b134e0ffc2b585d10072245c01084690d6a14dc324830906160bf43908789009216342778a6b026a02cc12582490a56085c1b186270fb61d4c5c4875f173a05d432d87370db618241f08799020e0a0434b88ad174607e4007400b800a207c001803d0016203417e830b000e203c3d384a7056a0b441698587059220741c984c90f12009c2c082eb07e2024c0e481cf00e622fc0f681a308a20e6c3f8821706c20d8a008c39307520832005c81f00060b2440e8007101e030c40b4005903e000c16882d30b0e0b2440e870d0726206c003880f10321f6c002881303262034246800b09920c2c17e878906c6163409a832909de085c20683e30cb20532005c007103e000c407880d0e1a0b2440e881b102e13243c484be800b203440c881f00060b441648007101e00143d3830b002d001640f80030592206402a881a8007203440d844f155e00140038a2f103e00f400188130726064c1ad80190036269c01c85d108d216b459b881b004a20740168b4d11921fc440786f711c607ec5ff868f0c9217e45ce8c11150615ac1ff8bc114d6286c48b86b50f7625ac1e7801507c222b434b81f907160c6c2f283d30f66002c40e86f70f12203c3d384c910161bac372865901121f6c3da803300220ca2005cb8909162e8c005402d8dee1e24407861911a5009611a881f0726064c1ad837b056a0c5c10a82b9062a23fc074883904fa04b40f081ce803708d40c982b50726001c407808f011607a4410871b0ef222a40ee896309ba20d41048251049e00dc2f740198006207c1c9819306b61fc440d8007101e205c00c881d0c3200ba00cc007101e205c3d785eb0dc2008c0c9839304ce233425188730fda1a6c0a9813b08320504405808f03d220843bc84230ffa04bc1bb401183da22a2002c81f0006001c4078393000a064c021835b103a06940d580c3039e205c097812d046a0fc4032883504121bea002c5f7000e203c1ff803d166e1a3c5578bc115021d5c4d48039009e29ac2cf85ad0c92187400285f9002220745ff81fb00320044392881c80332e2432d80190dee1e24003880f099212fc40d4019969a1eec24583cf041e0f8445686990bee207c1c98aaf000e28bc60881f90716286c18d89170bca14ac1e9873705dd004601e8003000a08d4003880f0f4e13243ab880b011e129c15a881f07260c5c10a837105720c5447f80250736006c0018007101e1d5c40f83931016023c01e8005046a0c5c15a821511fe0c540088019074a0a2c14688350099006e029830f065e099400c807f0b1a056425c893080330dc410a8317046a066c0ce82eb07e2011437d825d04be096c49885f10386006a002c81b000e203c0118817105615144804003901a000c40e878910321f6c003880f0992206c0154003807a2cdc003880f07fe0064557881f103200141c98a1b05b220f451780410d6a2e1c26f84691506119429b865b046a1e9c5ce831710d217e42d7868f1782304401d8c11103e001c40780050f4e00f400c8813173a206440d80890992064c54183ff0cb216bc5c38b370d1e0e4c5578bc1145e17ac50d804100061ad423284df08d214dc324865b11361e644568a6b0a5600c41f38737020e2e8c41d83bd0d7e00b43ed8789005500b66008b9d103e064c40783ff166e0e4c5578bc1103614ac39b81071746)) (q (ReplayFast.packedGroup 4 0x106409c40099036000c0028007101e203437c87a70e0e1324224801111660e4c11a800f0f9a07ac2a1800d0006206c00787cd0e0e07ac2a18011002620744068007101e1e9c45982c9000a08d4248878d0f061f9426482a908921be415a81f70c9e216c27b894b032e002400a400d801a1f9440d866f101e13243d387070dca23641a18559076217a4250867d0d4e10540d4400d9016003436b40158622148a007c01100262074001870710362034003880f0f4e22cc1648005046a1f9426482a90df2206415a80ed07a2216c1ba839b031208b44a582830f02055c13a8893001d0016008881b000e203c40684c90006205c45c866f000a1b8409f84a880272034003880f000609ec3e587a70e0e206c26487890efe19ec2a1853a8023007440d400f88ba0fe2006c8190f9a1b3c265802b015e02c418e8248800b11241ca84430401000e00184451035000e0018007101e001405f880c800b22f4002400b903a0dc442384db1121001640f8005071a0e44001800f056a207410a8007101e002c409880d09921e9c00c881b002e00845578a2f14360b641ff869309be11a42d68801166e19242fc8c011782202c4d4894b03d2022c00a8b9d0a961874006808f056a207410a84c90f4e005c01083710c32006c44287bd03960cfc03d884701d6) (q (ReplayFast.packedGroup 3 0xc40d844500022052001c81b0c362564009881d000e203c3d3800310361c1c40684c90552112437c80110fca002440987570a7203e42538857101620641bc82b501da00142b487f510a2136c114841b112222ec19180e506aa0fc402f81ce800b000c40687071036002440980f9103203b415a8007101e1d5c405808f0a72215c1bc87e504de0014009881d0f4e132415486f9002222cc11a82c904b20c5413a80e502d2108c1f8400980061f9440d866f000a004c40e8007101e1e9c383880d09920aa422486f9002200242b486210c3e21440948051045220641bc82b501da002c26d882d003e252c03587c30dca) (ReplayFast.packedGroup 0 0x1022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800000000000002800000000000040044020000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800000000000002800000000000040044020000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800000000000002800000000000040044020000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 77, 86, 90, 102, 155, 157, 215, 231, 235, 250] 0x400088000800000000000002800000000000040044020000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
