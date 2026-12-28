import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141df)) (.fork (leaf 0xf21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbfd782ee)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x85)) (.fork (leaf 0x1922a444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf55e3258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xea1cc2a853)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xced96242)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xde13c1780f)) (.fork (leaf 0x14224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe6dc638a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x118e2a26c)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 8 6 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc758723e)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44888d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xfcdf225c)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12789e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11361f26a)) (leaf 0x1ee37c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xd5da4346)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2644a893) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1328b4)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021f43685d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xeddd4254)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xb6d66234)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1398c2)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce39471863)) (.fork (leaf 0xf61b435863) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xc357f2fc)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x5b036)) (.fork (leaf 0x1962ac45883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12e82c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63cc59873)) (.fork (leaf 0xf21dc39837) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023fc4087f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x110619430)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c436831) (leaf 0x1408d0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1a22c448889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1318b2)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe9dcc252)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb2d5e2ba)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43582d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcad8e240)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12222408809)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xff5f73ec)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021e43a839) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x115623444)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2023c4778ed)) (.fork (leaf 0x1e61ec39833) (leaf 0x142854))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd9dac248)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1aa2d44a815) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc778bf)) (.fork (leaf 0x14624c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x124e42274)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11e80c)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x4f01e)) (.fork (leaf 0x19623445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf7de825a)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1d439855) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12681c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf61cc35863)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbe15c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1035ff3fc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe7dc838e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xb0d5a2b2)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11ae2e26e)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x120810)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11620c05803)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xfe5f525e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe35bf24e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3945a8a5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x114621440)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1e61dc39863) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xee1cc1b833)) (.fork (leaf 0x1aa2744c895) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x109e0c264)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x110a1f)) (.fork (leaf 0x20220438841) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12b826)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb8d6a236)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122e3e272)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11f80e)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x73066)) (.fork (leaf 0x19a2744688b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe05b9370)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x17a2d44e895)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11161b434)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239454869)) (.fork (leaf 0xf61dc3a873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1a625449883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x106605262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb4d62234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11ee36270)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21bc2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10813d) (leaf 0x121892)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x11018f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x130830)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe5dc4250)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11762726c)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4768e9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xdbdb024a)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xda1ac2684b)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023fc70881)) (.fork (leaf 0x15224444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12c8a8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126645274)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023846f8d9)) (.fork (leaf 0x1d21e434867) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc0d7a2f2)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x87)) (.fork (leaf 0x13623445883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x20238440861)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10de14426)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x122814)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a224447889) (leaf 0x154878))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x102dfe3fa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe75c738c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239c728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1378be)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc7d8830e)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744680d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12f82e)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe24e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f636c5d89b)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x113e2043e)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3946686d)) (.fork (leaf 0x1e61d439863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x124818)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10960b264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xee5d53a8)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb7d68236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x101163) (leaf 0x121e3c272)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc4581300)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x6a054)) (.fork (leaf 0x13a2444688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfadee25c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc2b837) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdfdb836e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x110e1a432)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021c434831) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x12e25449883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x105e04262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xeadce252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11a804)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ce38c63867)) (.fork (leaf 0xe21bc3584f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xcbd9031e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x15222414809)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x152874))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xffdf83ee)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x128820)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1368bc)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61cc31853) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x133836)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023fc7e881)) (.fork (leaf 0x18628c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbcd722e2)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x107169) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc2d7e23c)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x5702e)) (.fork (leaf 0x19623c45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf8dea25a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63cc71873)) (.fork (leaf 0xf21dc39867) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdedb624c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2023e440879)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10fe18268)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c436869) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee15c1b817)) (.fork (leaf 0x16228448889) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x103e003fe)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x112a23)) (.fork (leaf 0xf61ac2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1298a2)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xb1d5c2b6)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11be3026e)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xe21b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xc9d8c240)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x14620c11803)) (.fork (leaf 0x13e2444788b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xfedf63ea)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe3dc024e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x114e22442)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x114a27)) (.fork (leaf 0xf61cc29833) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x10a60d264)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14622c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb9d6c236)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13a844)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 7 3 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61ac3184b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc658523e)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x15a2744888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe0dba372)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13583a)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x107607262)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021f43a85d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xecdd2254)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb5d64234)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11fe38270)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11518f) (leaf 0x153876))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3945a875)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe65c5388)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6a8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x117e2826c)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63d479873)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x103145) (leaf 0xdc5b124a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x20238460881)) (.fork (leaf 0x15226444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf45e1258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11d88a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13b846)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x116a2b)) (.fork (leaf 0xf21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc05792f0)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7)) (.fork (leaf 0x11e23445883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf5de4258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63dc798b3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1438d6))) (.fork (.fork (leaf 0xae12423843) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xee1cc2b853)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xde1ac2782f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xcf597242)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xba1540e815)) (.fork (leaf 0x16224447889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe260)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe75c7250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63cc6d8d3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc758730c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x640a813024043084)) (.fork (leaf 0x19a2b44e88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xfcdf23e2)) (leaf 0x1a2334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe25bd24e)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x113e2026a)) (leaf 0x1ee37c6b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da394668ad)) (.fork (leaf 0xea1cc31833) (leaf 0x141852))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd65a5348)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2744a893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14b866))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xee5d5254)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11b806)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc3d802fe)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x5d03a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12e8ac)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc33837) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdfdb824c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x110e1a268)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021c434851) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x340580a012223846010) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x105603262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x102a03) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb355f2bc)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1388c0)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c63867)) (.fork (leaf 0xda1ac2682d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcb58f240)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1322240c809)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215422815) (leaf 0xffdf825e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13683c)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xe618c29833) (leaf 0x1428d4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12581a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x18624c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbc5712e0)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643274)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e639c728e3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x13c848))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11e88c)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5602c)) (.fork (leaf 0x15623c45883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf85e925a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ea1d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12689c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023c440871)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1348b8)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x108a0f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a224446889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x103e00260)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1f61ec3983b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x129822)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xb155b2b4)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x11b62f26e)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x120890)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12620c09803)) (.fork (leaf 0x10f18d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xfedf625e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe35bf37c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2ec568ab)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x114e2226a)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1121ef)) (.fork (leaf 0x1e61ec39863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd85a9248)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc1d833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x109e0c416)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb956b236)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12363f272)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61bc3584b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11f88e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x79072)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba24c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3544e895)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x111e1c436)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23b4728cd)) (.fork (leaf 0xee1d439863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xd4da2246)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x1a625c49883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x106e06262)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021f43d85d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12a8a4)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb5563234)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11f637270)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 31 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xcd593242)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13a2340e80d)) (.fork (leaf 0x11318f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1308b0)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe65c5250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xde1ac2784b)) (leaf 0x117197)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023fc60881)) (.fork (leaf 0x19224444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf3de0258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11d80a)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(bitC h 10 1 5 (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023846f8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc157b2f4)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x4e01c)) (.fork (leaf 0x15623445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xde1ac33863)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde19c2782f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x122894)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe7dc8250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11a62d26e)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc8589310)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12f8ae)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe2dbe37a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da394568a5)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11462126a)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0x124898)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10960b414)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x2022043e879) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xeedd63aa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xb8569236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639471863)) (.fork (leaf 0xf61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc4d82302)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x72064)) (.fork (leaf 0x15a2744688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfb5ef25c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1dc39857) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b924c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11161b268)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1d239464869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13e26c0f81b)) (.fork (leaf 0x13625449883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x105e04406)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d875) (leaf 0x14a864))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xeb5cf252)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4561234)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21bc3582f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x121812)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x19222424809)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1005f93f0)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x116e2626c)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61cc31833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1338b6)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023fc78881)) (.fork (leaf 0x13224444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbd5732e4)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc357f23c)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x5a034)) (.fork (leaf 0x15626c45883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf95eb25a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39857) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2023f44087d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x110619268)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c436851) (leaf 0x140850))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd1d9c336)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x4207c0e81b)) (.fork (leaf 0x1a228448889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x131832)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1181f7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe95cb252)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb255d2b8)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11c63126e)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1b43584d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xca58d240)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x18620c21803)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xff5f725e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x14685c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11562326a)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1161ef)) (.fork (leaf 0x1e61ec39853) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xd95ab248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba15426845)) (.fork (leaf 0x16a2744a815) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x10a60d418)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x18622c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xba56d236)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a8c4)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc6d8623e)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2744888d) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12781e)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1358ba)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd5da4246)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2644a893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xb6565234)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x139842)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xce595242)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x12223c46889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c145) (leaf 0xdc5b1360)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb215c2a853)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5)) (.fork (leaf 0x19226444809) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf4de2258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbf57723a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc6c18c82f889831d4c3eb44bf9ace35da1f9c3f317d512ee1f98be889730fcc5f344b387e62f92258c3f317c50dce1b98b02895f0dcc58044ad86e62bfa254c37315f9129e1b98afa870b0e1457a44a1870a2bca249c38515e112161c28aee88ef0e145764387870e2b5a23ac38715a911c61c38ad288df0e1c568446b870e2b3a234c00b158d119e1f28a6e88cb0f94536446187ca29aa22ec3e514d111561e28a4c87970f2c51e4453879628ea1e6c3cd145d0fae1e68a2c8713287c1f58389142111461f58a0c889f241429b444d920a14ca21cc9050a6109ee47f827a80ab240c02a441d921202541dd8110883710ec14982ec882f17e42fd8926882b245c37d884d1045104637d884d0e39103e19785650ebe1572202c11512110ffe5fe829517fd0fce5ef800117c10f9e0d0890c82cf240c0b28166807324240888039022d0f3e040807a8793242c32889930c9d0f1e5228a47071715bc4874097812e24421c3cacb06622b321c2cae915d60596486816512210dde56c895d15b50dce57b833915f1033e2d080cf1225042e55b8ab5151225645454109953e0424550400b80162ac454f8aa103fa002c1f183e51562042c52f8a6f1502002c1f283c51562042c5598a9715322a245458a7d14da0fcc52e41fd94e6255c53a410b95422a7c52a894b14ad002e1ff810b07ca29c41f18a63079e294c1e58a4303fa0ddc1c2838707160dcc0058d751ae6274a005c00b13c10dce1b989ee87170f1c4fc43878716281a1c2c387142d0dde1bb8a2683fb0f2451a410b87ca0f8c1e283cb079a2a145438a7314ea29bc52f8a6114aa295c5278a3d145e042c1c48385141e284450589ff03fa27f2085ca1f1432286c08583e687ff0f941f183c515362a745448a8b07e22a045378a6107e729345228945148d0fc65458a8914e6254c53a43eb87d627ec19089fc87d70e144ff43e78ba624221f2ca650666299a1f1c3c5079e29421e2c3e307ca0f141c483851442288c50d8a0f1422282c4ff81eb13f90f961e68a3087c70f2c51f43cf879e0f341e48a32879f0f2c52043cd9452000c51543cb946e0cbc51c43c986ee0f145124377870e0ddc50a438787160e1c502438b878e0e2c4fb43c7878e0f246b98d7113a10f2600589de878f0dcc4f643c586ee0e245094377870e0ddc501438787160e1c4fa438b87160f146b88d6f139d0f1600589dc87170dcc4f5438986ee0e145004377870e0ddc4f94387870e0e246b78d6d13990e2600589da870f0dcc4f4438586ee27c41c283871ad635a44e443878016275a1c2c37313c90dde1bb83851ada35ac4e54385801627621bbc9e706e7240c4f1400b91fe2752004c0091322002a1a6c009131e002a1a5c009131a002a1a4c0091316002a1a2c009130a002a003c00912da002a002c005126e001a19cc005126a001a199c0051266001a001c0051262001a000c001125e000a198c001125a000a197c0011256000a190c0011252000a18ec9051202248a17fc90311fe248217ec901120a247a17cc8ff12062472172c8f300150b8e43b800a85bf21d400542d590e2002a169c80700150b46402800a859f1c6c00342bb8e32001a154c717000d0a9e38a8006854b1c4c00342a38e1a001a150c6ef00050a7e3768002853b1b94005429b8dc6002a14cc6e100150a5e31c8006850718cc003426f8c62001a136c613000509ae308800284d3183c00142678b1a001a132c58b000d098e2c4800684c3161c003425f8b0a001a12ec583000d096e2bf8006849b156c00142418ab2000a11fc555000508de2a78006845f1534003422d8a96001a115c549000d08a62a38006844b1514003421f8a86001a109c541000d083e29f80068417143400142078a16000a0ffc507000507f6282800283d7140c00141e3800e140400241e1800e13fc00241cb800e13f400241c7800e13ec00241c5800e13e4002419d800e13dc0024195800613bc0004181800613b4000417f800613ac000417d89c200220bdc4df001105e626e800882ef136c004417589b200220b9c4b1001105c6257800882df12b4004416d88aa00220b5c4530011054e228800882a31134004414f879e00220a6c3cd0011052e1e5800882930f240044147878e00220a0c3c5001104fe1548004827b0a9c002413b854a0012092c2a30009048e1508004821b0a7c0024105853a0012081c29b0009040614c800481ff0a5c00240fd84da000207dc265000103d6131800881df098400440e384be002206fc25b0011036e0be8004818305ec00240ab82f20012054c1770009029e0ba8004814b05cc00240a382e20012050c16f0009027e0b68004813b05ac002409b8156001204cc0a9000901e6053800480ef02840024075813e0012039c09d000901c604d800480df0264002406d80f20002035c077000101a6039800080cf01c4000406580de0002031c06b00090186034800480bf019c002405d80ca001202dc0630009016602f800480830174002403980b60012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x18ee19c863a88af0cbc03d40f981f2241a017c321005d06960d2890c8557001415543f787ee24621a4c34908ad066e0cd890a832f065c48541998332242a30ac3310c2907c60f8891083e707cc48841ef83de24420fac1f5122119fe41189168cfb209448b464f8c9e242a324c64912151946328890a8c97192c485467b904e245a33cc34d11d519be35989128cdb19f4487466b903a245a089c11312110446088890888f711ec48d421d843a244a2f3c5e7121118ce197855c8bd717ac48445e18bc224222f4c5e91211179635a89128a4f179448444e58d5e244a238c6ab1225002600484e487f70fec2008924879b245c431858f0af500f601e8527121507f623881fd157e2b0455b8ab5021618cc0fe8abf02162ad455b8ac10bea24245508aa5151e0f3453980cf14e918ce483812712122a7c5528a8f079a118653985af14e907f6319846115422a7c0fe8461153e19b4319866b079a2a4453b845d0c020f1c22983eb0c361144504893b141519b62308a9f0c66241c5458a8f0cd60f320feca89151e07f41e6466b94e602dc53a41938326242a334c2bd05860be21c3c919094a24640b183868ccb032c06382f88cbf241c35e856d09cd196e486815d07cd19663e889b90fad1196213842511ce25f4232464d921a055c0d681a88c732424128804b0221130e00484c309c9045e08b89088c6f1ebc3d989268c37186c50e446188c22aa2304c6091a7518d63048d388c67118455543c7878e2922300c60114b118c6488809504a207b2181cc4f06063142317cc930f5a32521e0c2490782177c08945c78ff624222dbc2c5057e1f4a2c8c00505fd144e5e28249178511a65cc8b7716fd119616287d087eb058c1fa4455887a0fc20d3c1a712190fc62138979083d0f9625281ec87c7110c21442578a361cfa124c24907c6095c48643e38dae2422124c913049224421e2c1dd03b60be21bcc3790f5a24521c3c4470b210e16190851286ef243c34289a90d010dce30e867c86171d7c3ad82fc823724242028949023504261b283611249041e627830b18a103663ea89bd0fa1002e1bb862f06e60e141e58ae7070e119422a800b078a0f8c1f28ac7156a2b2453983f1020e29d45398ab7156a291452380d90b6e241a083ca4d14c2042453a8a73156e2ad452a8a57020e171c484410994de29745368a83152e0424556445588aa29f4234810b15251196234810b08ca2a5c557800b159118be5828b0e86ef2c8c590862f16220ddc589462f87962b8c25084af08eb2c1458643cb88ea18bc2308aaf0796119454c462f958a11845548a9f15422b0c55b895b156911861e58a9515260fc41e6c38914f10f2e1c4845514fd0e26230862f0c620f2c1e6861b071118c61e38a4a8c5f180452d461b921a286c0298a188c272f440038bd28c23302c0028c0c8c1f30641628c1a8c1b32e41de8cba8c17245c68688651a15182648b8d370b1e34d2303cd57069a3562233cd5f00123582232c4551506119c30083e314bd11562328607078e1152303c60114b90f1e522890f148e0f1c042890683db07b448846058c4a19f2300ca55012e295a0d1c7210fd6146439f41a1921a068404f81a28bff1fac291871f0e7d17ee14682bd04e117e6341890e8bc7189434145dd82ca025c0f645d7922e208c4da88248ba71dfc48a45c38cf6243a2e0c08d05fd16fe5c48b8b0d22243a0fbc1f7122116d62c7891688ff11fc48d45a186a6040c1ac459185260fba2c7c8bd121d163648485e504b6162e2f7831c8b1317044834587817202f417c458587c20f7c17c4583885a10c44924581877a0bda2bfc74b0ea20c7212dc9090bca096c2f0457d8f0224522bdc81f122d15e63028607124d15c6427884b1092213418e85ff0c02249a2b7ccf110a233ca2adc7b10f6a0c722acc7d9134a1f6a2abc2c508491556213897b0841154e32d865f124d1546486850d0886140417681a10202027c17f454f8e3e0bf22a6cd3d095634fa281c6c30d5900a64af81a4804b243401480250a060174286454b967e2d5208cc1191211140e014805d004a140a2a4c3d30876107a2a3c787122915161e98543887a107a281c90d12e2140a10cc2191225150668f83491a4114fe4b382188a6f2424122811a8a6b244c12184f88a67324c1b48c948a63046c484452f862211fa08ac909128e0452295cc6d18fd14a666183451989142e6a0850a8a230f4c23c450f93021202286c44305e10d2e1a58d4a8a170d2c6a4450990962124493450790862462282c701122d140e22182f28a03243422184e8869735141a58d4689ff24242f0899f0bc513ce279890689fb241c36185930b7513ee2cc85ba89f3244c0e98216835306a448644f790c6245a27ac26304de0c72279c5bb133e16e2278c9070d860aca10dc21b1225085e10b891288fb11f448d42b3920e1fac2cf85ba855b0acc15682f8810b02142b8891489df24340b1843d07cd0ad615c82b489db058c1f744eb86ce0d8c17f449586ca12541ab44e983462432150c2a105fa203c48b44e78b7e241a270c3d3093a11e2195c7a909c10ca6194832b05f113863d5831c89bf170c48342b5856a0be226ec11f02420bfa26dc911093e024c0f644d9893e11e226bc7550eb20bf2269c479099f0c9419182f8854f24543c082a70f05122e245867c8633)) (q (ReplayFast.packedGroup 6 0x2da45bf48098cba1922403c43d083d20162b587889007241c28f87410f7a08dc4cc85888fff158c31947f58af60a0c33d47f38dfe08b639f822d0e8d1fbe28f85ef0b111f9648485ed0aea179a3f0c9150dfe22ec2be47db8a46218c39f47d18aee18ca3e7c9070fe2148c3e447cd8bde13d23e4c9070ada1b242dd47c78886107a3e1c9150ad61b7a3dec237045a16f212fc66d04be17e23d9c9070bda159c27347af922e1dc43be47ad88f21e9e24f8910817f02ec05f82f88f47245c33e8771045208bc32441f183e2257c0f947a18ed2069a09cc62310b219aa09bc139026e24923cac47113561a421c2c51907091e461d980b50719099e31f863d05f9001e1328267000d1e3e28d83848f0f0ce42754785922a159445d86de8f0716ac48386bd0bda159c3f584e68e6319943984781922e22ec37f86aa8dbf245437f86de8eff241c2b485ed09cd1df648b867b0cfa1bec311831c855319f4154857a8eef1f7c3f485088eeb203440782fc8ee71bdc35641bd893e246a0dbc1b7037a13aa3b8c84d109e0c722aec5730ab91dbe1c589068edb0924121869083ef24440fa894d03ed00a6486802909d11da611e825312491d9601880bf005d1d8e34481d312211d7648d849f08f21d5e0ec81d705f11ae636986b90d211d460d681b109d51d0e0ae86828e6f0f741ed82f88e6706b40d882fe8e630ecc1c6472d8486089c11046e58b1e245a019c033005d16962d2863287470e8c3f98914858f0b1c16482f88dc3326c64e8533190e31c463b46df922a1f8c2be46d998ea322236bcc7519091b466298c668c5b0ffc61f461b985630fa307cc2b1889144e289860e8c272e3c5d14611971e2ea2305cb6516f518265b28b808a7b14f45aa446b88d62cc2303cb17166112c62358b2a890b2c5c595445388a6184c62a445387fe184462043ff87fe114c24284b117e90ffe1ff8c2c88a7181c22986e11775181e30086df1749180630086d91721180630086d716f9180630086d116cd180629e861b16ad14f6253860b1681129e23584a716590f3e197801306320f3a235c47708d62c6229dc3bd0ffd01ee19780b90102074403d4539900614f226ac86d0a75112e466862c84b323a429c416984b205a2206c44b0819073622581cc80af135402b438987121b921f5c389154a0fac3038abc88ef0e2423b8601154d15062a086088c1b1834304471d99de33f238dccef19f51c666768cfa8e2f3354670471599aa337a389ccab09711c466488ca08e1f323c650470d9922327a385cc8f193d1c266368c808df331bc63f46f59896317a378cc4d18c11bbe2568c3687e72ebc1f946ed97620fca375cb8717351ba65ae8b708017002c5a646e780162d2a372caa508ed0e26372838914f51b9653b8a9088cf353c23344af9a9a119a250cd4f1aa511d66a68d5283fb07f459a445183fa2cca005c1fd00162cda1e5c451163507f63728475095e12840fe83cb15c91b962288b1e8dc7114458e44679aa2119a1a5cd430695182669886088c6b34b431a45419a121502306cd070a8112ee68184ba897332dc25c44b3996a12ca294ccb30a52183465e45298a52331a309cc3d0c230ffc61444ad97f612b2254cbf90951124e5fb84928c1f2fcc24243ff8962183c3088bf107fe3002308c611181d183e3078c1c87e72f041f9446f977e11ba22ecbbd08b9144e5dc845289631b842588613176e144c5e346138c262f52370cba10dbf2e3436ccb790daf2d8c368cb530c372cf4305cb29094f11ac58a447795760faa235c6070c16129c23b8add157211aa305cb05160d181e551860194ee2a321e3ca0b078d12fe50483c688cf12fc23386071ab9119e2338d64897f12fc30086071ab518062338d628a83150468e860b1a2515062a08d26897712ec68d860b1a2112ee2a08d24897312e43068cc0897314a466544b38966183465f44b38a523322256c4ad09660ffc60444b38c22305a256c60f184912a625484ad07fe301a256c611182912a63078c228927124c25483ff180912a63088c128927183c6104485890a124c1ff8c028927184460844858c1e307a1f9c3f3090a144c5e744858c262f72237c4bb08de144c5e6446f8c262f6a22ec4b908ba144c5e5445d8c262f62229c4b308a6144c5e444538c262f5a228c451095a07f4570849288a32c1458543eb87d612a4242846f15bd0fae5828b08878f117430083c708a60fac228861a8c4f189c48743d987b2246440889168d9b34542228d1689a7246c24d84d28ac3246c24f84d282870cc40ae81428abb0cbc2b0855c8bf700042fd46c7865e02bc047807a8af30cbc049807a8ae3212442585790ae11b061978081062601ea35ac33102be050a359c2490db10c9e48d832709b11046002841089c3138448d46b18b62198c20746af86ba25241ab41198fa6268c3ed4115822a0462056c33301591206240891a88f311e448d44838906246a1f7c3ef12311a06340890e800f001c37346538ca6242a19dc33b12291ab600086f08d57208448b46a5908e2462351c84112311a4e002871c89c7211448c434d869a138a2ddc5bb120d16e62dc89068b7b16f448346918d62244a344c6ad122518ae0b289050c5509c600082708d0b0d1440446838662050a19ec33d12290cfe19f891486870d0c48a43d1868a0f421a0c3411229) (q (ReplayFast.packedGroup 6 0x16d626585b508fd09e628288ff04f1181e2898606928f1f9c2ca87d6928b0f541eb82f89287246c2c2847a927b088c2c1493b8ada24d249bc51f0e8924d637f88bb0f1124ce1e989188b470b143f187d881871f642ac821b0b46030c483483987aa20e2498cca7096524a64948916925f013c017492d8e6e20e2495c0d305f10a96152831c92531dc431186aa9247187430a49219232213438286a2923f246c264847e912f0edc1c644c18fce1302067c0c501920be205bc0b7019e241a1d1c3a30e2900c605880308a632414184892480a7014c48641179212045c49f853084f7141413d4529912e329429445b78fc616da48ec12b0bea24220f8c1f1122123ee48384e713261622441c8fb07812186010801f156e2ad4099812b120e2224484471d922e335c66c8ceb0e3a18341a588610a1618d444184ba91fb24043e987e711f90c26627830918a124166288307189d24063b0890092070364480c311122923f61888914915722ac2a7c7210a9d23ee028890c91f3246c23d8983090123de46a890c8997132c473891291eb04ec17f48f396fe2e4a440c90b0a4622021e6c90715160f32478c4bb102b225440a48a98b4622a2056c4dd015923be3b3876b05f923b6179897105e123ae48386c911c923a6064802e91cb241c3f585230b79238e3f387d280c32e243468b8a80bb017403080f888af024422b48e1815e02c417c48dd993633dc6538ce90966236e44a8cda91af025446348d588860f9a35fc6bf10be19e245ec8bd0ee1234e4b7833e87df246421e83ee91a3101c42889188b6316cc2d882fc919f04444a78112919b1fb43f1833e9197244c2d988b28c4f245c313866a918f0d644b88356918b24541a189430679140e48982670a0522ce0ca817f1166244a458c8b1122d230e48488bf812a0d62453c90d114e018e486804908860bc403185008edf1af42b685ba810b02143b748bd80060bfa459c6bb04ce1a22458c6ab134e19ea457c00306de0bfa356c7070d5922b648681a5127a069a455c59f11531fac3e948a780a215423b9c71f0ee5229612883e6914716ac48444f1920e148c27848a18576065a44fc09502251d1e0aa8682880b101403881108577189c48b40b7816e16bc484422d8e8e08b415d831c8b4f169c3e841d583aa244244ec91b03a6136244dc3bb012a0d4a2c5c5ed0b15210e09f82fe9023242c48b862510ce192a360c0930d810f36085847710862a7a077c9170dee0f3206fc0ef01be13a2389c90d02b206b40d246cd86720c7225fc9170d9a33ac38e888310210f2e25f8b27121a242c589861f07962cbc5a146e38d9a20421d1c3a30e2514a61d185288a2712fc37143ff904e144a1e3c4bf104e0f1c1ff8c448927209c2494601897e0f1c3008ba88953209c25446ef904e1bba228c4bf08a1226625f83ca88d70f1c25f846a83fb12fc0fe462d878e12fc413862c88a70f1c25f882708a6319a258c3c7097e12c2416c3c7097e18045d1453d897e0f1c29e44a7897e0f1c2534477897e0f1c23b410b897e0f1c08546e980161ba2306c6cd0c191506366854089771b3425d4717905a1c5a38ac82d0e2912ce1d184b289730e8c65684b8912f20b46684895905a334a449c1610d05016e0c9805b033122460b181f4911f11a45af8b688d1b1a3c346831c911b0ef43fd829306a5222e221841e810b02144874889956e17d455a4389922a31cc2998388910f244c442c2430439220e67b8cf90ade339467348818d92192a43fccf110ae33ca43ec3c7097e2c9c29e487b8866109243cc163034d21de61d8c5b18ba21d61818c4310e7309c617487198ae31641818c270c3521b61a586350a162182204c8510812246242ec3bd05d91b9e35d890e801712fc373886d164a219442e800a90db114400548658c3e2c42416cccd07b2333a25fcad9122e189c56d43c7878e20b44838525097d0e8e6588caf07461fdc48348619aaa119a42ec3cb03f9216648c829308760fba2b5c9150ad61ed42e9404380860094017485790b2215c18e485587360e8449243a5874a0e32429c7ed072a0462423c3bd0ff60d7209cc139122d211614583630d5d210e55b8127156921061ca838c8b53169c2d482fc809b0134018c031005d1df648b831d0efa1bec167874687170e2c2b683408fdf241c2f7851f0fde17ce4cc85bc8be317c42f989268fdf1fbc483483f922e243c0e281cb0c461df414b85f8907b1d143a38525032620ee4328916854b1d04152873e84df19b4137868090730a3c1384035806a00ba41bc24b121120d606082fe9047208c3a34833860a0bfa418c08f00f520be4898243042d1bce37986ac83872ce40e18b3a87d72c9c242438998ee321c64b410b8712042c1f5481f844e207c487482d897e00f41e348299672195c59d461f967206d459d457d99260dc464a455b9216187c32b865084c3324c2ad8c9483a3151c130857c839f073c0e882f8815b0224056482797da14145f743a3995e0e8c658482597121a345c54823932e1d12410c623109e19aa40fc625121504d62b282fc82672adc55a8133026a0bfa141c2830bf120766458c9a80fb01f422b481b857e1f1a40cc9130496085a40bc04f0ec913e612284f88457192c1158650902b336c409cce919ed0de61bc82fe9023183425d834b0c6a11d428584ae9017) (ReplayFast.packedGroup 6 0x22ec1b949db878a11e23f0c56d0fc127364e782fe86df324c1b78c9490e330ec6188c4310e125661998732915f324c64a857d115e0982309c9170dfa184a4abc99d0bd50876199831c807f08744894025804a00fa10ec22304760872316c62d0da116762ce85190b7518d62998c708bf7133c2fd450b8c6a142a4a3c7e70ea621f62ca87fb0fb11be63a987fb128d137e4ab84df0df10fce4ab84df07e51c7626f871c897f137c25f40b7939a02dc43e46e389be1b8a368c9570da10f1e4e680b712b20f1a300c0b7139a1802384c9570e1114ae4ab852a88d702dc235462d816e273431644b1816e12c2416c0b7139a20b229ec0b7139a14f2253c0b7094d042e05b810a8a9727342a546e9939a1ba2005c9cd00162d745b9434b89be0d2a285c4df0a1527664ab8c6893ab27345ad49d3939a2d624cac95718d525a63f885250b751f863f887e0807f00fc017447b9236120c4b4847a89eb164c2c585c4854f0a9c27a486d8112044a229c9cd12ae02dc61d845290af137c2a0886c8813102419988568ef3265448b80bd0172084410a89d51236134c47c883b09361b944e98479122a0c543f186ff0dbe151c3bc815f12191de642c868305761de24ebc9cd016e12c42a588650a791846308845c93ab109c21e890c86ab0ef43fd835493a7246c24d83111129036e09f80db05fd27461dc8008932b0f5c1ea858682ab05540a286828a9b129448844df8a9a2442234cb8508d106e627a8296836f06dc0dc8108852f139c4ca84de85070a5c14149cf840a244227ac66d09ea1a024e6cb4f03aa2d42447cb771706223a3a5cc4f0e9631424e5c8db19d127260f081c70ee2245a309c917109a19ea189c61307fd01ee049831300f5271e4898245019e085a4e1c59d0fd61c843ea494d8146036c0fb48b1922e2134458435b86b625341ae49c18ff61e7c2f049b9971208045c549b7922609140668216936b091411380b3098e08824d8c83b084525b624f863088ef0b143e34461816e242454f8889094d0f3605b8477079902de5398a7508c202dc484466796d62dfc4b641d583aa199c489452f893e14ba4d7c7e3061604624d3c6cb188d268e48a87f10ada174a4cdcb9f0d4e2e724ccc09306a5265e330866305f923ee26387b088ef11dc085888915411ec621984228d6b1cdc35a47298e521cac2dd44e38a0e26dc271412b823e04ac47d46cd86de1ec436643858b3a0e124c9c293094a226a4c8c0951255263e22e8b93174d25fe05582fe908b0c44422492b86a625fc1aa484589d621141ac808b05fd11be15d819288bb256422e43f392b21bac5c283f3172e1bbc5d586f508de14ac365870b188e0e8c62d871918d624ac37143ff92b20ffa4c6c95908dd1bb64ac86ec931725641f9462d92b218b2229c95908a5261e48a82ff09d609dc1a049858b2a1fac3ee49818c46162a4bec4a5011a0d5a366c6cd05fd027e04f809d033125e6065804b005d25de243848912590d36244834c9067244c2638832862b0c543b0891491eb0ef442388d111e925d61e9842480d701a403581ec92e7058c1fc497180d201b41a9495180a60f9a468c35d00ea0d4a40ac52312151be66178c4911a21bc463586f918f61c2c64583a319361c6449888150dc5234662488768d6f164c35e86b68c5f326c370862f19051026468840905fd1a36346890e9067244c4438951105d1de63bc89c5106525be59c865d16752096412890e92db2e545af860a8ef720ec33547798ef61de433548338ef61de42bd46538ff6194a083cc4f18a2041c41946538b520bf439087d88ca3194c4cb865092cf244412281f3014207b24b1c7170909258621d83f892bf15dc2f043ef9232058c1f741178112045a49fc2f7127e0bca2bfcc4f0afe31424aec919088e13b24adc09507660d4a4accbb504662eca0fec1fd164e2cba4abcc6518c60c543b089148b33166c1c2440f8b32103a4aac9170c4a1bfc4a9c66b0bfb27142bd45f78bee17f418e494f81fe040c1a0494b827e04941a04285850a09c2276c919093a13b2006c8e10019252648b86ab136619f2333c667121d24ee02883b705d924b60d981af124924ae63d8cf7191633a464d893111b514fe589860712162d0c5a2861f164a121210dc9130a7e086a471c30b11c513e627c89128daf325c64c862f19061b5a0e0c6f70fb506e60dc81c109d524a6489821912aa087240dc4cd10351bae3758b7717052256263858508f109762de825d0b75209e27284cb12351e861de828d06a51e1e2a886888e2f242454f846102151c06627874f18a1163e3d789170ee2163c4d488bb0cfe1054380831d0f0e0d0a38ac90d06ca0d843a887a0897312e438b449389721c5222ec45d092511462288b4683fb07f45a44717912a1c5a256c89519b912a62548827095a30e2367c4a918691b2e2548c32896732a425945af81a224aa2cbc0b70b2e24222d6c0b70b5e2422119c5ad121e1b3c11989068b5b242c365890e8aa302dc2d6890880c7018c2a845a3858e168a47fc1c5125120e600a892c815b008405648118fe224ea3d6c43310211d1e0a28746809b02c402646b99236199c3d645a58d72244a1fac6630aca1692019c2b900650f3e48c849d07e9003600683ce8f2b0af441c4031809600c22d3c76b0b4d15ce3ca89128abf198c2b9855f0b49)))) (q (q (ReplayFast.packedGroup 6 0x29f605f8397071929ee12884ee94f31fec2d5865894ef241c2b684f094eb05941f34a73922209445344a71823e27364328a08891b242402882511399100e246815908060fe2493ccff09751d3e3a78926937b06ec0d44621922e1884427867e90b3153c3ed42f38dca15ea086c0ff021a0bca12bc86304ad125e24b89249093246424d885884af26f43af830b0a9e095a20bc8491096105a537c49713a129b602980510bc10b3616688ec94d722ec5134a69922212740b181ec94cf12744b94891922212744484a658d76265c34444338fc6153c3ec43eb96d223cc46843e388660f8a08fc60707d626da08bc909023e045a531c0ff021a0bba530c0ff021a24fa4e6c9090776273252fc443083d29760248301860223b252dc3af0719268634489a10cdd1e1e10a8786833f2424332819e94b31af42cf868894af2e4c4c64a55920e147c2f785bc9447241c2cd8a2294a704bc17f4a45920e1fc45224a518a3e16f24ddc9bb1345293e62d8708949b131c48d4a4b907610cc524c6ff0e7d28ee119822714761672523c91303ba031410b4a458b3a0c2a521c2b713c1290608383330afd283e19a856a88cf30ec1818a0e86970d2c2334a3f8886243251ecb7f14122da251dc56d120d28e60ea847884df09bc48749dd8926321c38c89dc946f15a43b8422d863e08b251acb7708b9151e4c684a8845b0ecc45f41d183a208b42a34a338886243229ac9130b5e14d250ac85b109219ea31cc02d0c71225e05a8896900b1b3c62346c7942a15fa1a6c1d90d8d09be2b686bd04dd08c6118834c88af133c22b45fb8b0a17ea3d5c7ab100928c63ba877305f928be33288968967124c2594a2d907610cc0d145698ad21eac3c44a2b9382287a514c61d129122fe24f88be944f0bf43ba861d0af5289637288f8943b2444318c49f03ae18c230bc1d709c118560ec84e0895f185c30a447588ea12ba259c4b31439266624f8998942f033c50b45f7956e17dc55a4a23920e1fc428c876e94430abc44b4373921e198435e83729423042c24249ff98b627024ecc31f13b12216442891293cf2adc09b8ab493bb1b8c64b8a1119ed276624d847886d324d404b8369118d27561b48358932b309c30d46ed991a326a30dc60f13b230ec30d46b5819e161c48486f9120d076e0ed80130d6900360098015001912a637684a89317262c25446ef8dda1bba250c98b0ddd0d2e1a584a088eb0d2c23a4709932a1c224e9c99518f927064ca8c7a88a311444ea41fd83fa27524c6cbad131926de5a289d2895712ac48841b98372241a47ac7fb11e926d64e08908912b225448d476383aa1d8a063c0c7121116762ce890692db16b44ee496992da24424abc1d3136923fe4b489068a5f14bc48d4839839623fa3d0c011107102b63fd87a0803f007c0564235846608d23f0c7e112290a5e14b8906870b1c841c244e389c624623a3c3d70e8d1136029844c8873014c21c46358c6a0e2206dc09b01b50ffe4db83fe91932adc55a89e7026520b6365860b13fd1a162b886850a110a0648385710ee215a414b4271850209c20cfc91112120ecc04a819f0c721d5a0cfc909076624444848251012a067c4b645dd9232138c35288c90bb918ae41683fe84d309a4311862a90db242448e886c8d2707b403981f48ccf2ddc333460186561dc4349831c88bb180422e476f8ede241a36dc4d50db51636484858b12ae1632345cb89171616fc3454a1f8e16322c1d18c9b126228766718919122e335c2b7881294370cac40846098a96182250cc913048a074c10b49b796be20b237ec9130992074c4db46938e0a1bf43494939833224e40cb45e7812e179a1e5c3cb13a514fe29f89d293b331644ec4453921a2c9c30f8452940b2adc55a8a050265285e1258220942b0ce4083441d883a24224f3c0050bed066e0cd82bb0af5173e2e78908939b279c48448cf97122e2c100c2011399044612881108b9f025412888ce85a70b4c17285cf0a7508165c48b8b00c208141008590889f014c227422384460882509c1d30a5d284667484b311b508a611485ba94072c4c485890d164e187c5014a0f9886281a38bc717079a01345444a0d97562632505c4ad0e3928265a189d293330c944cc4a0798ae276220ec2510839281619c85f6882f105c3b84a0197262802501c4850a950bee039809b118d00ee01e803b0e7d0aae17d82aa9403310c5d3845d185d18c60ae863093ff184426f49f398b61c2c4ca83a318f61c6464589f293fb152c5b549fb8a96182a4fcc30d13ef13ac2e047b5989e3144380874d124d1b366498c950afa1ed436649f598ae276463b4305989e0c14628487190e227624f9c8dd0dc527b646d8d2b13d917061ae8359050e1702468cba708b9210e1ae88d1108527c6146835293df02544b349ed99d233dc25d885680ab014c02a49eb851a09c2063c0c701220442409c71911b6204c37149e98a3e1d02204ccf1081233ca36bc6250cf918d663c8c870dae18d464b4033809602c401945fb8bf60be24f3c095119d279635d890e87eb15dc1fa49e38606309a368c61b0da1273e46789088c0b243c45d86048e072e244e78b8a8de71c0c37949e1863e0e5c3c844d9863e1362345c68b124d174e37f85d293bf07540e9868893bb167c2ca84f9121108a611484e6833f067c08843738ada) (q (ReplayFast.packedGroup 6 0x16ac2b9499f8b5217f62a787d48a230c44275835e8573126c2884035857200d22dcc9070f9e1b242b6899f0b7111ee23d85fc95f30184488800313720bfa57bc17f0a9e1e3a1dac247087e0ed257ac6690f8d2796334841e928324340d38941035120a648981d513ca268210ec829043a070a0bdc1d3122105ce071817302f624924bfc28b06c60d5a0acc97f02b20bfa579c67b1076108a578c83b0aa9286e47786ac8593135c50d402585920092022c045023500c6164803089870efc2614aef93661d1221bc43708822492194c3e106512bb6372894895d7167c48385ab091a2442574c2bf0a91256e55283a112151b8e63b8c8d0e220e8c38c895b0dc501c603881f095cf14a445bc533192d1e3e31f878e9117242424f809504a21684089809905fd217e48582670c951b16161888a8cf31fc445b885f0d8a19e2567c43d07a6109a565c7b1154a242a44bc317112d0a9e48a89070b3e1f9c35e856d054e197a0d5c25100a206aa43cc563052d125e486843d10f10ec61d88008891f123c24b4abd893e1702540c1d703b219a253ec691121a092402883e692cb148c36185c4843308cc35e821888a3114459c81fd11322c4c588896516750356483859701a9294e2318ace935b26b448646af8a9e1aba157c2af14f917d62fa8a52944f2a04486483d944e245a22ec53d08b9208e411883c8a7b14f455e4aad838a2ab251dc7e314752a9e48d8317098a11e253dca7b12192966553890c81b7036c48646ad901a1ab24b9c44712e526f64de890c823b0afc08e43e394b2244a1d0c2b107c508c61d082308c2b185448d4a15942a245a410c821122d185e30b891a93b3276448d46b58b5e1ad2434c44510d12b1e1ee81d71125143e48d850f08f111c6238891295370c6c56540af858a2b1a03ec0af00f9205e1de8a9a85830b0440b478791ce1e1a4d0c9a112250136161804c87eb1d641fa41db801e076a1bcc37919250b9e00e8019038507b612481ec834b243417482e7050e1ccc0d24ae58abe0bf2571c25111461db202cc2f700b20bb2153c229054d2b8637286de8967335c2594adf921e265c116866c95bb1dc433f44b399061b841c484b292ff069c020897e95b70b14221841e94cb244c3cbc26714c91b6e2c587968afb0dec49643938d661b6c21c41ef87260e3c4964075813601d40f7454b8a0a0cea1bccc950afa0de20ddca8b120e2a7c484854b016e2ce459d8829037623223cbc7970f3217a22bac9090b160c742ba85e895b3014c1f3493b857e24ea56bc04909d124ee221893a8c33242c30c8880952f24241db805108090a161398284837f06bc0df83c88b33166402988f6935b00a40d38049152d01060d3804107cd11c627289ad08e1139e35e85bd09ce147c2b3877095ab0d9c19f4ad382ca0f9a568c3bd075e196202ec04900ba0bd2567c90f0dca116c2e1868f03e52b361f083f0959702041a64ac992120eec0894ac7852a0bb24b3cc8d0e220e8c38c860d0696142c25d895b99ee33a446d893110cf14cc64d4353802e0044267849f06a511ee4338916845b1b9423d4103877a0ecc3ea4039921203341d9831f122209144ad822d012a00e4081896705fd2a4e33485488ca706540bf81810ca51ab637b86ac94c3241c3f587ee83ef055c0d380ab03ed1b9e04286e70cd922b648488e105f2012c08d40a1921a0bfc39980a1115924fe53088c50276040c49f4a9186c60a1c423487b8cd22a42101c1571525036e0d680da83f7110c158887a81b7055c0d3408781b607c203ec08700f902463f9831c801b0244006401f803e07ec1018924958b20ec2124aa3921a110c5534a85887a21ea141c25f05060c724f5caa31235226e48d84cb08f5220e486844300a22a12167c8830d210ab624f889a84eb09d415642a385460b3c35142ad855a27aa098c90701060e6c09880f881330264038835895870be4156892e9583241c04188cc952b2a5448648d3922a234c19e4a718a2624345938b2f14e12afe483856d0fce139a0ddc1bb12191abe17e85a90f1d0c3e18782910d5d1e262b687f10f112af61e68513165e28243334407880e252255dccf710af12ec42b4ab98a46218c32a4897872a225a319c6630c6515a63f88568956710b421141358c3a04d2558c4370845150e1ea8542955f0b143a24aad838e147c27a4a7f96ee18aa088c909011e044249cc939121525ee17c82c712f1215e2a088570a16239c23a42f585de25ec17a4785922a1d7c3c241c396722cec48681c314fd1cc61868730955713ac4624aa9877a1962553c1b1009200a20e7c913048a073c10b4aa5921e2a9448d83d312aa2462552c90f154a25564aa8916954b0e1c4884aa3893a11f22dcc9070fe2148c2dc474f8a9e26121f2c91102c60f923a6c74d0e9d2a763f1854f02310ed61da849909850bc6178810105d92a6e14a82ec94eb092453a40b1816200ba4dec15713792a660498a6894fb0ebc18f8a7c94bf0f8452f4a9782ae0bfa54ac92d034d2a4e39981aa9523013417c4a8f8ea629e2546c40500c52a1e414896f0639171e02885c6950b094432d411d858a1f8c2ac40eb81d60472541c2951275255645d891710c62552266c4cd0845274625189d094a724244368a5292e71294149897295030be402784ee94ff06ec17f477b85f60bfa2fec5fd0ef5) (ReplayFast.packedGroup 6 0x243448883e500d202ae4a2802b09dd027e46c8678804f245c3b883df07c20f642a8890f08de2454188847f12221b944a484190576108c01380fd0156027c03481f88183030c2fe891b07c20f7c2d7858704121544108821500ca320c65189091236243467f83d9088619dc48a831101820ac452e8423107619ec48740c1953e042c28981fd14e22dbc484895916d611a4483891b07a6338c00586eb122e15bc1ec8cd7184e1fac37784df0d8623944318a550bda243c48a853318e634ac48b856f19ae18943d784150dca01842978b75018119ee16d8a610f06163a26fca9f0216144c0fe8a7116de24244ac8b6b08d2002c37586ef122a14cc639890711122a246958b27121a242c589861f0cce263436584df16be28d233bc90d12122a94487846f920e1f9c48b86bd0f0615b43f788bb0ee223fc4a4841908dd18a62c585268c27110c15887b08bfb030c06480c50b0a246a2f8c9170a5e243c37286d685571b94297427789d609dc15542b98572246a061c0c31219145e48d82b90ec2145a060cb5f0cce030218ac50f12290a9e1088215144a243c3bc849b054e0c5423c45dd9236126c2874477842225a406740c3842a11dc10882151036177448a87e3041a082406183271221177648882150422166648d889d1306143a2b0c157035a250227fc4ff0ac11636361890f132e18942b1866c89ff05743a18183034d066626c891a80cb08540328911121a066406284fe83332434032881b04120834108821500ca244448689090ff611dc416891b122a127c28741599222058c020889114d201cc0ac40ab814e02ac0cc45278d7a2c0228bc11d0a9112be257890c88bb11744854515857e152227fc88315e9136e028890d02be12be22383e68957242c2918648882f246c24e850e84e309cc13843c98c5212ba1c2c1b50cae242a171c2fd0a9e286a16fc05302ca23da151cb11031a2c4a0dfc3bd14d9054e224800880cb019448741478cf626a433f40d18faa26fc3e9406580ca246c33186610d4e15441f083df0b5e033c2c38909120e1fec03640b98c4a1952036c7eb0bf901960328907017a02e4035c585123501961ec821504221544151891b07a60f841ef8919019e161c48487fb00ca1a7c35487e50d6a245448684430846298420c89110dca14ba032c91b07c20f7c06789090b4e161c1e980d105460f6448b82150aa201ac3f5806480d7248c036814712121fec35087e511be236448c86bd122e1ee447787c100d6110c486406b884601ac41d88030a321dc420c85bd0e82138c45a82df0be1051e4848919122e051c3f58652828f0bf4383877280db245c49185a70ff61d3c4e188ee80d7108c3d887ad0a2e242a032c3e107be033c48485a70ff6161c1e9891902ca034415186bd07b2085410685510f6601941f083df0b0e1af42a880cf07a624640b282a3122e085410689110c5201b4480875302a623dc48487b307a624641ec80530056161403584ab037e1a94530877080db0f4c48c8629122e0f841ef80cf121224442c386bd0aa21ecc3fd816501a20f64108820d0fae1a8446c88df082e1114569802b09b61612032c385088a20ac21183e700a600ac2c2891100da0194035845b093212440a386a10a9e1f520a3c83b088a242448b86b70a4e236446f85ef082210644d488b50cfe17c428282e3067a0cec1e4817d028e2a521c2c3e107be161c35e8551019e24243d983d3123205941ec8917041a1454029802b0b0a01ac25584ff0d4a1c1c1c282fc8a2b083447b44ff92121fec427884d0ee2162c2c685bd0d42145447787d6837f242438286da82a7245c1e98919121a18740b283d9088a20ac2118ad3034e20ec0a9802b037e19f433f85850dca1414032806b067a0cec24c8491028e05f44924417921a242448c88f700a629b4293858d082e1c142ee40d396be28d2068c0d301a2161448d4075921a250403a8732883320ec3d74411922e22ec30989810bad0b562bb87fe85470a8c1e9891a854700b415180c50b0a246a151c419005a0f64108820d0aa20824582891b0b0a0cbc05c806d12121fec48c891b058a1af448b87eb0f06298443e87d50ee21d9c35486a111b2237c4d6841100a62b4c47785990a32167448684e902ca16f40da84e305620a8c2da89a9095619dc490863b0b150a8e3d7894905aa26cc15d86230be2208c18e88c10545104648487fb122e0e1429384ff11de1e2c3cc89230c3a18a44a4858d116a10443a485f095a72b4c4914b05805a03442c2891a93f30ebc4fc44fd8a4613f207ec0fd005a0be2581c9b9119116464dc859100c1234e48a84eb11a52c062b3829695af159c18e49ad9216099c47ec8630c4a2202416c7e30ea6030a30cc91b042a08442a887790936241c47e84788183263441640a5836e26b204ec0a5013a2502051c0c10146250202dc90d03622b5a013c05b032613ac01382f900da01a44634611921618f430c45a78ac6169a22ec5230c95070e05b8b5f0c160f3408f8667121e184422e870300c200140e149d785622434221841e92b32c9c4868907151222244eb419b8a3e149418e895903352b5648a808315a908de12d8527046e0c7254cca9912212bfe312885e92d324440ae896895fb2ddc5bf4af98e062be255dcce90e362aea4d5c9ab0c9129ee486804b14f52bee26384cb1226))) (q (ReplayFast.packedGroup 6 0x10d42c2883112290b760dd85910cce151a108c00d15160f345388b9d001a2a2c1e6851303fa15845b7898b111e2832006c91b001a0cb4013890d0562242c2638aa5088624541cf841f07b20f7c1f089170c4a084421182d905ba24bc56184cf065e020413380ef06750cb648d803b12190a7e4778a7884831c7c3b386ac801b167c48d800d173a0904593845084831584412400d8ba20f2c48886bd121a29c40858a9f0bb2090439a81d50cc2003433085df072e01b2006c4e50c7e099c14f8033065a194403688e3077a245404a849f12d200343dc473584821af434486910c7a177c196806c8bb329c40858a9f0d7a1764331866111560ac426289e08bb31a4439a85d90ffd1cd635e86890d221cd431e85df0e9d1746550810b14e10e5e2628a42865b0e5c19682b7098a1e42120c6bd0cc6090434885d10fd625922cdc59b116520ae48586bb15fd06ee54583cd03751de65938451079615845ce898b0ef2283210ac6eb042920964c5877914191e16506898a842b08544c5477996de223a39aca9f021629c2381c10b0a2516465b78b6b08d10b9e38182e712de16422b0c00b16de1baa13ec5611215015e484808b0132044a02ac27d00ae0152328c7eb0b3e03421e1c6511215044648483b70221095639587350ab1054e12a83c302a5044648480510221002622083bf00111dbe22080088cf70e5433d43cf80460f3a20ec90900a210722b9c249048615ca206c90d0486074c20645d39176174a38bc7fb0ab11bd648a831115551b0e641838887b70f6c48d466f8cde26942f2464f93b6246a315c3130c562094581461998e6245436c88b68be7241c291825c8907246c18f84c509050a36484893b00a2107414686648be3240448d4537921202cc26e85368bc716b42cf82168a9b246c18f891e8027005c0078013123616142a64447921a014422387848b132464147895c8a7f242c38b853e8ac326ac327450d8dee0bf225fccd719b21c7447384be89ff009c52d44f7920e159c27844db80a21402269c93310911346483859f0edd11f62f9858888ef245c30e878088932a6c2c2443588862a9456683191229105e485819502fe218c28d885e881b24344888919087a0412205c47509a20d2a1f6c1e30d190fa6486805111ed0f7648786c90bc50f6e1e9841687af30ec37886f513c61b2a1e7c01d050e144213fc8db157505a60b4827e85db10d455942a78312108a080c93b057e0edc02881010a190a4614682bd05d9060e0c181aa842b223c5064211921613dc440420d898a132c3eb41fb84be1dc2055c47f131211f201dc613131207ea015c43d128a0a441fc4027921e0854013890d08860fc40158919004e00ec10a8af10422082448d83110155082648b89150fc2289437f875b034611ba01dc0270056246448b82110412083410a8907017a23e437282a712160f3c48a890d08862b6c57886ff0fc617f401d82bb032613fc48843d5904207421e7c211042a009c2cc8910854f084410a8027054e166448842a7922a00ac48c8955121d07de52e898680d331cc61d8068804f009c48640698d9e1bc4623852b10ee335c03440d78ac20352013c91b01ae07dc4848065122200ac48c82110412083410a844307be0f842c3890f1236127c2a8878314c2009a0fbc91b01ae242448883d9122e00ac48c8211042a15441ef83e1154a218c2c38915120e17c4361884f109a162c47240d5893e03520b7c44914dd057e488808d00e607ca06bc91100ca0d4c23b40d5862227da04ec561121901a648a8c730a6628aa016c90d03ee2442015c0c1077a01941088215052600b41eb809d07da25c4015402d805a1a9c108821512361774153402b923601a41ee802a805b10ec01683d5042a00b400b801513c902761f483d680d3005c008891b07b6134a016c0650ef20a4c48b80c1077a0844106821500d2243422383cf1236126c4b8802b001e057c1ee81db12820fe447c89d90c320274428816f02da035416280d705ee103409e840a80570ef417c802d00550f3e48684db019d04164868919079e13b408281588de31bc461d8c468d6f126c42246b58d6e2a7c085853f14061ad2411c05108860bb240dc31112021f823dcc2f9099e27c235bc9110796074c4868b5f16d2094402884430d6d1eb622189e486a70eec04a828d06a512161e68484895f058c25740f381e6046a3ccc1d5099625ac348439b922a020c1ba839b06811e16486816311491d2636586f5188e14ac4f94743922a0c2c3f047418046007455589148db7245c37d884d028d0fae4888b7703a62d7c5ce83ea824715c427340ff81fe048c1ae46d7965e282235bc3e7173a23444888b7703be1ada0bdca0d02f62e7235bcb8911e5051e0a389168d6b199c468891103a62e72350c9ef1221136626284d88cf70afc3c846798ec20c7c08c42778046007413b423b8476091c492467787b222722fec953122d153648d84c50eae136204dc91b03a6105a034c211041a01a2039c07301360d621ebc0c100ca24642a683bd12320a4c4b883d6805700ac17644df925624521ebc3d7128a19a4015841a88df245c3c2883c86b70ea41b0835a843b25bc10e41bb890a06ea0fcc1a30ee903f63f380c38ada1712055c89d122101a648c890d12220e1c486891107ca01a405540c18422083406180c11232) (q (ReplayFast.packedGroup 6 0x126c09b891b098e0c4419184cf122a0f14512842710761bfc31381db121904de32782bd100e2432054c2bf0151047e48588630d7d02b621e890c8153246c26283d9100e2432024c049122101562e38a6c8093246c08f880f101a0f6402480a9026e244c2d8813d083e0f64407891b009202a409b880d122616c409e811f00aa0754236890f0d621dd419088cb121602b40a686ca80ab01544858049154a2432056c757051e12741de858100b20a3c223890911ea02b40f3809c80ab203c024813700aa244c2a786b1121d015648d83d9101e01240548137101a244c2d8813d023e0154542890c829b203c2a7405592361b2c1de84b5098a12743f187d301a217c41858993065a0c84149841b121201644238581133205c419a813b11ea05340ad874712c217ec4a6816b04f21da402a413d893a0b1415f82b1150216dc06c85f10ea6095c1de890b05262664334816102aa25845518842826f02a4024891b023e203c40683d9098e074c20f832705860af42db85ad0b6216a40e789088153246c2658049015204dc37f891b093a0f6424086e508f22714192866911262bc4313413787b2047c48d84cb083d02a648d84cb023e0f640eb81d913c9012648d891506220122051c561111d017666b8c73122a27fc368870d0c320e8c64688670a5224c45054049921a0f6448a816d1226246c09e829301460944484825302ea203440785b1093a047c024890d04a2242448d8a6702c6243c0b68913093a0cbc33187ff0c66021409b890704a224240b689131236127416282bf05860af454086690eba224c2658ad101522b8c4298a7913ee08cc02e4137883e109426284b509962bec0a8890b0e2a211c32c40498eea04dc2878aa7065a12d42658487009105d61ec891502da244c1248293014505b648d84c70135028e406880f0b62243409e891b121e047c1ec8a6702da028c48d83d9023e203440785b1122a127409b850f154e0cb426384b5099612f4243844700922422051c7750c660214197890d02c6245448d84470082028c48487fb09d605d410687ed067e252c22f815882eb185c4f2416d923624341ec811f14ce203440785b1122a12744c9835b121205b419081370a1e2a9c1968a99112a12d426584bd090e01220b6c9931212203440785b1121a058c09e891b122a243c24e811f07b21dd44cb87ff0c66241c04283e70082028c0ba80d5152204944a583b905d611943a0817d0de2117c20f413d9236245408f880f101a0f640b681d703b22a040e989130b6204dc4778293027a09244868a2714ce0a140ba413d8526245409e890d02c6299c05183e7008206fc06a416d83ca24541ec880d101e246c08f849d0a1e2a9c1968293098e244c2d88487097a132c25a890f0092265c477835b093a24340b189730de21da42b9815107fa05b4485897500522a8c17580d483cb111c4844175921a058c1498041014613ac4be82fe827b24544c9829306b62424540849d03ca079c1fc8495111a178402988ed02d624343b4841f02ea109209bc80d101e246c0e989130b622a0448a890f093a047c1ec83210eae243407a824904a2079c48480ad083e132c36740f5921a058c0bf8a8106421d5c147854f0f42141414281d3122616c424e86ad1216107c2238075098a132c22f8909084a069c423899f145a2b0439940498526243c24e890d088e058c4b9804905261fec367824903da07d44a8894102b20d3c1a385e901ea05b409e83fb05ee0b143ea87ed13860f4409b890680930d6c37882490ed21b3c0b583fd077a0bbc02489f68de307d44a0815901ea0fea367c5e1040e11c2365c4c50996036235fc51b1055095e37f82568d5b2b643c7411f887a2432006c90d1222003448d88e70c262c4408f810b153e00cc15884431596245454d8585083d042e08589b7164e284208fc00d11ce184c5888899023e2e742b08b5f042902ee05d85848d53245437f88bb13761f8210ac6e904291a562a385610dd6223c3c2419b8336242a06bc0d7121919ee4078ad288d71c0c235466798ba2702305cc5d13a5181e62e87088bb31b3c37845d38d9e31222e8c6cb0de1166e5ca898c8b232e54468445188a22db22c6c45116dd002e228800a83fb07f45b6456183fa2dba2a3c1fd001502de05b860a8a7b02dc5b543cd879a181a289c3cd0a25042e085860689cf139c483402b802a00aa082c105122105660ac890c81a714f4069447b88f6245a13ac01504e9149e0bf858c89cb14f451a44db8b36244a206c40d122113662e9891489872354486447d89b6243221ac4d912350c36186867a87db149c483424f849e130a1e4c8b90d7d0e5e0e988288303060457b40ab9236127c0ec832501550cee23e8906865b02ac48d4277850e09da16ec80f079100960658024837707141f6411f921a0b74588832d153e042c08f800d113207f448586950d52245c312886308ba0cec59381ba867715842c886670a8d0cb600682dd162222640fe800b12161a5435488e7123600cc5af8b6d0dd6245c312886308ba192c5458739079a047c44784a902f6244421a891710c6189448d84e1123225542fe89150dca2a6c4a142dd921a00ec48d400d921a003401d891a84231fec47787dc801b003454583cd16222c9c28981fd023e158448582dd12160844486891b098e00cc48889d7154a) (ReplayFast.packedGroup 6 0x127c26283b1057e0e944bb4285922a01bc37286bd0b3e092402984e9122e1d4401a800912220b7c28286fb06820e2c041828485bf0ccc48b85230fd6083c0f5859f04921af402984ef093e023448c877105be131415f812885bf1134463825901a2190c162872f0e3e17f43d7883d0c3a0f642d3864107ca1e1c20e890c801312240d781b31212049c4bb848f097a0022094c41f07b22bca037c6bd0b3e092402984e9122a1d443f5833f068601bc399807794c604341de82ea80df0214124805315aa01bc03b82970b962b22093c909011604a41d58112806b00d448d409985ca1f5201ac035122a167c35e8053013200ec16f87eb060e1b9448b83a10ea20d0428283dd040e0efc2b385630cea049c1e2891887bb1fac48b859f0d7a014c1f18065098e02cc2b38675024e246448889df0cee1cb435585bd04261dc2093c24909de244204cc035122a167c35e805300761fac18382df0dca245c1d087510682141404c8207024e09242778910824f24641df85670ac619d41e240998dca0e843f589170b3e1af402983e3098e02cc33a81271232244404c89df0cee172c01389490e5a139a1e2c7750bfa252441d8771044a1d1416284430aae262421143bf840e245c24585c50c8e187410985cb0c82113c29c8644824f0924277891081671fac2cf824900a60acc2e285cb1212049c059811a87430924029850085bf1af418389150492014c19f87510a0102660d681b11212026444540c1901e248a01ac91b006a030435e8307122e24542cf824900a614043a884df067e141437282df0d7a131c1bb85630bf2187402482bf09fd0b7e16f83e2818300ec48d40358d7a030401a89150b3e0e843a884df0a0a0b7c48b43a18492014c28043078fd6167c1248053010a0acc2e280dd01da172c08d42df8fd6081c1bb80850ac60cfc37283dd0bf209ac320854f0c861d1412c82250899030601d891a81330efc1d58976806b246c1d0809907420f8c01a891681331fac1ec89150b3e092435e80531312245c1bb80850ac60b7c221850102de248c3a8854f09be0cfc282845b12ee1d1418383a907a2298c04c8732806b1af402983e107be0ddc04280c1006a0f1417c85791221030606080cf0bb624221d0c91b00a60f8c2638adb122a167c124850107421d4426f87eb0a0a2bc439f44df8d7a0fe41c586e50d0112965cf802717390fde48c849b0e6e0fda251c703164e2cba24ac3170722288207ec12701f912064ff88750ccd11b646e885688cb2dfc0ba427f874624c413f445d9372041a21dc4671329106e5ce890d1216187c1e589fd15fa05d21fcc343118a0cf448380850fee1af42dd4079984e183c30d86670dc501c603c807087d31af443c43e58886107a1eac2bf114d0db615f8a5e81871af4061436385fa23bc383877286b31f4c162854886771fac14b833b0a3223bc2b18a3086ab245c40686aa815b24344888a7b015900e648881d3121200e412283b302bd003e007875702850d3e314890680cf241c0428067043213ca1a3c31305ce0ffa191c6310e610bde212898908450bbe55282c112150bae16282bf0fa9093e251824e850b241c340866d0f9a0a5a13cc20d0c0d095e14984a507762642126c667041b30ec62141ed850e0bd20f3c54f0de60bf20f2c49f063e0d620edc5f10571073e31289168243242c431845c808b24240908044837f0f344db8b27090905d65af859116ee27ea0b6c6e508fd05ae48b86fb1161058648483b71212243454b88a6814b0294486415b92122a7c44484b082ab2824432810a814b0d9c1b180a482a327ec43280b6829b2424128889e827b06c40d689f8826f1ccc1b5836d125903d663b805c815b24443ab8a728153243412583e8810f2444223801c8093153c328401d8092025c48d880f101a0f6448485a9003a1dd411f824d0aee244424d8293010e2a0407a84cb0bba2b8424040878876246c48480a9003a1dd40248911049a203440785a9012e0f644868973015a0a4c24d84cb0cb22b44446835500b211b404340f58b6e2b4426f40ad8a8a246a00ec909026e244c486891b027a132c05480ad02fe2e7454f87030a8e203440785a91946012467f8d2b07b205343908659138603644818907151624546398151184e03d431f890b16260f2c593861f142215844fe86eb08d2128450685d10a562c9c508861f18e624545ce809702aa0074011830502b60de44888b7716fe2d7c4fd85910c5630bc30d85d318ee30ec02e41558c3e05520adc49b12fd03d62d48097122212740b1890f08e2092407a81ec82ab335c6398915173a244c4888b7714b22dfc5af88cf13f6263c1898c2f0c36183c2e98c770c1632343888867074624c446d84bf0a521e7c361415182fe244c48485a9012e0ac44868a851216099c489890f08e21aec124876307c905362658097077a267424d8293111a24ac2f88a9d122904f6484880d101e16a4024809712360f6409e83bd133a126c149888d125617c448a814d058a0ac42db87b70dfe2bc448788bb07a904f609e83d9002e246c09b8913064205443ab891082a3177428b8914827b0f6409e80150642246c267875d122105362a2890c827b0f64056832105f20af420f4137923627141ec84c7026e246c263804907b208fc126891103a6026c47c86e50dbd04de3ba8321015a))))) (q (q (q (ReplayFast.packedGroup 6 0x263a045c001058a00d4485859f0492014c48487eb0e3e0eec04586bd0d3a01ac48b408b818e24241dd850300c6158c045812b1591031e0138a8c815f245463986e28003246c00080350fd6172c485859f12ca158c2b389110492014c27789191216148c35e81cf122e218c20b89ad0c921dd437b821f15b9000601a80010d7a1a7448b806b80d6242a04cc3d90459000648480af122a00d4485859f04921af402989170c4a1fac2918863082e048408186490d3e087c22785390dba038400084c501a2031c488400185361fac48b89150b3e000404c86b281c3242408185230382140c2b189110b9e16ea000c91112120c4415b839106460f7c00083f0818f053425e84b512120c4445f836506c206dc27481a9086e055c096888a800324242cf8911143a067c11680010a4e140a059c3d308a902be01a8aa5121501ae3128120806b167c12486bd00a600d43f3806b058a1c8438f81271232245c45d86ff00ae172c2ea80c3081e1cbc41e406b8b3e00d43f3806f0492014c03588df11b202bc36985cb0baa030c488840f03d613bc48c891711761bfc3ba8a15107202cc48b8373061502ce3c4863706e6079c18e40af80d6246c46f88e70b3e00d43f3806f0ada092402980b30f76245c0578935089e0b443c984d5100214ea02bc9090776015c45340b3921201ac48d88e70b3e00d43f3856d04921af40298917015e02cc45d88df0b3e1f9c037856d0d7a113c18585390c3a1b7434382990d6502ce3ec83b3018e02cc1ef83e10b0a168c4bd876511fd02ce1b687ac815f245c37f88bb121215b435e8519144628b40578acf0236246407280e112aa064c15d866c80d700d42b680b300d6176c4c2830b06e6245a035c59f006a1f9c2b680b31212040c12486bd00a603cc035891706e60c2a035c7dd00d60f52079c59f006a1f9c037856d0166113c29c86dd1212040c35e80530faa0b9407940b38d7a081c28c80b307c503ce48886b30b9e0a7455f40ed8be21f6418f891a815f1f9c2cf86bd01fa1342037c213041e030a02bc08b139e015c089406b9212092404589cf0782015e48e8abe806b245401a8311123500d648a824900a600d416f805706fa0dfc1c783810706110c2118911031206f4017891b0ede25dc076848280af0b7c01a89150b3e09240298057058a1c84261844302ca23b40a48127123201bc05788e70d3a1f0456d83d9122e248c1b185630fa2244448480f3077601aa057c053058a049c48c844311da092426181650e421fdc48b83c9015e1b5436985db0b4e29e43ba879b0f1a1e74351884b0e9a1a12057c91700a60b14093891908861c843fb859f04921af448480f3077601c44118063015e0d44199840502261dc4032891d07c616f41f4833b0e5e1cac3ba826b0cfd01be02982c5088623b40a48249098624543a881b11236244406b849f0772231c4bb816680af246c16f81af036600d43fb89150b3e092435e805300ae239c34e806f1232052c2e585db12221f6448b81410f36110c0b7867b11de0cec1908855090e02aa0a0c9151236244424f8751035a06c426189f702de231c0a0897703d214ba0a5c915006a0b7c02b806f0492014c079816902ee05040a5814902260d4417a4177923205dc1dd890882ef01ac488416980a6242448d81ad03620eec445891082cf07a41964127849213bc48840ab923602ac2c2889a80d7242434e88e712361d442cf82490d7a014c04a849f06be1dbc48b829512ee02ac44d806b0c72018c221886d0cf60cea03bc625157101be124805309de244202bc2df006a1fdc2cf824900a61f542ed80570292049c39983bd00a607b202bc2df00a6167c01a87f70faa0ef406885db0492015c0be817902ee0b7c0d880530b3e00d43fb87d5077a246c06881ad0bb6222c35e824901e601c448a89090d6e01bc3a882cb0986110c2aa829100ee0f8413d816902cd0b2e2ed86bd067a0fe404281eb052e113c26a880105a5015e48a891b0ea206bc0d9848f00ae0d74143873280df245416f81af036600d43fb82cb05ae0b6c1cc839d073e246c2478911123624543a881ad0362167c35e82e111ce237c46c87b10a8a108448b844112320f644bb88d307f2021403742e181a21f541de85db118503ce07380f285bf0924029850081db02ac2c240718426294201ac91105be014c124803511ce03b448b89150ea206b40d887eb1236236446f859f09de246403884c3088605bc0b28977068a0ea455e829107420f6427185710a12139c369848c850b0f64578407185be00d448d88e711be236434e80ed036224543a880530492245c372844502de25dc1d482910742118c1ec81ad157a13bc48c867b0d7a0a14124816f12ee0ea41a2849f0dca1d442828a630e66002404680710da60d7c1e8850905c22bca142c38b06821a04183829903d6083c142839287431b143ae42df922200d435e891501da1d4419f8307010a014c12488e7122e246c34e88df113614bc1ec837709860a64124805309de246424f816503d2030410781eb0726231c142c5a706c503b612480530a0101be14b873b0e7215c40a340359236110c488824900a613a41428733000a245403786e50fd61af42cf875107ce00d4107852502ba03b43f5859f00a601da076c341071606e4076808101ba046c2ed82df0faa0b1449785fa85bf) (ReplayFast.packedGroup 6 0x285418e88df000d028648d8009154a242c02b8099122e1fc403780010d7a179422682590c860dcc3204007800e18da04cc243044e009c0e9822080af00243f8865f1446110c037856d12321af402b877f0b9a172435889170dfe22ec3b8877515e611dc522811c80af002403f87f10cbe2a9448586bd00a624241dd825110da140402b88830e6619a448d8287133101fe004814b12310026004891a80db0e5405f82bf14b5012669580ae805f18240ba40099222064c0178911093e198c33081d5122a0c4448c805308860cb4038800911ce1314024806d077a00a452c81ad01a9002648c802f0cc624540ea89110622127c19680710c261ae41f083df07b21b9422186610a9e00241d782bf051a26c40de81f90f0602fc4204009994624640178663122a07544888311093e0cb403886130fd6245c330854f03522d7c374816b162622640fe86eb184e33fc35c83e107b215bc3728cd7088634ac5bb8c3b18e6338c029802914b20f2c0d68751040a223c5b486ef16fe295c1eb89a70a5600244d989b1107219a4520809313fe231c05780d1140e266c500400980a6245401781d50622244424f832d122e246433180710012110c01487510c261fac330854f03521ae41f083df07b21b9400086db037a07e4089858b06661e0c0f5873303ce0d8c548807e8013110c4888a590052127c4848095077609440f883cf0012028203fc5e7118d01c648b89ad101a09ba017c59f00021af401788e7098e1a42017c911122a0c4401783d903f500be48a844300a61af40178029062201c43f580990ea2184c48b807f14c22ab40d480dd01ce158c1c582c50a9e0cfc28289b10c3a0bca03fc915005e009c00086bd1a56246422189170fd60c4403880530bca00a404c816b14b2184c30f8691093e065c372816d045a02ac0eb8a8107be26c45bb86db00fe328c09e838301961efc3f2858e80ff0f2c5af8b6916fe2c4c44c8561111e12946138b2700161bac2508919122e15bc66b8cff19c601fc07e88e112c501fe6398b270016114437584a10796223c50683d70a5630ec4d38b691626081c46f8919122e15bc66b8cff19c61af45448a5503821214226860904b214e40ba864310de01a42408c2f0c82320c0578c4304da281c271870110d100be03889150886000448c891706221af402987eb00fe1a442f28029013205ac017849f08861b940b680ab15020a9c497402f805e0f640fd402f8c26110c02980290fd6245c101849f06220b1456d842313620f7c0c4802f0eae16140b686c114aa09aa101c1a9032d07ee1d082bd07c906a60f689b30405065e1038917089a096432186410c3a07ec4a4416b888607a430981a90aaa108c1f082c50cd20cbc03b4099922e246435e890b0a46218c31284ab02360e1408986fb109a1b6c04c866a82271af4089407f922a0c443f584431232245c24f86bd03a619dc0b6816b0e5a29543d9826b0ee220ec43189b315e226c4355883907c219a415d831d0af2001403f80670e6614940cb416b922e1af4485852310c618940b581bd0236044e56b84f480e3245422180011232245c24f83110d7a014c484841d091a02541dd8251004e044c1e787eb0cde0a443488071040e0e8446f81c1087200a432d81a107ce0f6412c853900be0a3428885f502ca190c43780d5052a23ac2de85070d461904434879d0f4a187442d82550cfd04f624f813d005109be48589ad0c4a03ba135c6db0372159c3d7424d83c20d3a108c9ff09021d2c182898f043a28f2101c225126d07e648b87eb03da0c7437d81f90db507b611289e880cb074c032872c8383236446f87eb0b3e048a0c1c15d03061a0a03bc6bd0382099c03b41e980a606d401441e7953621ea0dec1c503961eba0d4c053031a00a20cfc7eb121626b430886f710b1064e2a88593083904865bb812082fb14f443289fc82f3028c34a8a0d0e9105de4bb892d092211fa019c0330891057e12f841880c7090c032822080b7080c17f400180a6092448884ef0002246c48886990d36198c33081d50492014c2218177154a242c326805b00c605dc000891912361a6c3318661009213140a54063893e05e418f82bf075e057c031417980a601b445583bd0bb61d84445417788862464000891b12221a6434b869b0cc619840ea82490d7a014c48a849f062205bc196891700d6140455189770752035c0248177122e01ac02982490a0206d42218a75057e13143f5854f02f2172c10881eb0a5a17142b386710ce61dc431d89b1054905e615f84c5088624240808a83076e225c399886d067505de35e80010d2e246c48b803b00d505be25e89d082232424332811105f105a61b9826f0591059e15f83e482c3245c37f8a6a82971fac2cf891700de1bfc45d8753102205261958839050a20820a0c1470dca152a096c2bf02c104ae2a880650d1100d65bb8b7f006a166a063cb77018e2442093cc2f01e504864fe84648237087c1078648820730ec618887104f2310c3058c8b0e2218bc13f40fd984e30ec5af8c73122a27ec2cd83d7134e14ac0ba8c2f0902310c03c80af0626281c1828af881e7174c12640e1922e218c31284db0a061dd437b867e818f2d7c40580c681871fc4061408b8e3211b201acb5f13f5000600080351216167c04585cb0fd61c7c4b28563135a245a063c17505ce)) (q (ReplayFast.packedGroup 6 0x2d7c4fd8313132a05d40bb8c8b0926022c67f8443057e131428a8167136212cc1ec81448117328c49881a50116236c67184bf088e14a454f8635187618b20ddc917120e24543f0856d0012291206bc90900a20eec12881a101ae222c0d8c5f10fc1051648b89070fce2afc3bf85ef0ee210420a1c2f90b0a05140a141a98ff21f7c3ea41a599ae320c49888db097e1c6c2948857071233dc5038ce90c1e338c1ff8993153d06764838593039609320bbcc8302ed04de0d88136811b06944cc4073811a01cc0f84137826e17020cdc3bd075e03620bbc6e102ee322a0cbcc830e1e1c2c645853318e2049a0bdc4a702a105de106860a8117335c48b8409011503f64f38a7e81ab320c63b86e113b9022e366808a81a702341b388c6815f02bc0694023971606ec5c440218046008408340bf833a07142bf401b83c2078c2bf40198032006c08340af92de070a04cc91b00af244402b8a810886075c0ec817703aa241c2a287ad136224641ec847307be161404c891500da241c02b81d502ee244454084431362151448c81d903ae1eb41ec85850ade02640be8cd707be34ac6718a8b0a26151c5af81fd0dd6074c5ce8cff194602bc0e2821f01aa17dc59d8b27184e2cbc5bb84a10306223c5b48b7f01fa02fc2588b1110f62a7a057cca300ae24440ec81d70f5a11cc4838a8103aa05dc22189b10a8a24641ec858500a615bc04c891518e605f41908cd708c634ac6718a8b0a262d7c0fe81d3173a33fc0308c3b015e015c4888a810886014c211817b031a00a20bdc0571222074c5ce8a8b0a26151c5af81fd0dd6184c61384a103b2075c3d683df120e21ec54f861f18762a040ea8177088626c42a2891907b216142b78099122a31cc66b8d2b19c633fc58986b50a7e30bc447817b0ba6310c2ec860700f22c9c5bb80a0815f242c5888625079a06fc447817b042a2c9c01483d7090a2ddc1f5852b100a08440c980af0ff6044c43885f7062627ec05b821d127e2a7a04cc3210886014c45d82ef0dfe02643d785fd0b561874185855d1462205c219419399ae320c2998a1e830727340df417d883e26c41ec86da8093328c0244177920e12344884175984e2654307860a82d7245449689770e66020c1bd833e82bf1fa41e4413d8ac2223c0bd4129926234ac409411b8b121d5a06ac61308860ac448586bb0c4a26c408d40bf95162c9c24240a19516121448389fb0c55015e05f80570133110c552890b0dfe1f8c09e4057922202fc0508ce31232014c61d8057120e244405f87e30dfe22ec05089190ea61eac3b881290919015e06a8d2b18e2127c6418907154a242c04c8b9d15162c4c0df84430fc61bfc45d856f0a26057c24f8443086a0c7c00982bf00ad057e651814b07b20f8441c815f0f8615ac3b0875b118e024c2c28669064226c4237415f84c2335c2bf8cff0c26309c0bc414b8dfe22ec5788821029504a63a984430ff60474094414b8fc61bfc193895b15b62bc40e8405787b2015c57980930ee215ac46340d5954a242c02980d4827b0894107813d0c261cf209ec613155e26c205fc0bf12161aec43186250236105c488891501422464188849f02da17f437b8997027a0f6409c413d893e143a09cc16d0135044e48586bb0ab60e14310863d0c9223bc12a410d8886127c48a831100522a8c0d687510dea231c04680930e6619a408640d58a5e1224221831100522a8c0d680d507520ee40bb40bf817e028448c8d2b0c3e244465189150ade338c5458513120e02645ce8113038e084c55b813907be0f8466b81e7153e11ac5bb8b27141233fc30984b101461a540be8b7f01f904e64888915093e143a089c907122202645ce8443187602fc05089191a56187c6518c73122a15bc6718a8b0a26014c5bb8cd719fe184c6138b2700522a8c59781b3035e08142978a090912121c5af80a30d2a2da450683d716fe269c295898f090230bc0578c43140e2414298876913a103de213818313c903b635d88630c4a026a05cc6bb10c602e2073c6bb10c6099c05c40bb857e059c05d8a5a81cb28a417e40dd8eee0f2428440bf920e245418b82bf08860e5402983af14b60a4452f80be8143028448883da8143245405083d315b610f43f186ff1176256c0ed85dd05260ae40e883250d8a208409c83f681971d4c38b40c38776228c56840a190762b3a04fc8bb0dfe1fd43f187530fe61eac3be409b92920aa4141407f9222001c24e83d300de0a4c1f7406f800e01bc1e98acf1076245c37f8087028e21444b9891080df244400080070b3e2454188849b07a628e405987eb0a8a0b14567883b03da1af448b8087045a057c312809b032e1792003c59f000e244202bc585058e1d92004c917101e11da003c0090002001c02b8a4d11ce1af44138691040e1984331854f11c5015e262891a800f00243f8856d12321af40298aa50886015c2468007075e0afc0b389b105e2245c1ec86db0dfe22ec41c84f50336039407b8a5b063e246a003c05700fe12340048aa51216110c3f8806f1232014c48b86ff1176001c5168321041607ac211855501862a8c01482bd07b2246c2f685cd035a20e424f87570b0a0c740768093000a1dec0f8400780122a94485844303d21fc403789190002028448b809f11761bfc35e86610cc6265c2a7830b0eea1bcc47188111072) (q (ReplayFast.packedGroup 6 0xdc0d7823d092d00de6138b9d1626226448d8059122a0c44488807316be07f412b8a9f0216223c50689a719ae13146518533190631cc2a386eb09421744295870b0746245c1e9838712e62144043829306b6126c0698071096a12f4265843d12160fec39980370806023201bc91b122a0c442998c7319ae309c1e9890b1a56041c17f89ff006e322c64d8cff1262236c38e85290712281c6218c2f0d6a27ac37284871292160c45040918a0a17ea046c3fd1249005e48d83d3002e003c0eb82bb15da27aa02cc911123601cc03889170dfe0f4c24d843d12160a4c1c3848d12e6021c4288781028e0aec41d8ac71272155c0d685ab09961f8c0cd86791332210c334805880e7246c039803b121501de46c815e80e7309c038891b121601cc48a808d1626226430f8b9d1222022c5af8a9f03fa042c10a80a316d228342e88091194633fc03b8b271421024648d809100e1029e21882308117127c18888d706a61d44045409186220b041ca80ba811b246c485803b0119022e221808b03cd02365ce8c27162622640398915123601c4485891919c6244424f84c519460c4448b8cd71a56034c5bb808d153e042c0518a0d0ade24542998c8318e62e7458988990a8e2d7c0fe86eb09421744295870b07461c640858b6916fe30ec4d38cff10ae33dc67488db1262326c645812713fe11744c7408d943a0d4c0f3408b82ba06aa039c073121600ec48d406f80de026203ec3d9107101ce48d8911093e1f8c03989170dfe22ec48c844300fa0b1438f87211362058423785650ebe1ac4188836880fb110c48d8911093e1f8c03989170dfe22ec070891900e201f404b809107c2023448b86ff123222ec03989111236127c03e809707b220e403887e30122328c1f08cff184e15bc66b8ce3162622646958b9d19060b0c54084130cd2133c0558093118e07c419a82fb18e215ac2bf80a706de0a1c1568a9f0115029e48b890b0e6624e415d80a7117a1e02046c08d136217f430e80c30fc616ac190804f06161f642af8a31052a2172061c4cf1236127c2c280ab0126283c463408b9876042c0bc407d923601cc48884430fc603842d589170dfe22ec48c80710116030c48b86ff123222ec07080731222022c1ec8839142a246c1f087e30cf216ac0cd815f0886127c613856f19ae338c6958071173a0afc54082eb0cd206a467f832d0ffa024c4cc8c3b0d16231c2d082e9066a01f2061c3d915e602444d8811901b206a4524875f0eb61ff40b080dd03fe1b4c238408b8fc6246c33c849f08f22a041f2407d8fc615ac2bf8c71162622642a3890b079600a42b081ad0e6622bc464837100fa022c4d18a9f151614f204bc443122e246c20f8a810a1e052a048c31f075e110c48b86ff11760bbc15f8167017602342c283950ad6024c0f2408d922e1bfc45d89b102fa20840484073922e1bfc45d89191236132c4c487e30886244424f8073058a1c7c3908ac508de17f40b08311026a1d7c35880c3126a025c4ea40739236246407084c50b56244467f849f08861f8c65184b5097a26242658c2719c62c4c44c890b0c3e34ac5ce8c830336046433c875b01fe07544cb832d00e60c8459383cb0ef22a8c0518a0d0ba2023461d8c271132028c50689a716ee1f8c48b86ff0ade335c41d8a2d0fe62a2c102848516be04844fd83130205023621280f3057a023207fc91b098a03843f184cb0b561b2c3fe86790352066c48c891119fe127c221891702be30ec65184b5097a262437f8c2719c62c4c44c890b0c3e34ac5ce8c830796169405186950a122c9c50680090ba2269c4d7832101fe2ddc2d589170ade335c5ce8a4b145a07fc5458471090a177c0908a9f16be028408140ff884a0af4540832d00e603cc046c157011a050a079caa3093e110c55e82ff026e05c414380ff06d604fc09d89990bf60d240ae876912810386038848d12210356037809880ef34ac48a8c7300ee067a038c0711232246c1e98387122102b64888095015902ce48389150ada1fac48b81bb09b209943b8408b99060fcc15f8ca280ef2d7c017407192362e745448513164e2cbc0c180a3141a244424f869516ee245c2b7808b19ae33fc5528915062214cc6398443120e320c02f888900e2132c695806f10c62d7c03b803b056202cc588842319c6121421780c701ae176454f852b02f61c2c1a38c3101e6322c23380d480ef245c483859f02ea13dc53086610c7a0b7440780e080e3241c0458aa5122a0c44488849f00ee00ec0a281d50cc601c4196414580ee0ac4483808b154a2454188891108861af457182f702de10bc05281a5120d038636d831c81af127c188844304a2235c0b780a480bf110c4848051077609440d08501029a017c4fb40779222245c0458443120e167c0a284f109ee1fac551856301ae29843b880e10cc205d42a781e900ed069627882d905b60e2a0cfc1270a56064a0bac9070b3e13c43f581810ac6143442c4145920e13c44318563033d022e48d8a890a262c9c59781830ac2242c30f8b13090a27f423485470dd62e7450684a90886241c2cf86bd0076309c2e8891116ee04845518c2f0ba609e40cb891701ae29843c18771037634ac4858aa3120e167c01d8443122e035c53082050f0622242b78cd7093e309c67f8a89164e2c4c242861f0d7a320c18880d30d8e) (ReplayFast.packedGroup 6 0xc6417c827109ba015c14f88ef0b622aa408a4067921216ac53c829f0be21dac31e880f14ca08ac1cb84c70f4e04e202bc051088619ea021c90b154a245402286bb0c4a105c001891907a624440218909053e103431e86611341012e02882c30161011648d88e7134a242c0018aa5122a019c3fd891100d20904022804b0d3a099c06a895e8097011448586bb0c4a105c00188e7154a245448880690482265c033844312362694431864b045600f402583d907c2105402b88e712162a9448a891100d2218c31286bb0456105c0018241132e246c54082c30632127c09c405780ae24bc02780bd005217942ad8249063a19ec4778ae480af246c48588630c4a0f641f083df11ce1aec1158417000609044cb8911122a1d5c18c849f0271012e473890b0d7601ac04c88630c4a192c1e18003154a245403482410ff6246c46f89a5082e01dc02b833102ba297c47782fd058a095438b85770bfa1f7c2f088b50492012a02bc8e70d8a242c35d88630c4a08ac20b8003154a24540348241132e246c03783190cd208b419787750135012e2a98940808b000c473890b154a245448880690482019c3fd844312361aec312841710c601444418a9b0cd2011431e841f04ce00a40be88ef07b2157c0258056808b242c55289151236244454d88830cd2014443186250d76192c01e804500df239c221841e80d3246c48c83d307b61b1408d4067891a2442021c91914f6010a02bc1130639012e48585211011011605885848087220c54d89190e6e162417c4041922212bc0ac804f0ead00de03f8056805b0dec00f402b828219f200ecb2708a60ffc5c48b8b00461b44347857e801b12640a94003803a000c1e9891a8007000c48c8037001a000c00e891b122e244412181d313120f7c1f085870442207c119872d1216127c48c806f07b20c4403d852f02da1614190802b0b5600b201bc915001a007448d83df07c2161c48881d313121cb44aa890a805b242c48b886301de265c076825f0916148411587a310be09f434f823f0cba11f42f5402b922201ec2c382431212011445680950d42012c27580e901e214dc1ab8955129d000e015802d001a009c00e891b122e00ac1ec800d13122464037891103a6127c188816d006e14bc0018906805b2a9448a4003803a262448b800d1222074c24f831102da189435e824307be0f841ec84430562218c069867d10a209dc0018911048600b2001c2ff0006010c3b882f90ace024c529402b9236244448c8041001a2bac48386bd093e074c00e8989122e0f841ec87eb103629843c1816d00561dc420c89490c460c74002890b120e0034221802701a6108c3998669114215e429280668083003448d8911003a0f7c1f08909019e107201bc9070b3e05d4431852309ee23ac3d7863d045e02e200ec01d070e244200ec91b003a245c0068911113a074c188814b122900ce3b88146805724540598abe803b0034263891a80231104127400d923600341e98033122a0c4448880110c2a185c3d6401180d2246c2d58033122a0c44488800d07a6126c21e8037002201cc1c34011806e245c312891b09961aec25a84bd00662454188800d1222058c1e9849b087a01c45718041092e06dc045801d08be2314046827301f60044015897d106902360ec81d7144d007648b891b02b204144f5828b003a1b942038a668117126c18780ac80d32444246807080672a9401b400d9222246c0528915011a01c4045800d006e34ac5ce809107be0f840198b5f164e114454f8703165e05544478a0d19fe320c01d82af1622328c50880c700d10246488891b014a245401b808b0622127c0468919122e189423c81d703b20ad4210883b0121029601b89551231023601b808d12322a9405285ab1222246c48a8311093e110c03940a5923600dc4888aa5122a022c18889890156075c13a891b006e24442658aa5122a1aec571807101160c4425a84bd1312117c0eb81d90eae0ad448a8443014a013c21282cd118902ae48d80371222245c265849f154a245435d8ae300e2022c1cf83110c4a0cb437286e7122a244422182b101a600b40fb408d80e21234488408b815616ac48d80371232255448a8311122e218c312808d1222127c61386bb00e22e742218073164e33fc04883d907be0f840368ca30176022c1f083df122a127c18880d308c62a043ab804f021a2c440858a9f04a20eec453408b827225bc5048b2f11321c0c588808b153d02ee48d891516be1ba459384510dd6128424f8311187631cc6958c83111e28342e889a700d214ac0c989ff003202fc10283eb0271024648d8311093e143c11686c503ae076404885fc815724442468070811b246c488849f184e338c48c803700e2110c552848d122a16ac18889170ade01cc61d891b006e01c42468b77098a2a9448a84cb122e01dc66b8b9d164e002c5af84510dd6128429985ab18e6328c25a8d2b19062bec2d286d519fe035c54f8703094605540518a0d0ba2269c295870b07461c6442b8cf719d2236c4988c9b191627fc10885bf0f6901ce48b88630c4a1aec0ea86610cc60cb42a786e50bfa1bdc4cb82670f1e047c28d81e90ca900de485891b0076246c03983d3006e24440468037123601cc1e989110936025c1c3408d922a17740eb81d9152501664288146806f01cc488890b1876)))) (q (q (ReplayFast.packedGroup 6 0x11a450685d10a56005c39089970eea30ec66b8ae3134e1af4545802d173a2a7c381861f164e2cbc5048561162628444fe8469141a00ec6138c3b134e1dac3908775058a31cc3bc85d10a5633fc2218aa312120f4c4ba8ac516be106c21684310db630bc6218021153e1c0c30f8b27165e28242b08a1113fa11a45068c271876269c3b587210eea31cc48487fb06721c4c2fb805300aa29fc12d878b132a008c64a80f480430de401980210512281c5338c77080203f402e40338e062cbc5048561142227f42348a0d184e269c6398a0505fe29fc1998995004603d2016cce3005a00cc01089ff12ce31dc5038c43024230ba00bc003001e006c4848a8f007a244448d801f14f21d9c3b585ab00160924238826700762e7454f861f164e2c4c5088cff008615bc6958ca30ca200d4001801b121216ac00780d10fda010c2218a8f122a29e43b585f10ece246c488808707a600dc1448a6710a2252c092813f002e02043ca834305f21b9419080e4806f000c01e89110036242448d801f173a2a7c381861f164e2cbc5048561001e29e43b3876b0b56002c124847104ce2c4c50889fd08d228342f88a8f083600ec6138c2f0ba631cc5af80d10fda194454587790ba214ac67f825308862a8c6958ca3006e00f4001801b1212003c2d5800b049229e4221871300a626d201bc379026629fc4ca8c770082014c01b8029096a05ac4828c3b00b9010648485ab136900d66718044805b110c48485ab035a00a402989b48017010c2b78003007a244400d89091236007c5ce844315462a7c381861f164e2cbc5048561001e2a3c639891514f21dac3b38d2b0b56328c06d8c3b005a338c00587210eea299467f803b19ae2c4c3bc8c27142227f42348a0d07ae269c2958033004227fc4b38c77140e310c0908c2e80672e743818b2f1412158450889fd08d228344d38cd70ade0bfc199802313fe259c63b8a0718860484617402398a202fc39287230065002e001801b121216ac00780d10ca22a2c0168ce3187600f44888aa30886036c021856f1236007c5ce8b2700162a7c381861f165e28242b086eb151e31cc48a8a790ed617c43b38d2b194633fc01d8c270942010402981e9006e14040518a0d07ae269c2958035004227fc0118c77140e310c6178121090a2c4c532851b01cd00d648d84b5097a1fb45458003003e2e7448a8d2b0b56187c09982ff02d612c40418375008a2334589845900e600d2020cb9d121216ac54f804116262844022404183022992016c043088600f4001800f00362424547891514f217c448d85ab0ff6244404383d3092e13bc0d981af009e0104001801b121200f4488891b093a058c02180870886036c551800f151e245453c85f10fda012c221802d05fe01d40ac82bd0a86020c22f88cc808303441758adb158a12f402680410eae012c4f5848710a901361e9808708860a3c3ca8a670a0a0162025c91b07a6110c48a828914ce21444a58125002e02043ca8a26808b31cc0058703165e28242b086eb184e12844fe8469141a1744295891516ee04840938c2f004631dc4ca8b5f0141010e488891b1232058c269402d8886010200fc4c700c9006e488800f0006015c01e891104a2003c001801b0482246c4ab8a9b15460274221804d110611f4334887b0b0a0c640d981af04e20bfc26e80830112012c033872115b6155c4cb84bd096a00b435e82cf098201142be801e805b06140c48083008604c4016885480cf194406884430fc61fb40218429097a12d4022816a80af2454547848c809716ac2a88116808b0eb41cd80fb1045010e0c4818501f100d646587968047335c4b3401b9222111c48c400f8006239c022824100ae24243fd8443001e1d4c3f183f50ca604744d88160801f246c01e8b27001e2c4c02180450ade244402b800311ce01945ce89090ff60f2c30f8a9f1422048444c80a313fa00d434a85d90076309c61785d304f2012c1e98ce319ae2ddc67f8d2b134a328c48a8c7300f2049c024801b00460c4c5af89fa803730ec6218a0718a2006c5208067046d012e48d88e707ca2a0424f804a80cf092404e4057800600f4473891b12220114441804d00ae0f7c2c2875711c2079c48a88bb0ea61b7c042845680af110c1f289e515022a6c0a589148097239c04b8314808b246c473800312320f4c56d891100d2111c48a89090fc6032a021c91b11ce00da007c03d1236239c4d280030d76010c12080d50302265c488800f1222000c0218241134a00f448d88e701aa06044cb88630c4a1aec124869d08862a9448a80a7008a06d40d981af031a061c0c58ab90172109c211852107b20f843348a8101020c6c09c84910932116c4968855067e053c07c40458886069c274847d02ca0574027890901821abc197858513c9003e032866f04ce0cbc221800f07c21614334804f08460634014400f88860f9421387ad057a063c0074043807a246c473891907a610f45678545031a246c48884ed05d200a201ec91b1216011435d8625082e218c00180430482265c4888067008a242c35d8625082e000c0218241132e24445718aa5122a014454d88830cd200f431e829f11de16c432c83bd139e0224453403d92162a9448a89111536220c3348051008a1aec31284170006010c120899715c6218c1e1864b025626f401e804b0b0a) (q (ReplayFast.packedGroup 6 0xae001890c8033000c4864009922200144878009121616e448387cf0b2e107448640099226244400280090032131c48989070df2242412287531432291c06488a90b0a0b14519841e803300244898911120e00143f8890f0ada132437e89090ea616545308ae9122e246445d86ff029224d2004c913098e244c4888907000a1fc4487896d001200ac48c804d1226245c00289070fe224444b6890f001200ac48c856f19c6328c5448513173e1f3c58981bf0d2a309c0518a0d0ba21bfc45d803f19ae33fc5bb83d907c20f7c41c89c712122a7c230888914c230ec4d38019173e2a2428980a3141a269c34a85d10c3e2214090823300a61dfc2bf804080332c9400c852f090e12240e18053008224141848531047610fc53740199876309c638852b03860062004c907122625b448b849f0fe20afc2a6831f033200e4574801307be298448c85af0436086452d8a3b0efe0cdc3b880090e8501362cc80268057076c1ac402795e20822007c91902c6134a002c911120e01bc3f58915121e2434221802b011e0b1448b800500d2003c48a806f120e2444486802b011e001403482c514be243c22187eb15b625b421189b107b20f7c0268059121a090c22182c51362243c0138063030a064423e892f12120c640ce808280b3221c03a8233030a242401487b3009e0c64041404d921a0014483806f122200ac0478adb07b2110c162890f0e421c7c48b89b112da187c48a83db19ae30ec67f8a890a262c9c02b8561006a328c6398c2712262e7435e8997000e1284571801f013a2c4c24289fd08d228342e8852b024230bc0938c4300b60e8c188849f008605b4498883f00b201e2007c90b0d921894431841f12da0f642f988e50f461b942974005921e01bc4868907122200ac04787210e3e335c48b8c3b19fe2a242898b2700ae158401a8ca318e6245461384c7097a244c5ce86bd0b3e265c250876d0d22000400f890b1626187c24289fd08d228342e8852b000a2464671856f16ee048461781271886016c1d1871900660d2c01684bb19ee272c498807918ee0c4424f8065140e0cb454f890512ee11f2002c907098e244c2cf890d011e1c7c35e8721132e1a44000801f12161a243b689171312110c2238163093a125c48481f5001e06d43998a61033a0a7c08280050ee21874136831d0d1a18ea015ca890a26243459380570ac200d4488890700de1fac6518c73122a243c6138c8300060c4424f8913173e335c06984c70942223c1ed888712da00ac506891919c608cc3d985d118761b1c29589a719fe01342b78916811f1fac32880d11226165c263882e80ff01fc483408d830a11f2045c3a318ee010c044c079126101ce1c78072810f090447782e3132e0b52040c48709220cb2039c23b04462492037c90d0886244415f84c5010e245448b8911098a0c5c2708919121a110c15f890f120e02041b68089076a1f1c26689b107b20f7c29a85af033a000c03187eb0fde1ebc3b8816d028e124437b807300de24f2044c90d098a241c4888081122a0c5c270891908860afc4878913033a26c420f83d90105021e48482511106107c1ef8665025901ce483890b135a158c039401f920e1fac48986bd0a46007c03d8a648107241c3f5849f0fde05b43d740818b2e164c417407f8a3e200c3de8aee80f7241c2b184fa806f23f4485401d984e2a2459384e5185e310c6398915003a019463c807b00f200da032ca89120e281c21d806507fd01ee36c8ae680f314cc376405b8a661c32012c90904a2059c028836d08860f7c0888665004a2a5c080805a8033010405f8c71122a320c02081270031005e483890911122a7c5448b69002e243203bc9470e4a180203ac913019e13e2033ca89153e019c0a8407389fa241a026c91518e614cc026407183fa00d2037c3a7071e0e32036c909008e04bc564406b819a1252033ca8902b6241a032cab7156a218430186c680a7293c13c830310e5010e48c8ce3008500de4988036808b17b414b403d8b1a223a01bc03719b200cc01e80448017002c029891080bf10ac558401980321b34025405d896e122423f405780ae06fa02cca4113e9014e48981d3106500c601880528087272c2b7804280832014617819718860e8c503871902ee0102021c7190085002e005891680af219436b4055805a0d2a029c02d08e9005e0858865002d013638589ff0746207438c893113d9012e385881d074604a2021c03319ee010c23a4041806624c40208474808b33dc1a58043897600b2020c8f1005900f62568cea806f236c38d40358a8e1baa019cd2b0c1900c66958540805b34ac285402b80be2432011c5d7005500860bf811e803f16cc0c0401b837e14f200bc46b1411003e12486928017002c00784c51235003e001801700360f6400586ff11760afc22189b10af61874007890907ea007c55286131215007e2a7809e8037246c00b83df00160f8448a831700d9005e00582bf0886107a007c91b0016003c018891104a202d400b83df07c20ca42c2808f069a0afc1db805101d628ba00bc3e5057e002a007c90b154a002c18689148017006c54f8703007a187c5938b2f14121584001800f12122a3c639891514f21dac3b38d2b123616ac4888ca3003e2a8c5ce80430ade002c124825308e2099c67f803b16261de46138a1113fa) (ReplayFast.packedGroup 6 0x14cc00b4019926212e438c80190816272c00f802c8043139453f8c31078d007e67b8926803b30c42e9401999fe00ca00bc6070e190056264806a802706540104005920e1b2429187eb00f5000600a8001121e004c51189070d7a15b43f8800503aa245c2cf8229117605a200ac90f0026000c4864013800a244c48881d31235000600080271226245c483890b0a46243c35e87eb002601ec4d64001920e009c489859f005633fc48786bd173a246c6398915000a07546138a890a26243459384430c3e015c2b080350942005426284cb0f32328c3288001122e335c38f8c3b003e2c4c35a8485185e27f42348a0d0ba2049c295805b074624445af801714fa111c0ef891919c62ddc5c4856f0e3227ec00c83130049005e6398b9d184e2a24289890d164e015c2b080350942187c24289fd08d228342e8852b122a016c1d189071226167c4878909153e22240ce8a6110fe2ddc00e40159236001400a8a811221005648d890d19ae245c0138b9d184e2a242898b2700ae158401a84a10c3e110c67f8c73000a152420f842307be005c028891116ee00f41288757005228345af83e7054606340c485d103be121435a89790a562e244fd8c2f024e328c18989950029005e48d890d122e152448c856f121e110c0be841f07be001423983d9120e009c4898ce3084626c466b8b9d184e2a242898b2700ae158401a84a10b3e33fc6398915121206745308061122204f45bb83eb15461d5c2e88c2f024e2d7c027852b002e00a41898189132a24bc02483830b1d00ae013890f1226000c4864027923600140e9891080372a244838909153e222405b4019806612ec01888e700a9005e593890d120e24244448066802b245463980188027218c37b85fe801b165441b85e2800b001448d4009802e241a002c90f122e241c0028009001a1aa4265850f093e2442006c90f001a245c31183d9000a0f4c48c884f12921b9448380090d52132c29789108013243c0048003121900364878907122e002435e8005121a132c00a801b122224644d287eb0886003448780050012005400d89171232090448389a50fd61af42b383ed04c616744cb8376801b004c1ec890d00120014221890f120e245c35e84cb002a006c48889190fd6269446f88d9004e1aa400682c51362051c39485630a9e18744a486e50a5d00360048005001a241c487801b122e1af4265801512221fac4d288df11b2246401386a900fe0c74015879d0f4a1562015c91707b2246436d885b0e0a1bec49086a5122e21a4435844b04d20aac355401395e2107c162807f063a1bec36d81a30fb6203c3ba890b010e0cbc00989088037245c483890f002a1aa400284cb07a6177200ac009121e000c486400d805e002448b8907121e00ac3548317000a132c15f859f1222138448c80810d7a243444182510886003401c847d1362006c00a83df13c9006e48387eb145e1f2c0f78815003500be0048907121e00ac002859f122224240ce8909057e132c48b89070d520c5c2708919093e10d43f585b507b21fbc0418771136600bc4864039888605f2017c44315e500ae487800900062432013c123120d00964ca8cf718ee02244e5401b84ba200c18e40178ace0112004c90f120e1fac004890b0d92244448980050996245c431862512da1f3c47585f3122a0f6c48c84cb0b32127c18883d90b6a1e8a009c44301ed002648680050996244c0048929103203240628585049602342aa4009921a2e7c6138a890a26245c483890f00121aa44888b5f00e212840fe801708d228342e880050622127c2da84cb122622741ef83e10026246433b890919ae16545308889153e1fac30f88870a6a08cc65187b30ee21ebc67f894910c6188c589807708c231cc017852b024e30bc02d83a3008624c403c8c770c362c9c53f401980b6022a004c90d173e309c5448513003224445af8071094207f400b8469141a17440028311093e16d42658913120e243c48b8013123219dc2b78ce319fe00246518cd71212165453087eb0c3e221c11987b30ee21ebc4a488630c462c4c2bf8461005e30bc2e982791876010200cc917120e243c00284cb002624646718cff0012328c484859514c2222454f8b9f184e2a24289891518e2255458981bf08c2006c2b08469006a1bbc50685d10a5600644868b9f0c3e048200cc917122a22ec37f8c710ade320c66b8c27024e012c013807d04c1004e1e982b90bba06c2004c917121e241c489800509961f1418f87e112220afc0408435093e004c1ef805d0b5e085c12382ed00e6296a002c005121e002400c8a7712150066002890f0012241c48887f10072001448b86ff121e22ec00c80091446241c35e89110fe215b40158919098a00fc35483170b3e08a4026890f120e00142b687f100121af426289170b3e08a41e48a2312221d643aa84d70542265c23b890d0d220a0436a8024809b24d451b832b0c4620e41aa83d915bd00fe48780090006243201cc59f0cbe243400186510df213041628909077a0944028886d114d00ae2628ae8803300144878009120e1af448887f10ada245c45d86ff0056001448b890f1176002451189070d7a1fc42b680190072132457440399232167c1148753048224d44cb87a9037100ae2cf82b30452131c01586a90ca21d4c1ed872f0e4e15a448c88210c01))) (q (ReplayFast.packedGroup 4 0x6fc44780711016166c2548907111202bc2ec890f0d9200546398027001e0d1c00e89ff02fa00240308a870042005a015c90712121654530890e8053000401d890c804b000c00789071392213c2ba401f80020ac43e3890c8033242c28e8808802300042178243004e243c0e789070d920f640e9800f012a0044188852f093e07c437280e302e611ec15481090732141418e838b14a5005e00b89f500f2006200ac015098e246a00ac91b121e245c45d80150052241c2b68027003e1b240e786050b8624440ea824512da2afc04a83bb093e01b41e7820103e5007e000890b0c26243200ac90f122e241c001875300021f9c15885950ff600a42b6802700561b243e486050a4a24440ea8015048a1f5c353801f004a23a42c285988057000448582b1147e23ea014c90f121200a42dc890a80530004309890c804f241c001890f0d52245a001c0031235003602383008007243c006890d0006244c0e98910801b243c48680031226131c000800d0496009440c80c90b0a0ac43e3400d920e2424486890f0006244c263800d00520c4401389170c4a003c488849f0cee05b443182a90cfa213c2c588ea8053009c487800f12aa2452013c0011216243c48680031226131c3094025922607740628216803f043c27c400f92362444007890c802f) (q (ReplayFast.packedGroup 3 0x26004890c8017004c17140098016246a003c007098e246a003c91b000e24440e9801f07c20f7c4868a170052110c02880df00020ac4211842f046a08e40e68907122e242c431890f0d92073c122847d003202a40ab805f0022195c00681c8800f2d7c5bb80291622009c48780011216073c488801f07a6338c1ec82b10606003c48b856f19ae000c4838909153e006c3fd859500562434593844310c600244868001122e00a44858863122200ac48389090b2a000c3fd8027121e073c00f83e107be0f4c1ec8391062e14d40038025004602142784009994600245cf8007004a19f43728a1280132a242898b5f03fa) (ReplayFast.packedGroup 1 0x90f0012000400389128003000c000891b00762432001c9171216241c01b863d1216000c00780050015))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008006000004040000000000000000810008080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008006000004040000000000000000810008080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008006000004040000000000000000810008080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 87, 100, 107, 174, 182, 205, 206, 219, 234, 242] 0x4040008006000004040000000000000000810008080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
