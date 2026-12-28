import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xff5f725e)) (leaf 0x15a2ac5188b)) (.fork (leaf 0xf21842c849) (leaf 0xe21a418829))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x13165b4b4)) (leaf 0x1b235464899)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x115623444)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xde1ac3182b) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x16ced229c)) (leaf 0x2023f47d87d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x109e0c416)) (leaf 0x16a2cc52895)) (.fork (leaf 0xc217c28821) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x149e8c288)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a27446885) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x125e44274)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xfa1e43a855) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x18a15422805) (leaf 0x63e)) (leaf 0x7f07e)) (.fork (leaf 0x1c230450899) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 36 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(inc h 53 7 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 25 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 33 5 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 2, 98] (by decide)),(finish h)⟩,(filled h 62 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x105e04262)) (leaf 0x15e2ac5388f)) (.fork (leaf 0xc21742a84d) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13ae6e280)) (leaf 0x1d639c71863)) (.fork (leaf 0x14e23c44887) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x11e635270)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1de1fc3886f) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x15587a)) (leaf 0x2023f4708c1)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x10e615428)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xd219c31827) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x157ea8290)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1aa2744c895) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x12c651278)) (leaf 0x1ba3346288d)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 24 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 31 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 26 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 35 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x102dfe260)) (leaf 0x1131ab)) (.fork (leaf 0xbe16c2984b) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x134e624c2)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1378be)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1da1c43684d) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x152874)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x10c611420)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xea1b432863) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x150e9a28c)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12964b276)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xce595242))) (.fork (.fork (leaf 0xda17426845) (leaf 0x10a20c02803)) (.fork (leaf 0x15a2a452885) (leaf 0xf75e73cc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 26 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 34 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x132834)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe1842f85b) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x142e7e284)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1922a444809) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x121e3c272)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b434831) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x18ff182b0)) (leaf 0x60040)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1358ba)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xf21c434849) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14c868)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x16e2644b893) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x13d84a)) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc216410819)) (.fork (leaf 0x1d22c4548a7) (leaf 0xfc5f125c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 32 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [54, 52, 24] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 63 7 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1308b0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1b21842c819) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x133e604be)) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x117e2826c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfa1b43584d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1508f0)) (leaf 0x2023f47687d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x10ae0e41a)) (leaf 0x16a2944a835)) (.fork (leaf 0x1c61ac32863) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14d69328a)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x13b8c6)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ea1e43a835) (leaf 0x121892))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 29 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(prev h 25 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x106e06262)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742681d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x13f6774ec)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15222442809) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11fe38270)) (leaf 0x19a32462845)) (.fork (leaf 0xe21bc36831) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x188f0a2ac)) (leaf 0x5602c)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x110e1a268)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xf21a433849) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15eeb6294)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1aa2d44c895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12d653278)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1322540c815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 24 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 40 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 31 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 61 7 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 27 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 35 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1318b2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf616c2981b) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x137e6827e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x11be3026e)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c437867) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1538f6)) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x10d613424)) (leaf 0x17e2dc59837)) (.fork (leaf 0xca18c22825) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1546a128e)) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16a2644a893) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x12a64d276)) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc3a869) (leaf 0x122894))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e21c07807)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xf85e93d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 30 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 26 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(inc h 34 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x108e0a412)) (leaf 0x1762dc59833)) (.fork (leaf 0x1be1fc3085f) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x146685286)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x15a2744688b) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x13a844)) (leaf 0x1d2364648c7)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x2b9)) (leaf 0x6604c)) (.fork (leaf 0x1822844f899) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x114621440)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xda1ac3184b) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x14d8ea)) (leaf 0x110a1f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1306594b0)) (leaf 0x1be35c69897)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc21741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 25 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(start h 4 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 28 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 52 1 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 36 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1005f925e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1b21842c849) (leaf 0xfe1dc1f837))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x13e8cc)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x116e2626c)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd618c2582b) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x14f8ee)) (leaf 0x2023f47a87d)) (.fork (leaf 0x13225c4a889) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x10a60d418)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1458da)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a2b446885) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x126e46274)) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21d432835) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1c629c528a3) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 22 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 29 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 25 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 33 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x106605262)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x13be704de)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19226444885) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x11f637270)) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21bc36869) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1857032aa)) (leaf 0x4c018)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x10fe18268)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xde19c31827) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14a864)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2644a885) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x12ce52278)) (leaf 0x19a3144684d)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xd259d244))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e2bc548a7) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 24 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 39 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 31 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 60 7 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 27 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 35 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x103e00260)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xbe16c2981b) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x13f8ce)) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x11ae2e26e)) (leaf 0x1101bf)) (.fork (leaf 0xfe1c43786b) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x17aeee2a4)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1762744d81b) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x10ce12422)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xea19431845) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1478de)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x129e4c276)) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc2b837) (leaf 0xcf597242))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11221404805)) (.fork (leaf 0x15a2a452825) (leaf 0xf7de83ce))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 23 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 57 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 26 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 34 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x108609264)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f84f) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1438d6)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x110189) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x122e3e272)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x2b5)) (leaf 0xc3)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x113e2026a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d21e438869) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x165ec4298)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1ae27c4c897) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x12fe5827a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xfcdf225c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 25 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 32 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(start h 2 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 36 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x101dfc260)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xbe1742d853) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1346614c0)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x118e2a26c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xfa1c43684d) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x151872)) (leaf 0x1fa3d47687d)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1338b6)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xea1a432863) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1468dc)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x15e27c4780f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x128e4a276)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1e43b857) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a2a4528a3) (leaf 0xf6de625a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 23 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 29 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x107607262)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b01580a) (leaf 0x1428d4)) (leaf 0x1d239c718a7)) (.fork (leaf 0x15226444809) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x139842)) (leaf 0x19a31442845)) (.fork (leaf 0xe21bc34831) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x10113f) (leaf 0x18c7112ae)) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x111e1c268)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21c434865) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14b8e6)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1aa2744a885) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12de54278)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1f43d85b) (leaf 0x123816))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2a453827) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 24 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 29, 5, 53, 85] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 35 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x105603262)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xfa1842e85b) (leaf 0xf21d434865))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x140850)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3105209411822042804) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x138840)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xfe1c43784f) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1548f8)) (leaf 0x2023fc788c1)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x10de14426)) (leaf 0x17e2dc53897)) (.fork (leaf 0xde1a433863) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1488e0)) (leaf 0x2023c4768e9)) (.fork (leaf 0x13a2644a885) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x13c848)) (leaf 0x1da3446688d)) (.fork (leaf 0xf21d434859) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e22c0780b)) (.fork (leaf 0x16a2b452825) (leaf 0xf8dea3d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 24 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 26 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x10960b414)) (leaf 0x10f1b3)) (.fork (leaf 0xc217c2c851) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0x1448d8)) (leaf 0x1131e9)) (.fork (leaf 0x15a2744888d) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x124e42274)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x2bd)) (leaf 0xf3)) (.fork (leaf 0x1c23045089d) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x114e22442)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf61bc35863) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14e86c)) (leaf 0x1161fb)) (.fork (leaf 0x1ae2644b817) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x130e5a4b2)) (leaf 0x1ae34c63897)) (.fork (leaf 0x104a07) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1c628c31823)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 51 1 3 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 33 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(start h 6 (by decide))⟩,(forced h 56 1 (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 36 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xffdf825e)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xc216424819) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x13e84c)) (leaf 0x1b23244c859)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1368bc)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xf61ac3182b) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x14f86e)) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1422644b895) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10a60d264)) (leaf 0x1ea2d459895)) (.fork (leaf 0xc216428821) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x14585a)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a27446885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x126645274)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1e43a835) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1822844c821) (leaf 0xf55e33c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 25 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 33 6 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x105e04406)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xfa1842e855) (leaf 0x1d232454889))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x13b66f280)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15226444885) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11ee36270)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1558fa)) (leaf 0x42004)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1348b8)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xee1bc33863) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x15b6af55c)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2644a815) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12c6514a0)) (leaf 0x1da3346288d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15e23c1780f)) (.fork (leaf 0x15229c51827) (leaf 0xfa5ed25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 24 4 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 31 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 60 1 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 48 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 35 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1035ff260)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xf617c2d853) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13f84e)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x11a62d26e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xfa1b43284d) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1528f4)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x10ce12266)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xda19431825) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x14785e)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a626c4b893) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12964b494)) (leaf 0x1a23346588d)) (.fork (leaf 0xf21dc33837) (leaf 0xced96242))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x9211404805)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 23 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 30 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 26 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 34 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1328b4)) (leaf 0x16e2d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x143856)) (leaf 0x1d239c648a9)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x12263d272)) (leaf 0x1ae32463847)) (.fork (leaf 0xe21a428831) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x2b3)) (leaf 0x43)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11361f26a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xf21c434829) (leaf 0xbb56f2dc))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14c8e8)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13225c49817) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x13d8ca)) (leaf 0x1ba35469895)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xfc5f13e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 32 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(start h 1 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1015fb260)) (leaf 0x1d62b45582b)) (.fork (leaf 0xf216424819) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1ec3785f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11862926c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21b43284d) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x173ee02a0)) (leaf 0x2023f46e87d)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133836)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1c61ac31823) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x14685c)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x128649276)) (leaf 0x1b63346584b)) (.fork (leaf 0xfe1e43b867) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 23 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 29 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 55 7 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x106e0640a)) (leaf 0x1e2304588ad)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023fc608bf))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x142854)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1922a44c889) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11fe3846e)) (leaf 0x19231442845)) (.fork (leaf 0xe21bc34851) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1578fe)) (leaf 0x5a034)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x11161b268)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433829) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14b866)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x16a2744a885) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12d6534a4)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1f43d86b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2a453827) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 24 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 31 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 62 1 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(inc h 27 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 35 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x104e02262)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xc21742d84d) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13866927e)) (leaf 0x1fa3746685d)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x11c63126e)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1de1c437867) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17e6f52a6)) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x10de14266)) (leaf 0x16e2cc53837)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1546a1540)) (leaf 0x114a27)) (.fork (leaf 0x13a25449885) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12a64d498)) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc3a859) (leaf 0xd0599244))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b452885) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 24 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 30 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(inc h 58 7 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 26 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 46 7 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 34 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x10960b264)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x10aa13) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x144858)) (leaf 0x3d03e0780e91cc39064068)) (.fork (leaf 0x19a2b44688b) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a8c4)) (leaf 0x1d232463849)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xc958b240))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x2bb)) (leaf 0x73)) (.fork (leaf 0x1822844e899) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x114e2226a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3182b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1696cb29a)) (leaf 0x1141fb)) (.fork (leaf 0x16e2644b817) (leaf 0xe8dca252)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x130e5a27a)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x102a03) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1422741081d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xfddf425e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 25 4 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 100 [99, 116, 36] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(start h 5 (by decide))⟩,(forced h 56 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 28 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 36 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x130830)) (leaf 0x1762b45582b)) (.fork (leaf 0xf21842c819) (leaf 0xfe1ec1f83b))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x133e6027c)) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11762726c)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xe21b43584d) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1706d929e)) (leaf 0x2023f4768dd)) (.fork (leaf 0x1b22644b895) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x10ae0e264)) (leaf 0x1ea2d452895)) (.fork (leaf 0x1c619c32863) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x14ce9228a)) (leaf 0x1d638c658ab)) (.fork (leaf 0x15a2344280d) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13b846)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d42a835) (leaf 0x121812))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1c62ac528a3) (leaf 0xf5de43c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 29 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 54 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 25 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 44 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x106605408)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x1622b4548a5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x13ee764ea)) (leaf 0x1da394718a5)) (.fork (leaf 0x1922a444885) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x11f63746c)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc36851) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x15687c)) (leaf 0x4e01c)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x110619268)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xf21c434867) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x14a8e4)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13225442815) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12ce524a2)) (leaf 0x1da3344684d)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2a453887) (leaf 0xfadee3da))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 24 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 40 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 31 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 61 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 27 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 35 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x131832)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf616c2984b) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x13766727e)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x11b62f26e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1de1c43786b) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x153876)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1b62744d81b) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x10d613266)) (leaf 0x17e2dc59897)) (.fork (leaf 0xea19431825) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x153ea028e)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x129e4c496)) (leaf 0x1ba3346588d)) (.fork (leaf 0x1ee1e43b837) (leaf 0x122814))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x9a11406805)) (.fork (leaf 0x16a2a452885) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(inc h 30 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 26 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(prev h 34 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x108e0a264)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe1842f81f) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x145e84286)) (leaf 0x1d2394648a9)) (.fork (leaf 0x15626c4788b) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12363f272)) (leaf 0x19231c43847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x2b7)) (leaf 0x64048)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11462126a)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xf61b435863) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14d86a)) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1ae2644b887) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x13065927a)) (leaf 0x1b235c69897)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 32 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(start h 3 (by decide))⟩,(filled h 35 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 28 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1025fd260)) (leaf 0x10f1ab)) (.fork (leaf 0xba16c2981b) (leaf 0xe21b42884d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x134e6227c)) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1dc3785f) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13783e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1da1f43886d) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1776e72a2)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x10c611266)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xd219431825) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x15069928c)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1a626c4a893) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x128e4a492)) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1e43b837) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1201c02803)) (.fork (leaf 0x16a2b4548a5) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 56 7 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(inc h 26 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 34 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x10760740c)) (leaf 0x1e2304588a9)) (.fork (leaf 0xfa1742681d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0b015822) (leaf 0x14267d284)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19226444809) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12163b272)) (leaf 0x19e32463847)) (.fork (leaf 0xe21bc28831) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x158880)) (leaf 0x5d03a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13583a)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21a432829) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1626bd296)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13a25442815) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x12de544a6)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x123896))) (.fork (.fork (leaf 0xea15429845) (leaf 0x13225c0c817)) (.fork (leaf 0x1622a4538a5) (leaf 0xfbdf03de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 24 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 53, 85] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 32 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 63 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 35 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x105603404)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc21742d81d) (leaf 0x15a29446885))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1408d0)) (leaf 0x116a2b)) (.fork (leaf 0x12e23c44887) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x11de34270)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xfe1c43782f) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0x181efc2a8)) (leaf 0x2023f4788c1)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x10e615266)) (leaf 0x17e2dc53837)) (.fork (leaf 0xd219c31847) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1576a7290)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2744c895) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x13c8c8)) (leaf 0x1a23344684d)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12223c0880f)) (.fork (leaf 0x15a29442825) (leaf 0xf95eb3d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 24 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 39 1 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 31 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 26 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x109e0c264)) (leaf 0x1141b3)) (.fork (leaf 0xc217c2c821) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x14968b288)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a2b44888d) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x125643274)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xfa1e43a865) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0x2bf)) (leaf 0x7c078)) (.fork (leaf 0x1822844e821) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11562326a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xde1ac3184b) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x14e8ec)) (leaf 0x2023f47d8f5)) (.fork (leaf 0x16e25c49817) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x13165b27a)) (leaf 0x1b235c64899)) (.fork (leaf 0x1fa1f43d875) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x15229c14827)) (.fork (leaf 0x1762b4558a3) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 25 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 33 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(start h 7 (by decide))⟩,(filled h 59 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0xe22579c3e307da2a82578c5b7035e078c0e14aef835e070a576c29705362a7a4e2c913155a2452555c7f715561fe256dcad70e6a2b6c4e24ae78122024c2d68a9b07022acc54e4ad795a62b5c5734adb95ae2b6c3804ad395d62b4c36f4ad795a62b5c3714aeb8dae1b64574cae90b4e0d8c1b785a500fa168a574c08300ee168c1b385a495cf1bf438a8717149a1bda569cad3138e1b3a569cad3154e1afa569cacf15a61aba567cae5159e1a72572c6950d2e2b7e56f85a7069616a256fc04d0b460d1c2d44add95aa2b743c24ad58eee2ac43bc4add95ba2b6c56b87730ec62b8c56a87190dfe1c0437686ef0dc21b5c36c809b0706169256acaa915ba2b3c5698aa715ae271c3b98ae30eea1d7c570874b0e662b5434e86af15be1afc36786e295c71d8c38385f30e112b863b1873b0bf61cf256fcacf15a62a9c4e387630e661cd439087230e2a1bf456a869d0d5e1afc36786df0dae1b6405d839f0b4d2b5639187210ec61a5434b80bd0742169a56ecaa915ba1d82554c75315521d5256ecadd15ae2b6c3a787510e761cf456a86e10e0227143998ad98e4217dc39149c5938a1c6256ac73d0e761b5c2f686d895b72b5c56d86e695af2b5c4e386d095af2b5c55386c095af2b4c56b86b095bb2b3c56e4ad3959e2b4c34f4acf959e2b343454acf959e2a8c56586750cee19ac336865d0c92190c2ea864495bb2b745698ad715b6271c5538739138a1c6439b87230e421a7c35886c10da21b9c38086e10dc61b5c36c86cf0d7e1abc34e86950d2e03041d285a6938b2b6c5678acd15a62b5c55389c7149a271456886e50cea1bfc345871b0d3e1bec35886e10d821b4256dcadb138e1b4a56dcadb154e1b0a56dcad715b61aca56bcad315ae1a8a569cad3159a1a32569cacf15a619ea567caa3159e197a551c65715461962568c70915a21c1a56ecadd138e2a9c56d8ad7159a2b4c38e871f0e0e1c2452686ff138a1b9436986c30d661a8c346867915a319ac2ed866c938b1c2438386d70bd21b62526c7090e0e1bb42f786ee95bb2b7456b8adb138e2a9c5668acf0e061c1437686ef149a1a3435186b30d861b4c37286e70dae1b6436886c10d621a7c34589c50cbe19d4335866d013a0e142d249c58cae271432c4a4d95a62b3c33c867b0cda197c526865895bb2b744e38aa715b62b5c5668ad3159e2b2c37486eb0dae1b4c36186b30d421a8c34a868d0cf219ec3358661003e190c3244ad7959a2b5c3474acd8d062a943424add938e2b7436a49c78d8e2abc3644add954e2b743624aa78d6e2a9c35c4add95b62b7435a4adb95b62b5c35286a70d2a1a3c34189c70d092b7656e8adb0d512b7656e8acd0d252b7656e8ad10d012b7656e8ad50cd12b7656e8ad90ca92b764df89bd0c812b6e5668ad70d212b365688acd0cfd2b4656a8ad10ccd2b5656c8ad50ca52b664de89bb0c7d2b5e5668ad30cf92b365688acd0cc92b4656a8ad10ca12b564dd89b90c792b4e5668acf0cc52b365688acd0c9d2b464dc89b70c752b3e5668acb0c992b364db89b50c712b2e4da89b30c6d2b264c785bb13192afe55f88b6958f2afc45a4ac5957e22ca561cabf11612b064578abf8b6622b255ec0090c36002a55dc0090c32002a55cc0090c2e002a55bc0050c2a001a55ac0050c26001a559c0050c22001a558c0090bfa002a557c0050bce001a556c0010bca000a555c0010bc6000a554c0010bc2000a553c0010bbe000a552c0010bba000a551c0010bb2000a550c5bd0b6a173254fc5bb0b66172a54ec5b50b7a172254dc5b30b76171a54cc54700152a5e2a2800a952b150c0054a938a82002a548c53f00152a3e297800a951b14b40054a8b8a56002a544c52700152a1e292800a950b148c0054a83801614840044a818a12001a53fc507000d29f6282800694f713f40034a7989f6001a53bc4f9000d29d627b800694e713cc0034a7189e2001a537c4ef000d29b6211800294d710840014a69883e000a533c3cb001529961e4800a94c70f1c0054a61878a002a52fc3b7000529761da800294b70d540034a5986a6001a52bc351000d29561a7800694a7000c1a6800094a30cdc0014a4f8642000a526c31f0005292e142800894930a0c0044a4785020022522c27f0011290e13e8008948309ec0044a3f84f2002251ec277001128ee13280089473098c0044a3784c2002251ac25f001128ce12e8008946309640044a2f84ae0022516c255001128ae1298008945309440044a27849e0022512c24d0011288e004824b0015288600482490015287e00482470015287610c80049437085c0024a19842a001250bc2130009285610880049427083c0024a11841a0012507c1f9000928360fb8004941707d40024a0983e60012503c1ef0009281600281ed000d280e09c8000940304dc00049ff826a00024fec0ed001127ee075800893f303a400449f781ce00224fac0e5001127ce071800893e3038400449ef81be00224f6c0dd001127ae06d800893d3032400049e780d200124f2c0670009278e032800493c3018c00249df80c200124eec05f0009276e02e800093b3016c00049d78002016400149d58002015c00149d38002015400149d18002014c00149cf8002014400149cd8002013c00149cb808a00024e4c0430001271e0208000938b00b400049c38056) (q (ReplayFast.packedGroup 6 0x21b2646c8831111322e441888a9913220c4464c8798be225a642cc5f1131317662e892e990731744984c5b98b6253a640cc5b12a1316662c896898af315c4ba4c5598aa25ea63fcc61102931f662f889a98a331444d24ad595aa1e52627cc4f132930ee61d899a95bb2b743d74c7b8816100c5504c7981e203e454f4c7785a216fa63acc01031931ce17185be98e30fd453083f298df140c10485a498db10bc1f94a578b56114452b844c98d70c8c2d14c698b4a0fd422e839098cf01fc54d4c6594ca2a82631cb6707f52e4e2e082ef0b5d2bde57b85aa94b7296452d8b92964f16b421b837108c92b6e2d483d106822aa258ac07115352b2e4f08a9a95c70f541e78b9a9553104c2d44acd8b520ffc20c4ae587122fc41b08c1295c302cc54d4ad195a21c4256ecadd15ab2b545708ad315d6271c5538acf15ca2b3455186710cda19ac554832d0b492aa65708ad315d6271c5538acf15ca2b3455186710cd62c8c04f86ec95c32b8456b8aa90ede2b8c3884ae195521dc4597876f15c21d1a568cad1149a2c8c3894ad195a22a8c3388acd15ca2b3c55389c715d629343794aa395462b2c58986330c622c5432185d10c892aa65548adb164a1c8c3908b270e7617dc39e4c618b522024214880698bf16c44488bf5111d31764958ab31259316e62d85a7129a08b44a54c5b929a14744a54c5992ca2ae44b34c5792e6308c4b84c5592ee2af44bc4c519342268c6288c538aea16ba628c9a317a62682627c9910b7e2df44c94c3b932e266461d8bd197a2170261dcc3b0b7d31365cb8b54989722e425488ba9893231c46484b7095e1712623c013001a170a622c3cf07e5310e1e78b62988311942d64bc38b5210945e14c378b5e121461b4c3f956e2a7261ec43302ae16b261dc99705a2266261cc9ab135930de2188b92986b16fc10382e09867063c2d74c31871a1692617c1070206170a616c6ed06f61bba615c2b914660ad2614c08703e1309e3cc83eb0f3530961f385c4984709d42df4c218b7213ac31684e8983f087c1128a9a983b0c742d14c1b959a2b9260cc5bf040e0b8a60bc8b9095a22ea60ac071010a301a609c37106f22a72608c2f715352fc61c585a497eb2fd45f84c0f8776169a606c3d1064e0fca605c5b903b2175c0ee4c09890e12342d781450b592d76146828f16ba104a603c23104662a6a602c4670b59300e0b885aa97670f5c5d94b6384e22d8c2db4c01814e02bc54d4bff8b5a12142334bfd8b5e062c4f3818e97f704340828a9e97f30b3c1704b078b622c1c24f4bf7899213342e24bf5834a12242d74bf3834e16c45f8c48f0b592fbe27f850115392fb628182e097d7167c2a7858e97d31694019808901412f9e10d823104892f9605b8b8d15352f8e084810b0b852f465e885650b592f862d3804b018d2f7e2d6815702f92f760eb85b897b72bdc2d54bd982262a7a5ebc3b30b4d2f56036807b15352f4e2b782f90b812f3e5e785d316012f4616b85be979f168c4ee89e500452f361c885a4979716b45e4843502ae16ba5e4c17b0b592f1e171861d05c12f1617085be97870f3c2094bc1831a16ba5dfc5b90372075a5dec5b903c606bc0eb4bbb838616da5b3c3e116cd2ee619c833d0b892ede2d48349176b155c2094bb386d611325d8c5a90aa210ac2094baf82f216b25d6c5a30bae00942d14b778a322dda5d3cba7126d2eae5d38938974b2e944b74ba987260eba5d3c933156a24d25d2c96b157625b25b9c40516e52e065c0894697472e044a44ba184820c4415c4b9f92a608e44aa4b9d93060a844c24a25856a0ae45128b96973705ac2d54b999572096a5cbc299052a2a7a5cac48709412e4e23f85ae972307142db4b8f8b820c4c5bc8299153d2e361ca80b90b5d2e2e2d883bb09352e2615e860105712e1e24684a0970b0fac08885ac97070eec24d4b8192862adc4a24b7f8782126a5bec2c916f715842d54b798626290c18b4b778aae163a5bac50d0a2a2a725b9c3ff154128ee51d8a9e96e300e419485a296d309c45b44b6f8ab20a442dc4b6d9482291c15d4b6b8576183c15b4b6983d20ada5b3c3e915412d96200840915412d8e139827516c30cac1f94b5f8456089c2d38b5d869216e25adc2c30592165a5acc3d3079a2a825abc5af0ae60e6423f4b55863217025a9c1fd03f62a6a5a8c16f0b552d3e18b85c0969b16c4583849a969703545a4c49b0b612d1e4d889c0938b271448d4b45938a24625a1c9c5122d2aae555880496832aac4014b3f9556200259ecaab0ffd2cee55587fc96732aac3fd4add95ba1e5a56acad50f052cde56a8780966b2b543bf4b3395aa1df2598cad50ef52aa6554875e965f2aa43ae4b2d95521d6a595caa90eb12ca6554875695b72b6c3a64b2795b61d2a56bcad70e612c9656b872e95a72b4c37c4b2395a61bda575caeb0db92c8657586da938f271c3664b1f938e1b2a553caa70d792c7655386ba959f2b3c3564ae595ca1a6a58dcae50d312b36566868896332b343434aa39546197258bcaa30cb52b2e565864a962b2b2c3244b13936618d2588c5bd0aed2c3e2de843a961b05cc2d54b0b8b4600842e7802296130a9c1878244960f0f0c06885a4960b12842d84b0388b605f2580c0290b452bfe16785ac95fb10c421a8afb82fa16b257cc5ab15ef0f3c2264af586be) (ReplayFast.packedGroup 6 0x1ee45688b3b163e2cdc3c987a70f7e2b5459787ad0f822aac3ed8bab16362e9c3eb8b811056209c5d18843107e20ec64b8c911926327c6528c9518fe326c58c8ca3158a2b0c46188c1117e235446888cd11d223944708b2111fa23e469f4d45860e0c345e44d0d93ce277c6864d43880a2a826a0c8f3099623c2614c8d711a630a447488e511f623dc69fcaeb1672248c4908d21138e257c62a4b93890a12345c94d3d85d60bc469dc5c1090e16ba69cc03b0b452b3e45e88ca958322f44674c9d993a2b0264fc837193d321641b8c8498c3318440e4ba39746208a640cc810f9d348e3da87ce98af32043ea4ad18f6a1f5263ec78d0f3d2cce59987a496631e343d24b2996522cc258ecb1d18fa2e9e5d38ba39746316e62d8c819902316662c8b3396662e965d28ad118ad2a8e5518d22994f329c5674c5d994e3172569cca715a534de6538d22963b329c58e4c7d994e31f25d3cca7174d2e8e6538ba298b7329c62d4c81994e320262ccca718b12cce6538b32974b329c5d24c57994e315a60dcca71835313e6538c4e95a3329c5684d25994e3492591cca7164534d628f839c9a67156c29e4d318ab61042697c579087934b62bc840e9a5708ec06c4d29854604ca693c2fd033d2b5e17d81ac95a72b4c56b4d2395a61caa692cad31a492c8e5918d2298bb2c8c62e4c1b98361c9a627cc4f0e4d2b3e56787269a4b306c3964d23989e1cb262ecacf0e592b465678ad098a331444d44c3b930e30ea62acc551301320e6418c5c9a43320c4ac49c592022712590c901164130a647f8b209627236c4764b1991b223b2644c8db11dd2afe55f88c4994b32944624c8f991e322264bcc8f192d317e62f8c96963720bc4234aa7905a211a595c82d10912aae3ef8aaa95bb2b743e34b2f95ba1f12592cb25165d2b5e56b8b2a963f2c945954c1b98361c32567cacf0e19313e5678c4e962f191458b4ac98c8a2b2262ecc5d12b5271e62e8956959f2b3c3794ad3959e2b4a60dcacf183531464cf8c509877262c61d4c5592c23152641c9251905271648889c49643243c4e24b45921a2d12575c90b16892d0e4848b429673241c5a14abf91562afa652c8a9157d2b1e4538ac6994722945634ac591462b12561c8a115852b0644f8ac0991322046444c9790fe3222645c87d1915325643d8c8a991b21e46464c7f90ee323264dc875193532764398c9c991f21846474c5f90be323a648c85d1921326642d8c90992721646494c8790ae324a64fc855193d32864298c9e963b2c746504c85909e328258ec851163a20d263ec839163b2c7440d4ba7963a207a555c7f515552d063f98b4097571fc45a04b3f8fde2cfa5c0c7ed167d2cf63f58b3c96771fa459e4ba397462cea630c7e516752c7658e8c6097471f9c58ecb1d0f99316e3e88b1d963a1eca640c7b7163b2c743ce4c598f422c7658e878a96672c743c74b378eda2cda59ac76b16692e965d28b3296631d9c5994b1d963a2cc25d2cb1d0ed12cbe3a48b2e96571d1c5974b2d8e8a2cb262bcc5716552ca63a08b2a963b2c745944c578e862c7658e872495a32c743944ad395a62b42591cb2315a12c7658e870a989f1c3c58ecb1d0de1306e58e86f495472a8c60d4ca7994e306a5a3c9af168d2c5e3188b16959318cc58b4c3b98762b246274c5598aa315c5d2896318b1320e6418c8098bb317462d4c8399062e8a62ecc5d1701320e641894098bb317449f4c8399062eaa62ecc5d174d320e4948c8298bb249c62e4c89991231f2645cc8b190932366468c869937326c64c4c9d993a317a555caab18fd2d065a08c94967f2cfc64b4b3d967a328a59dcb3b1949318663087e316712cc63b28b3096531cfc5944acf959e2baa58ecb1d16412b3e56789c6963b2c7458f4acf959e2a9a58ecb1d0d562c6c3378b18962f2c5c589864698a72f4c6294c6f840a31bc2db4cb7851a32da559cab318512ece5d985aa96ff2dfc2d84d1f984614ea68ec2df0b7d346e0b785aa978f2f1c2df4d19894216c25d6cbad16012de65bc85c09a2f2abc0354aa5954a011a68ac1910b5d344e0c585ae9a232ac40774d0f831216ba686c1770b59342e18985c09a1310642d44d07882a16a2682c4170b51340e25185b09a0312742d84cff88f616ba67ec47d0b5d33ee16f85be99f30ec42d34cf78046168a67ac4810b5d33ce23485ac99e3118c2d64cef88a216aa676c44f0b552ab655684ec95cf02345734ceb898216da674c3150b81339e18d85c099cb131c2db4ce3957214a2670c16d0b55337e17385be99bb0b942df4cdb883616a266cc3af0b4d335e1d685a699ab02842d24cd387121692668c44d0b55333e0ec85b8999b2acc0f84ccb83b616e2664c0c70b4d331e1c785a4998b009c2d14cc38042168a660c4c50b6d32fe25f85b6997b130c2db4cbb897a16da65cc14b087216b265bc227060932d60f382b4996714dc2998aa09963022c0478a9a995f2acc27a4a158b6e082c0f2803715dd28465088a15181532b61678c7297a32d9c1fc4c7798ee2f42655c5ab06be2be2654cadf068a075a551caa30ce5329e551867098c331844054ca598c22032651cc61101d32864318864993f218c4334c9d9106221264dc883110d317e62f88929933317c44a4c9798c2204264acc611025324e43188689923218c4354c8f90c6))) (q (q (ReplayFast.packedGroup 6 0x129c6ef4e0f885e2d22625cd93189616e2706c3bb06be335a4f3c9e716a52dee69f82ff18a6165a5efcbdf0b6134fe69f8b7a9c1717045f98b4e9c13205c65c8818974f2e9c2d64e07852a0a1c5c44b43864a0cbc5d64acf91ba36545674b4591f22d145a18d989c0b16b46098cf0997f33ac3168cbe9b332e746cc89211905380e2ab850b0b252b860548ae095cf2d14641892116872ce45a18ae711e9380607b80fb176a168a530ca6114ca3422601cc030bd633826ffc3bb06ba334a6fec5a7077635626fdc5bf040e33ea6fcc9df153536f66de85be9997166c6654a09957a2a7a535ca6b1afd2df65be8cdc9b4317041678149028e368454d8a09171d37de2e085a318aa2c5c5648c07003a2e3a559c2c703fa08840dc8ab29beb1c8c3908d9117ca16ba6f9ca9f04ce0b2c66e4c558b462c5c00d8ac89b931bb404686ee966b2cd46e44d9b84ce366a5ccc26d058a06ec5cc4a1784da0b1466e4da1828e17041678da1142e2e3a6dec2711b79271e3e584070f91320e4918c83138e31526f7cdef119137c61fa862707ed37be25a88c69bdb16b414a8b9717f6051c57d4d5f8b560f6c1b58cd09b27364c6af85a29bd701cc54d4c5592be31526f4c30316fa16526a7c8171032353c21a85ae9bcf1f2c3e48de5880e04a42d74c318b4a2fc43128c309bc7136c2c84bf787ca0f9c5fb8b669bc3278c57d4b9d93122e7461d4ddf8a6e157c6714ddd919212cc4634cf38b5a10c46794a6b87e6342429b8533152e3192534ca6914d6342261fc373187d376e56f8aa89bb3155c2dc4dd786f216b26eac5bf03f60b345e24dd398a616426e8c149180e2e3a61fc37d187e351a6e7c485090e16b416785c09b9b0d242d44dcb8b5a16fc1678aa319ba0b145cb4b37851609b415a4d7d95d235f4555c44916192a8e2d68147161a27ac57d4c29856e0ad41458b969b7f2dbc15a4a3b93e628ea5c6c28d196936366c68b8c983b30746df8c289a4336fc60e8d2094e329c46df8d8d183a2a8a58eca711b1a2c7262dcd8d14e2316a62cca711b1a3162597cb2f1555329e6c68ca698bb363462e4c1b9b1a306a627cd8d189d2c8e6c68b2298af36345388c56966736345994b3194e22cc2569cad3166d34de6c68d36990736fc6414c7d94e231f262acc1d18a9271e6df89c6990336345388c809b9329c43c84dc794e21e4a56acad50f59371667784751a1129f64f88cc494b3296453e8a9c9b8710942d44d3f859216fa521ca431a7d2b760f38adc9477291c51d4dc18b4a0d746e04cff8b5e33f43148cfe9b830c8c6694b25869216a256cc8f3099e23c24e5ccf71616272c2e14caf894a32ba56ec273056932e60a88cb90b5d2cbe56a8b2f0f622b743cc85ff0f352b4e6c68ad30e7a1cec56c8b2495cf240c57389049b7f24ec637893c983b25fc5b7897c95ab2b54538c7871afa1e226c6c66d1b1a16dc198866a9b1b19b46c685a5007e19aa6c6c66d065a19aa56ec7ab15b92c9669b8b249abf357c6c685b694e729cc5388c1c9b7b082c5e24dbb86460f441f94db98c1633726d8c1491b6136de3768d470ddd36d607a81749b6722e40db88ba973303fc5cc4a45948a2a7a6a8c5b7065a0c8c6a881af0b4531d663a85ae9b63022c5e44d25824a16ba626cc4d0b8132ee2528cba96472c8c5268d249b5f0cb41918dad8b4636ae0d78cc29b532bcc1fc4da784e207a415a4cf58b5e2dcc67a4a3994722bea683c5a91a0e189c6824da586820f6c5544d8984de36226d1c5c1058a2e5c6d14d7f9afe0fe26d1cb5505b20af26d0c5c1059e051c6264d9f96aa0ab45e24a5599ae295466c4d9d8b4e0d041b58cd69b370b2c5e24d658b4e0d0c6b24d2191ae23a447d8aeb1642248c6908c2918aa22fc4af8ac3138e326c4908ca1167220ec47b882111ca2cec46887d31192231c25a8c7a9b030f3c6c04d99923e07ac48e4d659aca335a50ac5b704e228526cbc55f1b0136564648609118d364e45c81bd11752e3669b87230e420e5c5c64d918e460e543904d6199361f4c6508d611075363e1668a9a971b1c2462e8b8d0dd92b9e479860d11e12e3638485a518ba34dc3778721171a2b9a6c6c8b9095622ea6c5c8f311e207340e385c29b1309ac54f4d8785aa2f226c2c5310a6a2a826c1c79b15e61e626c0cbd116ce35fe31183fa95cf0dfc5734d7d87aa16a2519ca33148e2a7a6bdc3cf0b5135e647981cb11e135de28e851b0b4e08a42dc4d7595e62af45ec4d6f81f603dc6b78aa8999715b42cb4d5d87a235745714a3f947e332a6b9c093153535c62d38ae900f2335c6b7c3410b4535b65f28bc09ad7079c2dc4d698a9615545504d6791e607244784d6586b60db454e4d638ada16526b0cb3b1041357e45c81b11175357603c85a2984b0f946124bdf885a16a257ecafd17be16ba6adc1a517bd31ae03a8c6a9ab3169c1a0835d19ad355e2e08bf31a1535565f985c098f71f2c63d87c896cb0cec5b28d069aa727a404b85c29aa316dc0f28bba9a9f205c61e881895db261457689829a9b1e6c08787989a9708d40ef82449a93331c6a3c099012a2a6a5eccb8517b134fe51c8a9e9a8734245668d4298d72ba40408c6b19a52e8e39180b10e412e9e5fd8bae9637099c1368a9e963f14e45b04ba599662d825dac34517692a8e62c8aa3165a2cd43c88ba51662) (ReplayFast.packedGroup 6 0x1072503c23f19be281c6038a1913863432690c5b71bbe348274fcc4d05962a7a743ce87056d375e5b482011d16369a5e9cac31ced2cd654e8bef166934866598d2115413a362d885a90aae387474685b11c1e3a142d48a8b06b20da42cd85a106ca0d7c5748bd319913a6e5ef8e9b1a113a765038cde97a716bc05780a716a62f7c70f85b11aaa033c2fc8c430aae0f3c6848e9b17a616442858a9d1d3a375c12283091789375e70f8dd69d3b0abc18582449d3716bc05780a716a6032c06985f90b46395c74d89ff1bca049474e8e9f19d22d5411a82cb139606fc54f4e9f8b460a745cb81bf13953a767478ce916aa090416582bd14562a7a6ebc1e9048216dc5f78dd69d3716bc05780a716a6395c6198c3d19de0b1c67d4e998c0e339a746c35f1c1e2a2c1ac83690b623a142cd85a106ca2ba42d485571c3a3a3274bc1210b8529fe285859114fe3082660c00d15353a362d88c430aae16bc66480af014e2d4c70f85f9019e3a347488bd30b22142c6608a9c9d2b337c5038b0a9983387c2d88c4319822da415b85b704822fbc6eb4cc186163a2c1228da703d616dc5e1832b17de13846608e9394f62fc2748c0d30bf216bc05780a716a6028c0558e571d060a7414f85c31d1e2c2c5038cfa9d1f30745cb8a2f14623332746c5b117ea10946814dd78b621094681832b1aae2fc41678dd69d170c2c1538244988710946214e89853a078415b4e878482342a742ce670b513a0e15b824119d133c61c18c40999317e46644a8b8b6217042cd8e670b51391607f8e449b8b37142c84bd18b5a1f2463d840b07d2318c5e88385151633c271cce390b453a062ab85a89cff16b42b589c69cfb34242358cee9cf715cc2858590954f16b46098567188134862588cbe966b16dc5f88a7b197d2b3e5b383fc938f2a7460985631881353e6a789c69897312c5674db39b662cd2725cd4f1c963482538cdb31896392c5384b1d9a9e36cc58e4c5b9b66316a62ccdb318b1315e6d98c56966736cc5994b299b662ca255fcc4b157d2b066258ac0990336cc6404ca598963292630cd4f18c12cbe5978d4f154d2cae6a78b2f165539e66a788209cef312c45f4ad595aa1f6a569cad30f5139d656a87dc9ce7353c4124e719a9e20a2737cc4b118139b662588c29cd72b4c3d34de19a7e0b0c6774bfb8b6210ac5a54ba78b5a0afc1608ba717f6378454d4e6981e603f454f4db99b7231ca71ec2cb04d2337a5e7cd091526318a4f2c5a313ca2f3a70ecadf1785383e2d88e1f1c1d395e2e080a71cad383e2cf8e0e983b27b44f78c329ccb08bc5f04a19817a28647328b0098cf01bc6334c839c96235c46988eb11f62bac4e28c83183a248470e8e3c9c0f079c7034c17859e2bea6c9c0d30196170a6a6c8cd11c22b9e7258ae698bb2b4c6d98d4f1896392c3d387bd0fae2e04412883f190e31745968b350f461ee43e98b3b104220ec6508c8d158a23042d788711746326c6538ac3165222fc63e88d31a46239463088fd190a271464e8ac111c22b9e47c8ae69b8f16bc0a785af014e2f02704cc2d1b6e16b2597cad50fc22cba56acad315aa1e9c70485ad1b8e35343d84e0995a62b5461387a69a9f353c70485aa9897312c2db8d93182e16e2733c5b1084a2d2a569cad31b67387c3b14c17982e36cc2d14e6593ca2a6a731c0310b852d1647288cd11fa23844e28b449cc32ab42e24e5f973a314272ecb17003a2b224e9c12f13a604aa72dc0a718022d4c1668cde9cb31f845c04d9591ae23a447588dd1b2a23425bacbef16ea2a7272bc0af180e2a6c72ac2cd169d394e29c8427079e2d82723cae91c8d2c560428b149ca30c946ff4e4f980e339a717c5a70a3238ba726caa914c63412725c91f03d62472724c5b11b9e340a723c35f1735391607a8a9e9c870d041e88cda947f28fc5ee4e219c4216a2720c5950c5e165a71fcb71065e169271ec8cd1672239c47b4d618b42163a4e3c5af10de271c6b04caf858616fa6d6cc3f198d34e669c8dac96eb2dd46574e3b8b82288c1758c4c9b9b2dbc1468bc31b9a16e271ccb010ba633da548caa91522336a71bcc3f17e137e670f8b48941b28645068df89c6b387c5ef8b4897e706945f985ad092217026a4c5ad179232c46a44e339c420f3c5864d5597be2d24681862b1aa928e670f8d02947728ec51c4e318c0633825dac5a907a22ed2717c34919ad282e5cb8c4d141633a2716c54f0b2d38ae10082070b6e0cac2d24e2998522e5c30782ba99cb33043118ce49c4f00542e14e258b4a304c6634bb18b520d245d84e23987e2f224facd1514922f0270ec8df1b2a237267ac5af150615c467a4daf995a170258fc3f3163e36ba6f5c0871bd5387e70f8e1d0b4934ee17682f31a7528de51b89f5153d311e6238c069b5f36bc2db4d219896348256acad50f85371e56a87c095a72b4c6e34e2187be168c08083dd0b55387e06885a7077e16c270ec3c30b612a8e55185aa96cb2d942d44d439a8616a2706ce0d0b4d285e50b85be9bff37fc2d24d51865635426b8c0751ae136966d285a89ab711646ad4bb5976a16a26efc3d91bbd2e661458b989807300c2d54e1b987a30ca70cc54d0b1d2b3e47088e3159e237a70bc23d19cd38562438e0a995b16fc1038cac9c270b3c69f8c729c2333a43028ce69c1f383c2d84ddf8aa6)) (q (ReplayFast.packedGroup 6 0x350465f887118522b8464a87b117a2328c3dc87d70fa639b472c8b3b1ce639e441f883b190e328463f8c9b158a2b0c7378e7711ae234c64488eb1906240c11481e71aa2136426f8245188a0fec5e78e1f019e08e468187070916117462e8c2517e2237c25c8aac98531f84735873d174634dc5968db30f461efc73a8bab1ce2210c5978c99191e32945cf85bf1a7e37ec3838ca7165231f43dd87d91cb239cc41f8c871916328c7368c29120631fc5628e6f11ae32246418e771586326c650883b1cf22cec62b8c5516a633ea65fc5b1084a16fc65f8cf119bd392e63f8e271c9530a62df8d3f0b46381c6148119023a33ec5be8b0119862d4c165801903762a7a553ce03089620c43f08b6506be16c42ab8bc3084a111c70789a7133a16fc5a3835906d2110c73f8c3918a22e745bf8c430abe34fc54e8aa710e225745cf85bf1bf6297c1008cfa94bf22742d68c271cd61cf45d18d37165a36cc3d187bf1cea2eac7388843165e212c64c8c8f194a30b43838ca7165231f43dd87d91cb239cc41f8c871916328c7368c7f158a39bc46b8c89153a0cfc2d884250b6e23741958bef14be3a4c4818e4b11e62fdc26984d51c0a29e46724aa7954e350a5b2cb650b5131266438c93109a20ec6138e7918fa2b4459d4b659c0616fc2d88c431d012b862d8842518de380c2df82071c56297c22588310abe08042db8c450a6631ec56a87b106be1cf40fd81fd15c234dc5968db315a61ef43eb8b411ce2210c22383fb0e0e23745bf895d0aae2e7c44e8e0f168e2cbc4ce89a706d20d641b28871192e1f845e18a6914c22d946528b81067e399c6248aa11ce6166c58c8ad9107e30e46488c51192a2e747438ca3153a39b455b88d516a638244748c5511f62ccc62c89c50f722b446918b3b18c239e441e8c9f1926323464d8ac5158639bc73b88d11a99297e2d883b91a06297c5f84e8795aa1cf469b8b2d1b662b4c3de87d7168239c44218b2f192e329446e8b811ce620fc6488c95194639b458987070b6e2e7c7438ddd1d26329c46a8903165223a45908b3111f61ee457587d31b322cec59c8e7911ee20ec4728c9311a231fc713cac51cdd3a4e26f84e51c3e3a4a6a6c5b711ba31246a64c2984e63a242d18add0096079c61481d3056e03cc67b8b0b01a6032c14f8e269d0316fc1678b7c968b16dc46e8ddd1689380e70185be95c31c8c57087209c07380c2d44b7f8b6216845bf4d4d91ca3532701ce0317be16c41b483590aae310c7408e7b153a387c7248d209d0316c474085c10b36399a740c5af079e3a040c98cef187a17d42ab8e0317be34242d88e1d14ee383c62183650b460da41ac8ae91b4e377c285859118a6031470f80d30196355468f8ab9159e16dc10081e91a96398a6efcbdf1b4e16bc2ab83cf1a12064c6778c3d0bea16c45e18a771886168c54e80c51c3e033c06980cb1aaa340c6ef8a6b040207a46a5824504722a4c68f83091789347e2d78d0f024a379474f4a9397be155c1e78a6b1a1229b453385af187a0cfc19d8ab9036a398c2c884d709b62a4c5dd803d188a0fec22a8a8d161e347c699843e95270cac5f78ba516c22fc454984bb06ea0ddc7304e63836a2ae42d78bdf1a12314c5678d0f177627fc0938e6294d716dc1958bef14d62fc42c88a7b09c2136c6724ddf97be168c09d8119023a330c5808ddf040207a46a581b3188e09126efcc3d0b6e377c5f784a9159e378c7494da78b62166c72085991609332e3e481850f961f246f3817f024a3a7a701c5b11d0216a42ab8c431c06332c2e084251b4e11140b28cf119b9369e2d88425079e155c70f8e7d1a0529de2888d609c0716c4701859b0b4216a47408e0f06d20d6453b4b3783ce2cda74bc7cb0f92049c74b4b69967639e253bc5c10b5e17d40c985b11886155c1e78425178633bc684833b067e30f453b85b716d208040f48da7018a375c584824519be0c445148d0f024a313253bcc3d1a1216c45e18ddf06562b3c2c8850b09ae138426d8a9d17de387c0678d031d262fc45368b6906ea29dc53d837705423982567c32b1a12299c54b8cb307fa2b3c57985ad059e068c5814e039cce16a2749c5b706563a4c6724e7f8b3616b42468e7f1c06271a740c5bf0b623a0462185a899e316c463b82cf1b9e33c47244e818b623a0470e83690b622a2c7468d3f0886157c74285a906ca168c1af8ae9199217e45be8c77059e373c5ff8c410b5a2c1c1c38385182615fc55b839916ae120c72d8b7303fa33345468a8f036607046754cbf840216dc63784251c56350c29983fd151e32fa742c5b10b52155c70e8e8d0b6216a4621835f0b5e34fc5748cc9015e029c5a98d1c9d1b0d641b485b11d1a3a145ef85a90aae310c73d8a9d1c3e39245ef8d218aae0f3c6848405178a31bc1008e2b1a412a9e2d68485154d3a1e376837d0ddd34862ab83cf159a3482742ce8d0b623a142cd85a115160d641b48e0f06ca0d7c57485a90aae39ec54e8e1d1d0e33224e4c2cf17893a1e70f85b11886155c1e784251a0639245fa84851d0e39f40b48cdc9d0f3a1c14f85ad1d12032c0698ab50b4627242e18a0717c600bc08f49c9815a02944e48a9b16a63a7467b4a07879e033c2fc8e1f156a155c73d8b0b140e2d3c6298dd70b2216dc5f7832b1bbe2d842548bf10a6629ec5b98ce509b6) (ReplayFast.packedGroup 6 0x31d60d98c74969b10945a64ac3993632145618c9d138936ae01b8daa9b6336c42d64db38b7224146c58c82965b2cb46d94b9d9a462b045ce8c9c977b049454f4e3b884a340a510ca211c75278e2dc8557068a29fa5cecc61190931f613989c896532ca463e4b658b7e09cc6fd4acd8b7e2b342d88bf51c3e340c21285a89c37386c2d74e558b820bbc72a4acd8b522b345b285b9173a08bc2d883650b46012c1af8ae913c62ef42db83cf084a31646bf8ba71c3e340a5d3cb93090a11542d78de1032e0c1262ccc590b7208bc2d885a300962b740f38bdf177e387c5d38d03172612142d781971cae39924f1cb9d16ca0a342dc4c5998b216c2566cae906ca2d945ce8acd17be278c5d385c093c7278c574836516ca2e742d485ad059e2b345ef85b9045e16c42d1804b079e394c0f3828d18860af45ee8d51052a06ec1fd8bd919ba2bf46f049e395d20d945b28b9d159a2f7c2dc89e3174e17024f1cbdf0b46012c4f18ba78b62387c7078b4c93c72f7c4f18e1f174e340a4f1c5ad059e168c08a811b022e2bec5d78b011986278c4fe81b9180e2de46c44ba78b5a0b3c4e48dd519ba08fc5bc8e0b05da2e9a566c5ad0b7216c45668b8d0b522fec2e08e53859e16c421785b9045e168c0258e53079e16dc5de8201035e0a4c1448bc5184609a41f98b1f153e00f453e4b8d971a310c2d44acd959a3a242d44bfb8b6216745fd4acd84e62e325cec5b1173a2b345ef8ac9090a387c6814ac9973a2b345b283690b5216e42d88bdf188635441e78b950b82387c06785ad059e33745e28ac918de07f40ae8e2317e13a262d8859f17f52e565ca85b0959b16a42d88acd0b3e10ac5a64acd973a16c45b285b906d20d945748425159a17045cac59b17292b362d88c43084a0f3c0f38dbf1a122b3415b8b371d1238a470f829f080a16c462184251aa20f3c2d1804b1a063924242846b1bda2e941fd83f30b6e2a3410081af1b262dcc68e8cf7150e05a46774ded986a37b45644b9d8b622e742cd8e670b512e762d783650b462d942dc804b15d20d7c11485b1134e26742e08b47187231445ce8be1015e029c5a98b7f1c6a167c2d081e7048a301c5df81b916de0ac466685a91a7e0f3c74d830917892dfe2e085a90b5e168c1148be1015e029c5a980ab0096032c06985b118b2310c0f38cb5056e3a2414f85c3084a2dfc1228e8b1612301c7478e949aa338ac6a84b9d8b6216bc2d483650b462d942dc804b15d20d7c62c8c430b822e740c98831165e1f845cf80cf0e0e032c0698e1f0e7a2e8c69b8b2d1b662b4c438889d120a0da471b8bdf1c6a340c2d0895d079e2b246168c27194e1e8c59487bf18fa39d43dd8bab0fb239647388e73108620fc64b8c91194a32546518e6d1d021ec45688c49167631fc73c8ac5107639bc46b8c8916fa212c5988ca113aa275c64d8e9718952df6167845916fa33ba740c5c11baa20c45cf88710b5e168c09d8119023a3a0469c8b011986212c46e81bb0372321c5898ccb18fe1f4c5628b3b1cde39e441d8ca119362b0c73b8c831ace33046c54ac98b5a0b3c5e28b7d18de07f47158cef17e230fc5e54b31965e34dc5968db315a61ef473a8bab1ce2210c64b8ca511ae32246538b2916621ee463e8ad1167639e441d8ca119362b0c73b88d3190623ac47988f11582071c64e8ac9190a316c6304e818b82116474083cf19dd38de5b285b90b6216bc1b285a300962ba41af85a918b21f840c988310196034c0678e1f174621c4482873d06d238dc4ae85a11ccd31662cf8bfa9c6f2cbc2e08b9f0e0e34dc5968db315a622742d885a3166e2e7462181e7199638a465a82b715aa397414f8bab183639c459488431662325c3df8ca50fae2e04739883f192232546518e6d1c6e30b462c87bb0fa62cec73c883b192631fc5628e6f11ae32246138c8118c2327c64d8ac31cee234c64188eb11e2362c56081cf193a2c2c58e80f30f6138de2d682cf02aa2f145e48c6f03fa38ac71b4c4b9a462b0c6308e77190a234c64e8c4a945b28b46614d139a2627e45e049c59cee234c5604c4b91d62b026c9c00f002a364a58bc29d03c20af2564c5a315922c5c00880170b852b0656088e7189623f44e24e5d9cba168a4e2c9c515cd383e3158d0296cb16a42d88b650b82166c7334b6596ca16c42d48c430b7d2d962d48b651c1e16c41af836515d2155c7018e831cce0f3c2128e1d0b0a166c67783c3199216fc6578d031d2216bc7248cdc9d2316c45fa85bf05de395c0fe8cdf1b9e3a6c7484e839c06155c5b28e0f0b620d7c1b28ae9088a11042218e67084a38742cd85a1078633246818bf51d0639f42d74e838b7e08ac1778e5708de07f41608cdf060a2c2474d8e829c07155c5b28197060616bc70184470886157c65f4e0396ca066470183cf19dd380e5b281970b5e06642ab85b10882109473e8e1f1a052d962d48b650b6217042cd8e6696cb2d942d44e5f9cbe30e25b2cb650b5a16c4701855f0886109473f85af090a33d46818b67070633ca73fce0f134e380c4ce85bf168e0d641b48b650b62110c73f8c3918a22e742128b7f12ba155c70e8c430b5a309c7358c2d10962e7c44e844b10622cbc2af84471a7e0d7c39e836515d22e8c69b87e117863424596833b067e36cc3d187bf1cea2eac73888431932323c6528aa7156e)))) (q (q (q (ReplayFast.packedGroup 6 0x31ac2d58d731b76064c2d78c790b5a121470f8d0298f316fc2d582c7058a35cc0ac859b0b82064c2d782cf18f231bc10382dd1c56387c06180d3017e08fc6818bf11c16355c5fa84851a860a7c14e8d4515f627cc4fb8d531a8e286c5524c798b5635cc2cd85c10b7e0b3c1628159032616bc2d48bc5184609c42db8e1f019e16941958d1b18f2340a635c5ab1ae6064c2d785bf04e631ac66e8e1f1c9131ae2d58d731b76064c2d78c6b139216b42428e1f1a0527262df82db0b560b146b981590b3e09cc2cd81930b5e387c4e48d03020a31e65fa8c7898d716fc2d58d7304e6064c2d78bc51c3e39226ddce670b51346e1fa83f307a635d26b9cd731a3636ec21285a89b7716ac04085a300ea16942df8273184636ec2d44d738b56346c6b98e1f18d631bc67d4d739ae6314c2d58d1b0102168c03a85a500e202145748b4106462d2c5bd859b092e12642e08c6b179a375460a8c1118de296c58a8c1f048a2adc0f48b4696f716ac2df8b7b16962f7c1618e411ae52d2e2d58d1b0b7e35cc03880851696166c2e08c110b5e387c6358e4918de2f125bdc5ab0b7e0b0c69f8d7318a638b42d44e419a7e314c7208b7b0b72079c6df4d1b819e16942df8d1b17da38842d4842516c52fb65f68b9a9a3735cc0678bed1a36387c2df8b9b19f633747108c6f1c562fc42d48e67084a166c68183fb0b82117457f4d1b9c3e16fc2d58d1b173633ec66e89ef0b52388407c81fd0486290c4f382b7057a2f7c5b78d6f1bb6332450e8b5093cf16fc2cf842b1a022c1460485af13ce17025f6c0cf0b4a16fc2d48bed1c4238042128b629c0316ac5f6815b1c4235cc6298d3f0b7e0b0c2d48e2d058e0b1406785a51c3e399c212859b1a0617045fa8e011a862ac44f580f50b4636ec19183fb151a35a456d8ddb180216bc7248c79890a2bea6a1c5c11c3e16fc5cb8d430596392454f82f50b5d350e6a18bc49c0317040788b970b82387c2df8e011a0616e47038c790596366c6a1c23f1aad27262e08b971c3e16fc16789c9047e090c6a18b8e97db16ac2df85a9058a033c2d28e1f161a2fb461184251ce209c413385b71cce0cac1fa8b630b360f4c2e089e30b5a2d9c7088abd18752fb62d585bf161a35cc2d482c7058a387c73384250b36340c2e08bf517da16bc724848519bd350e6aa82b697db16fc16389e699bf16b46d08bc49c5b167c7164e119c3e16bc2428d03084a16a24f1c2d9058e0b140a38149172e301c6ab8d03084a16a2738c2730b7d279e0a78c119baa30425a8c5bf16a2279c67d4c6d8a7231b26b9c5bf168216ac6b9859b0b8239c45748075010230542d285a30646278c70f85f919a62f34637824503d216dc2808e110b5a304c55b8b15059a339c1558cde93c716ac73880750b4a02042d18323168235cc2cd85c1182a2ba42df8d3f0586387c2fc8cd3179a31bc12281e903ce16dc2808e110b5a304c4f185a89c2317041678e1105562fb2738cd730b3616fc7388d431c42033c2d28a310b5a28ac60e8b63084a16a260ece1f0b8216a42128d0317ea121460e8b9719d208fc67d4a318b8216fc2d582cf16a231cc50b81fd1c9d28ae71085bf0b5609b407c8a2b146203fc6fd85a90b4616942128bb5157216e4548822903ce32a26a1cb9b1ce335cc2cd85c10b7e16ac1638e7102b6350c16785ad1c3e16a42128d031c92395a6a1c5ab1ce2056c2df82c71c3e350c2d484251a06121472b4d439c3e16ac2df82c51ae6166c6a18aa31c7616a26a1ce1f189a2fd468184250b512f0671085bf178a2f041008e2b047a2f7c08c85b7057a0fcc5b785330a6e350a738c5ab0b7e35cc2cd85c1161a39c470f85f91ce60b3c2d68c771b8e340c21285a898ef35cc2cd85c10b7e0b3c2d682cd05b631dc2d58cb9058e0b145a08c071536091455b81eb03d2079c2db85b9065628ec0a685af090a39245938c41180a2fbc60983f1197528ee2e08b9719d216a471dcbf51c7539ce70f85ab0b7e0b1c1628d730b36393c2d68e731b8e340c21285a89ce716ac6b9859b0b7e0b1c2e08c071c16340c21285a89c9f17040a48147172e393a738c0cf0b4935ce73385a8968f2fbc2db4bc1978a08f415b4e578b5e16fc5fa848d1cae2f026e3cbf5090a371a74cc5af029e053474c4b75953a0d845ba4e5f9cbe2d1a61ccc39168d3a666038e989ceb1f5c73a4ad38f462b4a6f9cdf30b7d39e62b9859094172a6c0a68a0a96832d042d085b095732ae407f8b671cf2168a6f3c7cb0f92379c5de4b059b9e2c126e4c6ed0dde37246b94c3b829a2a7a72fce5f0b812bb65768a9f1af230ea600cdd51802332274cc5c1172e3a645c74bab858a0b6c6264c6b80ea31ac2d24b419cce16a26d5cdab0b4536ce5e98db293eb27d458d4e759cea2d0256acad5175539b673a8baa95a72b4c3df4e6b9cd61ef2563cac71cd92d065a08e7097572eac7384b3f967e39ca5c0cb811ce5372e6e585aa94ff29fc2dc4a0b941617024e4c9c90b7d38f671e85be943f287c51d4c4f9c3e035a526cbdf027d332666485a69b7336e42df49e593ba2792708ce110b81366e6cd85be9c33146470c4e7986460fea6cac8e91b2a237a59ecb3d1cf1328e6518e6c9af335e46414d239652348a60dcc1b149a313a6c3c08f1b0d2e1e5c385b0938b16a4682861f1a112a862a485531541) (ReplayFast.packedGroup 6 0xcac68d4de99a2e17042d682cf02b22f246b985a7058e2e0c2d28cb117ce144c6f48c5304622d3a68bcd171c3e383a68bc4250b5128ce5198d17058a16a468c859f085636ec54f8e2d1a02081c5c185a49a03387c680848d0b5a0b4c5e24e2d858a345c6dd8d3f0b520b0c68c8e2d18a6280474f85c09b7734fc2d482c31a32153c2cf8dbb1c3216e42158a41149637944e285a303ce302a68cc2c51a2e16a450084251a3233fc6b44d199a7e0b0c6b985a70b5234645bb85b9058a345c5198a01084a274c52481851ac5274e69f82c31ae6169c2d48d1916ee16e44e982c51a2e28cc500842502b212345238b5b03ce0af25adc5a9058a2dbc1438d0916b62a7c2b48abb16b1291e5238a1f153d29262e08b971d3e29040f382bc9a330b1468b85a9140210946b985a70b3617046b48d291ac616e40c281e716da2dbc6d14d698b82101c6f285af030a3a7a4e9c2c51a2e16a450084251ae6169c4e98407080637942d78a9f030a2aec6b48d190b362db42e04d199c3e34024e9c5a9084a28045198d1705860b146b1818513a617042cd8d1893a735cc2d38d290b72079c69f8b97057a2dbc6828b6d0b3634041d4858e9a5316a42ab83491a09358e50085a91a2e0b0c6b985a7058a34fc0cd8d630342170469489d3149229045b68da30aae35aa500c5a91466345c1618d731a7e2fd4500817f033616bc0d0819d080e34a456b89d3026229245238a4113a206a40d582cf178a27cc15d82bd17be358c70b49f38b5235cc2d3859f0a9e2fac2158d0507523402519ce1f14662fd42d484251a0528ce1628d1714660b644f98b550b52109467f49f394922c6a5d0cd770a3216e40f38ba1048938666b985a70b3e386268bc165106605640af816305860b1c69f8d1705ba0b644ce8c230fc216a469287cb15aa210c4f98bfd120a16e4212879913f62ac45978d730b4e1cec4d3889d14462bec4e7859b0b42167c2e0895d1cbe2e7c13982710f6216dc46e8e6b181a1f5c72e8bad17022c8c71f883f165a0fcc6f88c910f460f4c1f283e907ce323c3dc8b671ad232943e98d0716d220ec6498c8b19462c4c5dc8e1f1a052ee6242848b08be21c45dc884b1c9623cc26888f0939f387c5a44a238b5234943e587e113e61e645118d730b4e1cec4d38bf5140205fc2d78d63033636440d0819d1a6e34a456b8b2d025a1e8c56989cf13a227343eb81ab1b162e0441f8db71c3e34026dbc89d10de2b544218c91192a328c5978c97194a17046b985a70b5e364439d85a10b3e257472f81e7173e09cc1388be70f6223746db87b916261f4c5b4883b192631fc7138c8317a6326c6a78d23109a329c50587089a2f16a4692842514460b0c6b985a71a7e345c5fa8a0102fe358c0cd85c1034206746948ad7025a27440d582cf178a081c2d283bb1965345e2d48d2513e62ff42dc842502b2345c5c38c1719fe17025c1cd731706169a67fce1f1c1d345e4f989fb02b2058c16d8d1715f534962038d249a2f35cc2d38c6f1c56081c61885a506e20eec1bd83791b420d8454e8ab716a6345c0c183970b5e101c2b98cfe970f2f142d4815f084a29144fd81631ae6169c5c38a0319fa27640928e431759280e50189ff16d529166b985a7077a16845a449d993b2291267eccfd0b5d29162d4842513f629125c3c59f1c3e2d2267ec4851c3e340a522c15902c60b0c6b982c7148a079c67e8b87149a17040a081431baa2f9c6938d2b1536066c0c18d1713d2027c6274a45823a33f60af81631ae6169c0f38b870b82387c5a4859f196a2dac6df8b0903a2075456d8cf6970f166c5c34d9591ae36526b1c5af090e16bc6b985a70b36358c2b68d01074633f2505cd730b4e0eec50b4bfd8b5235cc2d385570692341a60bcc170b592db62d48c4d1d3e2e5c16c8b6d1bca29045ef8d05057a0d246b54c338b5e30cc5fe8a0a9b7734fc6dd4c2b9856291415c4a37946e2f226dac1531b693926681846b1a11383e7078b4899672fd46814c7986460cac2d185b7007a2bc25a6cbf51a052ef66f28bbc9ae735cc2d08b4d0b512f2e2d68cb115362f2c6d88cee9ae716fc2d48d7318f2310c06785a49a47328464f884d18c2309c6914c79819e31e2582c2070b7d31e663c85be9c4708f415e4cc7998e35547114c7998f216a45828cb30b5e064c6b983cf0b4a2b347248453197210945e28cbd0b5a387c73385f90b36340c2e08bf508ae0b346dc8bcd0b6e0c8c0f485a3048a00f41848c75177532f65e282cf0b82166c7334cb39ae616945668e1f1b412c166b985a9079e16945668e4908a6109421885ad160a2f142d28d73159a387c6d04e499ae616945668e1f1b42392263ccc790b7d2a862db85491542138c26e8cb3197a2a3c1fa4c79819e35cc2d28acd18f22bdc2d44c799ae616945668e491c3e36866378e2b19a52d8622a83f89b7336e42d24d879b0e16b2697cd2f092931ae1008e2b18da16da6dcccc70c422f32724cd3f19f538566e78e14987b30f42d74c03886233b26ddcd770602163a6b9c5b10b7e16ac6b981930b5e36ec710815f1806387c06785a51c9233746118db918d62d842db4a17890a340a601c4250b512c161678b050b361702635c5bf04e633726ddc5a9084a16ac6b98dbb0b36064c2d785bf18d6387c7248d0317ea12142d68c0318e6285c0fe8da098d7)) (q (ReplayFast.packedGroup 6 0x16b42428e989adb35b42d74d858b5214c46c28b5914c20fea522ce1f169210942d44dd1828e37426bacd7519662f2270cc2c31ae6169c70c83bb1a7e29142dc85191a2e170451982c71c9a16dc1388a7f0b5234a45318557069216446298dd5152d29fe21285a89c9b29142dc8e4d14fe10942d44a7f9ae6169c531cd2914c62eda726c2c31ae6169c70c83bb148a16e428c8d1714660b1c69f8e4d0b5234a42ab83490b22295453f8c5316ea2ad454b4e4d884a16a270cc5a91a2e170469f82c3058e28cc52285b90b4a081c70c8bc5059a35cc2d385190aae0d242c88c53084a393470f8a971a0938665228d171c320aac16c8bf918a609046734bf9858635cc2d385b90a3234fc2c885570b51386652285b91c32155c2d44d578b822fd42428d571b62301a6c1ce1f1a0538662d282071a7e0b0c52285b91ae6169c28c8d170b820b142c88c531b36227470c879b0f322e1454f8abd184e360c2d682cf17f236f46268c230b6e2fd42538e1f19c60fbc6814e199a7e0b0c52285b91c322a0413987b104e20b644d38d171ae6169c28c899d1cbe30e4628859118a635844ae82c71b22170451987c902ca20cc61082ad19ce16a45ef85b70b4e16e428c8591069229fc3f08d291a6e21c423c886e984330842d44d378e7634dc5968ad31cea210c3eb87a30f721f4c59f883f192232546518b691076324c63f8e271b2a23745978c8f194a2c4c2d282070e122e7c1188c071b92329c6448d2318aa326c5e988d3168a387c6b24c219a7e0b0c52285b91c322a0413888dd0b6e09cc16c89a71a2e35cc2d38519133a397c2c88c531ac20b1c6c889030b8228cc0b28833069210946108a950fc234a45db8adb1c9a2d646f78e5d054a339c1198e1f152d39763d8895d0e1216942e08b9f0f921cec5128e5d1c3e336454b8477140a21c46e48a7095030b0c6b985a7148a16e428c8d170b82375469f8591150216a46948bb714c635cc2d38a450b720d2462985191a2e28cc1638e1f152d2a0621285a8952f2a5c2d38a5519b22a0423b8a510b5e2c445f2857b0afa34c469a840d14a60e6a522c5a9084a0b0c6b9873b058e169c68b8a451b2234dc5968a890b822e7c4ae8afb14661f240b28833165e269c6138ad30fae39d442187a31bea169438383bb185a329c59487bb0fa62cfc41f8c91191e2e0c63782011c5636844ce8dff11ba30c41b08e5f18262adc5a98c5519022cf441d8c9319162afc6b985a7077622745058d03194621c42308b1318fe212c3f08e27194231846ca8ac297072bec6fa85a5185a0b0c6b985a707761c1c61382c71a2e29146c88a8903ce16a42e08b9f12ba28cc3e48165106605640af81630e76269c1628be7170637f444e8a0b1a0626744388bf51cbe1f846448c551b1e37da644cd37165a2b4c73a88430fae1e8c6538b290f761f4c59f883f192232546518b2f191e32945b4883b192631fc71388d7191236546408c61193e326c5e988d3158232746428b1d109631f43d84b838f92309c6b9873b1a6e2cb45698e7510862cbc3eb87a3185a329c59487bb0fa62cfc41f8c91191e079c4c485c1173e257461c85a7134e35dc28b85190a1e09144828235046e301c44e8b8314162abc6528587133a366c4388a9d18a2397c64a87e115b6328c5b485a318aa20ec6408c9318c231fc64f8e271936235c6ca8bd31912234c6418aed15822d1447988f10032327471c81cd1a222c740248c2f0f6137d657d8c27058635cc39d82c70b4e345c5228d911a6e2cb43d18165106628cc3e48ad31cea210c3eb8a8903ce26242d485c1173e257461c8b2f02be058c4d382c5040e37d46bb85170a32143c70f8245120a2d246818c07113a2fbc2c38485155e212c3f0899d1b362b6c4388a9d19322e0462885a318aa317c64a883f142a306c6528ca3190e37745948c7f11aa1eec7138c890fa636544688b691076328464d8bd315da2d1400c8037175937d65228afb058e0b0c6b985a71a2e364454485a90b82058c4d38bef10961f846fa887117d2267472f4df595f6121470f8d0297df079c1038bef17f209cc6fa845f1c3e340a6fac2cf17f236f461185b71be22dc41958cd49b2317043908d911bea16bc11982cd0302061c5a74be982ca20cc5978c5f14661f2456a88431932325455f8a45040e22741638d170b82079c5f38dc915f6309c2d48b9f12ba35cc39d82c51a6e2cb456987a30fae2e0441f8c8718fe2b1c5f48e271652235c6ca87bb19121f4c5b4883b1942326c5e98bb511a61ec45ce4be98b8235cc2d38c1b194e2fa43848a9b077637f41668d0317ea37da5f4cd731836329c62a8dfd0e112ed668b85c1148a2a240f3820717ce16a45cf895d02be058c6b985a7058e0b1470382731baa366c54d8a9f1bd22ed46fe8adb17d236fc44e813d027603346d94de98b4600d400c8bac951316a4215859f1c3e2d22522c5a9084a291257dcafb17ea387c2d484251a052fbe1038be719612bee57d84250b512bee0f381591a2e17042d682cf179235cc2d382c715f62f146bac2070b4a0eec6378e2b1b4230c41b08c3e95f7308c16e827304e216dc57d85a89a8f09c42db8273184635cc2d38d47196216941dd832b179a2d8c61883f506ae35d45f78a890a1e39e257dc1591a2e17042d682cf15f62f2416382c51bd216845f38cb10b4a) (ReplayFast.packedGroup 6 0x17046268b4f01ea2d0c6034e259ae6169c629860705ee30442c8814f0a2e143c71283ab1b862aa2712ce251a9130ce70f8db91a160b0c522859f0b42166c2e08e19058e0b1469f8d9b1866314c30382f505ee2a7c0a685a91aaa16e40f38d110b2235dc122823306122f14611827304e210945b183f30b6e34242d28e3f024a319c66a8d03141a11cc68a4d1196de152c2aa84251a22308c13983f91b522d9c60b4d11978a0c1c15e4c338b521094522859b0b8230cc6888bc5059e16b42d08dd50b52387c6dc8d0b0b3e38646b985a7058e0b145a68bb70b72079c5018be715362db45b7854b0aaa36fc5128b171a06276c09289fb0246121466d8d1315be0d0405a85c313da168c4ee89e50b6e2c040178e3f18c52db62e08d09024a2db2688c5a91c3e36e4522859b0b8235cc2d382c518460b641398271084a0fcc2db8b4d16c62edc71f8327189a2d3c2d285b913f627b4119823118ce2eb2619c5a91c3e36e46858a450b36170416382c51866308c16c827304e210941f983f90b6e2d341938c4d169e168c0a68b85180e03d400c8d10986716a42128a450b3617045e282cf0b5a387c6dc85a11c3235cc2d382c7058a2d345db85b903ce2f9c61984851a0535562d48d730b4e10945db4a259c3e29142cd85c10b3e28946aa8da29b73387c6858a450b42166c2e08e191ae60b1c1628db9040e366c5868c07155605345cb8a9f05ea33a45a684250b512aae6038207155616a471785b903ce09146bb8d711c652aae7108ae915552c366dc8d0b1c3238840a7806f161a0f3c2d44db99a1629142cf85a10b3638646b98db918d230fc5a68b6b029e284c2d44b6b8b820b1c6088c070b4e0b145a78ce905b62dac5cb814d1afa16a466b83d11c5e2b7c5928cf70b7130fe6348db91a1629142d0859b1c320b1c1628d55187e38546814c3f9a1638640a785a914270f4471980730b4538562e08dd5180e304454d8b4f19d2385416d82af172e09145098d1298d310942d44db99b7210942d44db9948a09c42db85a504e60cac16c8c230b36386416382c51a062fd474c8d7d1b72334c63485010b5a30fc5e44d0b8b52109468585ad0b5e121470f8d029a17342c71482d905ba0b0c522859f0b42166c2e08d730b4e0b1c1628d3f1546051c7278dd116362e5c6298a3d0b520ae45d081e71bb21642551caa3084a16a2551caa3148a166c2e08d47182e387c6594d478b5e121470f8d0295470b0c2d78a451c5209cc13885b705ba308c2cd85a10b820b1c1628d3f154616e40f38be70b5210946a38c0d1a36168c1958e3f0b4a01e466a4bd997b22e141438a2495470b0c69f8aa31ae6169c28c8c530b22155c2d44aa39ae6291471482710b6e09cc16c8c230b3617041628aa30b4a0cac5aa8b97170a37c42d44b558b4e0eec5aa8cb3084a16a2551ca451c520b642cd8aa316aa387c65984250b512a8e5228e2904e216dc1398c230b36170470c82c5172e2e142d48425181a0fe42d180791c652f262d685c11ba22f22685c2c3148a38a41598bdf05b20b742d785a10b3617046b985a7058e0b1469f8d0b0b722f9c5518d570776340c5058e990b5a305c6a38bc89aaf29142cd8e2905b20ab41638bdf0b5e16946ab8d829547387c6aa4d0b8586291471482ad04e609c416c82dd184616bc2cd82c71a7e342c70f8d549a1735cc2d3851917be16dc2e08d9f1a16314c603859115460cac5578c7115412a8e2d28d571b052abe55785b71ae6169c1dd8aa30656282c5d48db1166938a62d78d730b4e38a45728e23178216e41a485a897830b141618d730b4e29142cd859f05b6081c2d283bb1aaa08042db8c6f1ca2168c5e08adf0b820b1c69f8bab180e2d4c5a7851909ce374a5e0c5c101ea2e5c5e08b8e97570b0c522859f03ce081c2d282010b6e31bc6b985a71ca2168c1dd8d5505b6166c2e08e19058e0b1469f8b43172e2eac15e8c5316de164428b8dcb198e36b25a1c0730b4a054c00c8b0d16862bd25a9c5b903ce17045a98c0704362d3c6858a1b0552333a711ce2917be16bc5e28dcf1c3e340a572ce1f15ca2f142d78dcf1c522f7c6814ae59c5216bc1038dcb1ae6169c10385a507762b94551c5a70a2e0d8466b4ae59ae6169c52282070b4a0eec63782db0b5e38a4572859b1c320b1c1628cc71b5b16b42d285c11aaa37445868bc915d236b2663c5ad0b4a0eec637815d06be331a6e5c5a517be282a572cbdf1c422b945b78aa895cb059c0b48a450b3e166c2e08e19058a2b945fa8dcf090a372c5518b8f1c462f12572cbdf1c3e340a714c5af1c522b942d44b6b9aee14642dc8b6b161232d2572ce1f15ca2f146e784251a052b966b985a7040e31bc10085a50b6e0eec1958ba915ca383428c85b91aea16a2706c5a9058635cc2d38a45040e16941dd8cd715d238342d682db0b36386416382c51a7e35d42dc85570b22314c7278b0d1c42370c5544ba98b4e143c5d44e298b5e0b0c522859f0b42166c2e08d730b4e0b1c1628d3f15be2c945b785a906920d042dc8b6b1c5233dc1038c6f040216942db83bb065635d46698ae5075639e26bacd730b4e291410385a507760b6c2cd85c10b3e0b1471482c70b5a10940a38d7499ef168c07a81e71baa2f9c5e28a9b1bd62c2400c81d119ed2b962d283bb15c92c9665a8b250b713a6660485c11ba2))) (q (q (ReplayFast.packedGroup 6 0x34346874bdf8b5210946dc85ab079e33445548baf145938d671a8db90b5616145ef8acd15f216a25efcbdf1472387c6dc85ab0b362e542e082ef0b4a28dc2c5858917be367c16582cd1a062d942d482bf06060b0470d83cf1bc1340e5ef8db90b562e542c485850b361704177820719da16b4681858b146e367c16682cb16c20afc18182c11c3637841e785a89c3730f470d8d6d19f216a42208bbd1a112d862d58dfb184616a41e78b6119dd367e10385c105de367a676c5c1059e367a51bcb950b3617041778db917be28dc2d2820719da387c6818dcf1b3d33b65ef8a38972b36e45ef85af146e28e45ca4a3797be16ac5c58a37159a16142c58d0319f211b46764b958b5e36e45ef8b950b8216941038e350b02161461b85ad059e32b417f8d9e986f16bc5ef84851a0616ac2d78c371a76300a6acc5a9079e2eda6dccdb91ab2081c5fa85a9084a2e4c6ae8b63176e16e40f38b2d16e2387c66a8df91b8228e42d08a551bf6306470785a3141e373c2e08ab30b5e2f9c54d8db5029e277c4fa4b2d8b5210945968d591b722e4c6ae8c0907e52e4e2d484251bf22e4c42585ad0b5210945fa8dc3134e2cb46ac82071b72167c2cd85a10b8226746fd8d9b1832397c1668c0d090a3702606c5a9184609c42db8c0d0b4623741368b9f12ba1f843d88c271cd639b459582070b5e21c46f38c5f113a1f5c6528b81108a326464a8ca3162631145b8832b19aa363458787a30f721f4c5b48841190e31fc7138e31079e05845db85b903ce2f9c5598acb175938c64198e311076388407a8ca1176e2c6c64d8bd31af131161f98c451c4238c25c9cd591b722e4c2cd8dae972716a42128df89813308c6044bf597ea10942d44bf59ab201e42d18a55965a30242d48c2304e230342db4dc39b86356452a80790b460f442d44a559b86388452a8bf51ab2081c6dc8b930b5a35442d784871b9e39145108b1b028e35ec6704d51832a05146a84b939b86388452a8bf51b7212142468b930b5e06547188d511b9a39526e1cd5914aa36e46e181950b5e373c60c4dc39b8610942d44dc39c3e370c2d18b490b122b6a6e1cdc3196e2edc2dc4cb7956629545fa8d59040e36e465b8b991bd634f47224e55860a053c72a4a559b8210942d44b2d9ab236e45b24a2d8b6210945a44bb3976628b26b6cd6d145937366e68a2c961f2c3c5964d5f9abe28b26c6cd8d145935ce6b98a549b4b36945164cab995628b256dcadb14592d765ae8a2c976f2edc5164cdd867a28b274cc339145933e66b98cf89c8f0d245164c73868228b2571c3ab1459334e1de8a2c975f0e9c5164a37877628b2658c36b145934ee1cf8a2c99b335cc66c4d9d9ae636725c5ca2d171616a269ecd3d1a762e4c2d68cb1146e2eba6a8cdb902e930266dc8dfb1ab139166dc82e8961f35cc39d4a2d9ae6169a517ca2f145935ce6b985b097172e2c2d84d2f8656311261ec43518792fce5f98d2f161d2d8e5b18dfb1ab12a361f98a8d07f537ae5c985ad05a60b546e785af05de170469e8d3b1bd639146044aef9afe0fe42db8c23007a2bba67dc5ab159a3342637cacd0b49300e60185aa971710945c54bf38b5e2fcc2494e2f8b4a2dc41994b0f8b5a16bc0ab8b0e9987330c2d14da1840e368251ccbf5147138c671885aa9c1f383c2d84acd86be2b342d34a178b7e285c71749e1975a278466a4e2f96ca37f250bcd3f1b722f6a6fec5a51ae6169c6fe8a171a7e32aa50bc5bf04e6285c2d28d730b4e0eec7178c6f19f538be2d28e2f0b7235446694dfd9ab216fa50bc5bf0b4a35cc2d3835f1ab216aa607c5a51ae6303a6bcc5b9120a35e2661c1b900f6330a6e0ce1f1a052e6e2f882449c6338c45cd4d599ab236e46e085a9079e285c6fe8e3115c537f62d28d730b4e0eec2d48425169237f42d18ae91b4238bc2dc81e71b72166c2d08c730b820b345f38dea942f37042d483cf084a16946b985a7077616bc50b8e4715d2368250bcd590b4a35cc2d383bb1b72391c7078d03142e07f42e085ad1d3209b466e4e478b4a35cc2d383bb1b72340c6e78c729cab088c10e85c1180e395454d4cdd859e33726e0cdc1084a16a26e0cd730b4e37045db85b89b8335642d28d730b4e0eec6dc85a9084a37f45b185a31b822e645598ae906be391c6818e999b722fd46e78e9919c1391e2d28d730b4e3564574835f1b7216bc723860319c1391e6b985a70b4a35646dc8e469ab316a471085a5084a2d8c6ac8dfd0b4635cc2d38e21172e2ec42dc8c6b01fe03d421285a5077636e463c83f318da16dc7078b490b82157471e8a091b092e5e2d284251c422d8c6b985a7172e35445db85b8972f16946ac84251c422d8c6fe85a301fe03d46b985a7077636e41f983fb151a0d242dc81e71c1e17045cb82bd050e37ca546ca8d1552336c5488a8518c937066d08cfa9bfb16946b985a7077637f41a0835d064637045eb8bcd14de29d26acce210b4a35cc2d383bb01ee16a42d18d5906820d745eb8323179a334c5398a7594ea2962615cc2b181530266dc8dcf181216bc0ca81749b7335cc2d38db9148a16e46e18bb6948b0b0c5228c33040e16946378d730b4e08042db8e510b460b6c16e8e1f1b72342c2cf859b0b82386416382c51a7e079c5a78c4d182238945b782bd172e03d45a14b4f9c3e2d3421285a8989b) (ReplayFast.packedGroup 5 0x16fc2e08cef142a30f46bf8d8115e6305a546cb650b52155c2dc81e7169216ac1e78425151a336c6698d771b3a168c70f8df90be237046b98cd90b36160c5778a6d08e229746778a6517e536765a485ab19a635dc2d48e1f1b39334e2d4842516922d9470f8df919a6160c5d985a299a7334c5a48b650b52155c2dc81e71c1e10942d583cf151a2dbc6fc85f10b062bbc2df8a1119dd383e2d484250b560f3c66d8a8d16ca155c2dc81ff1c3e37e46e08e0f0b06161c5368bb314ae33bc66c85a314ce11ac52e8aef17e711545f94b499b7216fa669c5a919a610942d08b4896cb2d942d08cd30b5210945a44b6596ca16946d08c0f1b4a34fc2d485bf18de310c68e4b659b4a34fc5b28c231b4a34fc2df820304e23472611c5a9084a36841e78c230f622f0c72389051a1225746d28cb110622cbc3f085b711ba34bc5ef89a7160a157c6cb85bf133a2a0c2028a9918f621c44798ad51086325c6fc859f0b36170472f8e13173e16b44258c271b1a32647358b0f192a1f5c3d18abf17021ee441f8c8718fe2b1c589889d1c952f7e5ef85be9847369469f8c231bf5365e21283cf160a365c2df85ad1c2617042cd8df89b4b32c42d484251b4236942d18dc519562f0c1e78af90b4a2b7c74c8cdd1c8e34246778ae90b72299c5d785b7035e36ac01b8cc513e2078c1018af11722308c5138a3507f20fcc54f8a69149e2af46f28a3f1c5e2d7c19a8cd11a5a10325d7c5bf0b5236846e28bc31c8e16e42128cb119560f3c6778af9175e2b8c0f38d7f0b4a081c5f58bdf0b1e33442c8859b0b5e314c2e08b4d1b8211542d682cf195a33b46ad8bc717b1284610385b903ce30f41228a391b82383c50884550b8216b46c382cf17952fae2d48bdf17d537162df85a91bfa16a42128da11b4a168c01a8dc516ca166c2e08e3517b62ba45178adf079e2aa25edc5a919622f6a6e2c4251bf133465548cd115c6371271ac5a9084a368471a8a2d186a2a7c7038d590b7128b62d484251b4228b41398207142e2ba46ea8de9176e16e26f4c5a9084a36846d285a301e600d40f38de917ce2f0c54d8adf19852ede2d483cf176d38d6212859f1bf130d6165826b186928b62d08a2c996336e42df4da18b5636e42df4c6f840e31bc6d04a2d9c3e28b42d44bdf9b7216a42128bdf0b5216ac6588da507b616346684bdf8b52168c5ef85891c3e28b25efc5a917be161470f8a2c97bf16a46dc8af917be166c2e085a10b3e16a42128e351b7216ac56685a5079e33bc5db8aa91a122d7461e85b915be2ebc5af8a1515ba079c59b8dc1147235fc15c8c2b17362efc7248455061e0c2c6928b85180e)) (q (ReplayFast.packedGroup 2 0x2d942d485570b72153c2d58b491bfa2dbc2d0859b0b0616fc2e08c351c0e079c103827317ce2e245e28dd5061e357c5cd85a3142e088401a8e6917aa2b344f08a9a96932d942d48b490b560f3c54685a51716160c67d4a8d8b522a3463985a316ca155c2dc854b0aaa2d242d583cf084a28e46fc859b0b06) (ReplayFast.packedGroup 0 0x5b116ca36e42df4b6596ca16a42128df896cb)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110002000000000100020002000000010100100200000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110002000000000100020002000000010100100200000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110002000000000100020002000000010100100200000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [33, 44, 56, 64, 97, 113, 128, 169, 184, 188, 248, 253] 0x2100000000000000110002000000000100020002000000010100100200000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ false
    have hv : Q7.OrbitH7.ext p d 16 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
