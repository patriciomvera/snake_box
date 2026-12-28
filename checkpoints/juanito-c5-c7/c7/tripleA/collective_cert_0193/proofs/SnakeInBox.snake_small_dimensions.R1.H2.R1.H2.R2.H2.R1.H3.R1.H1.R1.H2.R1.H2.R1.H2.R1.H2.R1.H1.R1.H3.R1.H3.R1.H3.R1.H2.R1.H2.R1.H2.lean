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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x16e25c49817) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x105e04262)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdadae24a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13165b4b4)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc458123c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11a62d26e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xf0dda256)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x10d183) (leaf 0x15369f28e)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0xb956b2d4)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615266)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x1428d4)) (leaf 0x4007e8f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd259d244)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x128649276)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12e8ac)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1a22444788d) (leaf 0x14d8ea)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(bitC h 0 1 0 (by decide)),(inc h 46 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x11a884)) (.fork (leaf 0x13a26c4981b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x109e0c416)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdf5b724c)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13766727e)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xcbd90240)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x121e3c272)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf55e33c4)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x14a864)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11d88a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x11462126a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x149e8c288)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xd65a5348)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12ce52278)) (leaf 0x1e23b468871))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0xff5f725e)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x1736df2a0)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 28 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 43 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb0559232)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x132834)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xdcdb2362)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13466127c)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc8589310)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11de34466)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xf35df258)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x15226444887) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbbd70238)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x111e1c268)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe7dc8250)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x145683286)) (leaf 0x2023fc5f87f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd45a1340)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12a64d276)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfc5f125c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x16ced229c)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 0 1 (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 3 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 10 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb6d662ca)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12781e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13b66f280)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xcf597242)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x124e42482)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xf7de825a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x161ebc296)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x11e80c)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x116e2626c)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xeddd4254)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x1468dc)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xd8daa248)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x12f65727a)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x102dfe260)) (leaf 0x1131d1)) (.fork (.fork (leaf 0x13225c49887) (leaf 0x1528f4)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 1 7 (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩,⟨⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023f4788ed)) (.fork (leaf 0x1b22644b895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x106e06262)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xdbdb035e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13365f27c)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xc6585308)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xf1ddc256)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1546a128e)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x11c888)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10fe18268)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x142e7e284)) (leaf 0x4007e8fa1e83b05e07c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x123816)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x12964b276)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0xfb5ef25c)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x14e86c)) (leaf 0x7a0ec1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 6 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb4d622c2)) (.fork (leaf 0x1762744d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10ae0e41a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe05b924c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1408d0)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xcd593242)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13a844)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x105147) (leaf 0x12d8aa)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x15eeb6294)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbfd7823a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x11562326a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xec5d1254)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0x14c69128a)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xd7da8248)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x12de54278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1308b0)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x151872)) (leaf 0x15a29446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0xb255d2b8)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x108e0a412)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x12689c)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13f84e)) (leaf 0x1141fb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc9d8c240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11fe38270)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xf45e13c0)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x157ea854e)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbcd722e2)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe8dca252)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x1448d8)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd55a3344)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12be50278)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12f8ae)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x16fed829e)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 25 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 13 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 19 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb7d68236)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10d613266)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13e6754e8)) (leaf 0x1fa3d4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd0d9a244)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x126e46274)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2298)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc2d7e23c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xd219431845) (leaf 0x118e2a26c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12b8a6)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x150e9a28c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xd9dac248)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x1306594b0)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1318b2)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x16e2644b887) (leaf 0x1538f6)) (leaf 0x1e23a4588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 9 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 36 5 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c2364688c9)) (.fork (leaf 0x1422644b895) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x106605262)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdb5af35c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13e8cc)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc4d82302)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xf15db256)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x153ea028e)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xba56d2d8)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1348b8)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c284)) (leaf 0x4007e8fa1d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xd2d9e244)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x128e4a276)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0xfadee25c)) (leaf 0x394368670cc1963084504a)) (.fork (.fork (leaf 0x1a22c44888f) (leaf 0x168eca29a)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 2 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 41 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨⟨(up h 72 [71, 88, 104] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb4561234)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b7))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10a60d418)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x106a0b) (leaf 0x13866927e)) (leaf 0x1fa3ec7a8dd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x121892)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x122e3e272)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf5de43c6)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15deb4294)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbed7623a)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc216428821) (leaf 0x114e2226a)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12a824)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x1458da)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x124898)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x12d653278)) (leaf 0x2023c468871))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1005f925e)) (leaf 0x1a233464891)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 32 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb155b2b4)) (.fork (leaf 0x3605009912c25044018) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x108609264)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xdd5b3364)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x134e6227c)) (leaf 0x3f43f87d8f21d43685d07a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x120890)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11ee36270)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xf3de03be)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1576a754c)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbc571238)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x10615f) (leaf 0x1358ba)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x129822)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x104a07) (leaf 0x146685286)) (leaf 0x1fe3ec5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd4da2342)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13c848)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfcdf225c)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x14f8ee)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 42 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 10 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x11b886)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x10ce12266)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe1dbc24e)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13be704de)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x122894)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x125e44274)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xf85e925a)) (leaf 0x1d2364688c9)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x14c868)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc1d7c23c)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x117e2826c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14fe9828c)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xd95ab248)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x12fe584ae)) (leaf 0x10e1f5))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e00260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x13225c49817) (leaf 0x17aeee2a4)) (leaf 0x1c236450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 29 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(prev h 36 4 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 75 [76, 73, 11] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x119802)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x107607262)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xdc5b1360)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x133e6027c)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xc758730c)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11d633270)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf25dd3b8)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1488e0)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbb56f238)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x110e1a268)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe75c7250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x1438d6)) (leaf 0x2023fc7d87f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd3da0246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x129e4c276)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x16bed029c)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 3 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb5d642c6)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1338b6)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe0dba24c)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x13a66d280)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xce595242)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x124641274)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf75e725a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14b8e6)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc0d7a2f2)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1368bc)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xecdd23a2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x14d69328a)) (leaf 0x2023f4708c1)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xd85a9248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1e21c437869) (leaf 0x13d84a)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x101dfc260)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x1776e72a2)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a02402803) (leaf 0xb355f2bc)) (.fork (leaf 0x1b627c4e89b) (leaf 0x158880))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10960b414)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdedb624c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13666527e)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xcad8e240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x120e3a272)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xf4de23c2)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15aeae55a)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbdd742e6)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x113e2026a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xd5da4346)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x12c651278)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x13a25449885) (leaf 0x1706d95b0)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 10] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 35 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 74 [73, 78, 66] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb85692d0)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10de14266)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13f6774ec)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd1d9c244)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13b8c6)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf95eb3d4)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x165ec4298)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc3d8023c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1378be)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1478de)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12581a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x130e5a4b2)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0xbe15c29817) (leaf 0x105603262)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x16e2644b817) (leaf 0x17e6f52a6)) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 75 [76, 91, 11] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1a2334648c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105e04406)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdb5af24a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13e84c)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc4581300)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf0dda3b2)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x15369f53c)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0xb9d6c2d6)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10e615428)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14167b284)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x128649490)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfa5ed25c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x1686c929a)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 46 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(inc h 52 5 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0xb3d60234)) (.fork (leaf 0x1762744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdf5b736c)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x105177) (leaf 0x137e6827e)) (leaf 0x1fa3ec7a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x121812)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12263d272)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xf5de4258)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14a8e4)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xbe57523a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217428821) (leaf 0x114621440)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeb5cf252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x14585a)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x124818)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12ce524a2)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0xffdf825e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1736df5bc)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 55 6 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1328b4)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdd5b324a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1346614c0)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x120810)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11e635270)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xf3de0258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1576a7290)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbbd702de)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x13583a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x10317b) (leaf 0x145e84286)) (leaf 0x1fe3ec778bf)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd4da2246)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12a64d498)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfc5f13e0)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14f86e)) (leaf 0xe21b42884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 42 6 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [38, 40, 54, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11b806)) (leaf 0x11519b)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x10c611420)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12789e)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13be70280)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x122814)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x125643274)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xf7de83ce)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1626bd296)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11e88c)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x11762726c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xee5d5254)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x14f69728c)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xd8daa352)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x12fe5827a)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1035ff260)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x17a6ed2a4)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 4 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 36 4 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x1b22644b889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x106e0640a)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xdc5b124a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13365f4bc)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xc6d8630a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x1388c0)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xf1ddc3b6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1546a1540)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbad6e238)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x110619268)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe6dc6250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x143856)) (leaf 0x4007e8fa1e83b06e0bc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x123896)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x12964b494)) (leaf 0x1fa3b45686d))) (.fork (.fork (.fork (leaf 0xda1742680d) (leaf 0xfb5ef3dc)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1a626c4a893) (leaf 0x14e8ec)) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 24 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 3 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 34 5 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb55632c4)) (.fork (leaf 0x1b62744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x133836)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x139e6c280)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xcdd94242)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13a8c4)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0xf6de625a)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x14b866)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc057923a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x115623444)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xecdd2254)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x14ce9228a)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd7da834e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x12de544a6)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1015fb260)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x13225442815) (leaf 0x176ee62a2)) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 39 3 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(prev h 35 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0xb2d5e2ba)) (.fork (leaf 0x17627c4e89b) (leaf 0x18c711620))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10960b264)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xde5b524c)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13f8ce)) (leaf 0x1161fb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xca58d240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x139842)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xf4de2258)) (leaf 0x10e1c5)) (.fork (.fork (leaf 0x15222442809) (leaf 0x15a6ad558)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbd5732e4)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11361f43c)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe95cb252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x148689288)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd5da4246)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x12be5049e)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0xfddf425e)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1706d929e)) (leaf 0x1fe37c3f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 13 2 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 48 5 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 28 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 43 4 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 35 3 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 22 2 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb8569236)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x10d613424)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe35bf24e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13ee764ea)) (leaf 0x1fa3d47687d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd159b244)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x13b846)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf8dea3d2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1656c3298)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xc357f2fc)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13783e)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xefdd8256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14785e)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd9dac356)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x130e5a27a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x104e02262)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x17def42a6)) (leaf 0x1e23b4588ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 9 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x13225c4a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x106605408)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdbdb024a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x132e5e27c)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc5d84306)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xf15db3b4)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x153ea053e)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x11c808)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10f617268)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe5dc4386)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x14267d284)) (leaf 0x4007e8fa1e83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x128e4a492)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xfadee3da)) (leaf 0x1121cb)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x1696cb29a)) (leaf 0xe21a418829))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 24 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 37 3 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 41 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 101] (by decide)),(prev h 21 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [20, 24, 52, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb45612c0)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10ae0e264)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdfdb836e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x10a177) (leaf 0x140850)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xccd92242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x12363f272)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x12d82a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbf57723a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x114e22442)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12a8a4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14be9028a)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xd75a7248)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1e21c43786d) (leaf 0x12d6534a4)) (leaf 0x2023c458871))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x130830)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x173ee05be)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 44 4 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 56 [55, 54, 120] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb1d5c2b6)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf216424819) (leaf 0x108e0a264)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12681c)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x134e624c2)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc958b240)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11f637270)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xf45e1258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x19226444885) (leaf 0x157ea8290)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbc5712e0)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x112e1e26a)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1298a2)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x144858)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xd55a3246)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x13c8c8)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12f82e)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x16f6d729e)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb7567236)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x10ce12422)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe25bd24e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13de744e6)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd0599244)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x126645274)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x14c8e8)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc257d23c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11862926c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12b826)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x15069928c)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xd95ab354)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x13065927a)) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x131832)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x153876)) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 40 4 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 9 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x119882)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x10760740c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xdcdb224a)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x133e604be)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc7d8830e)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x11de34270)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x12c828)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x1566a5290)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xbb56f2dc)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11161b268)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe75c738c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x144e82286)) (leaf 0x2023fc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd45a1246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x129e4c496)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfbdf03de)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x16c6d129c)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 47 4 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(prev h 3 2 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xb65652c8)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10be10266)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe0dba372)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13ae6e280)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xced96242)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x124e42274)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf75e73cc)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1616bb296)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xc157b2f4)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11662526c)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xed5d3254)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x14685c)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xd85a9350)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x13d8ca)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x1025fd260)) (leaf 0x3a03c0700d119c33048050)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x152874)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 33 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 50 5 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 29 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 23 4 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11a804)) (.fork (leaf 0x1762744d893) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x109e0c264)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdedb636a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x136e6627e)) (leaf 0x2023f47d8ed)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xcb58f240)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12163b272)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf55e3258)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x19226448889) (leaf 0x15b6af55c)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x11d80a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x113e2043e)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14968b288)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd65a5246)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x10a16f) (leaf 0x12c6514a0)) (leaf 0x1e23bc68871))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0xfedf625e)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1508f0)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 13 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 43 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb8d6a2d2)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10de14426)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe45c124e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x142854)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd1d9c336)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x127e48276)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x12e82c)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1622444788d) (leaf 0x14d86a)) (leaf 0x820f41081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xc3d802fe)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xea19431825) (leaf 0x119e2c26e)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xf05d93b0)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x152e9e28e)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12589a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x13165b27a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x105603404)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x1ae2644b817) (leaf 0x1548f8)) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 9 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 34 2 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 72 [71, 70, 88] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 46 4 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x370e47f88fd128221c44398099086e1dca6e0cdb91b8224fa6dcc9311b1224ca6e0cdc11b7636fc496892f122e24646dc88bd11ba30d44878dbd91fa1ef447f4c35986a23d26dcc919122e22cc3da88b49b7f36ec6df88c29b7736ec6d888ac9b7736ec61b889c9b7736dc6dd888c9b8336cc6e04db79b6636dc43d4db39b6636144334db39b66360c6d7885110a6211c4248839104a207c3ce88209b8337046db8dbb1b7e36c461b8915186a23d448988ff11fa21ec446889d115a230c46e88bd117e22cc45a88ab1136222c43c887110e6026c21d8772986b36fc6d98d851b6e36ec61b8db1198630d46da88c110a2236c43388f710f6235c44688bd113a22b26dfcdbf1b6222ba6dfcdbf186e227a6dfcdbb1b7e223a6ddcdb71b7621fa6dbcdb71b0a21a26dbcdb31b6e215a6d9cd831b6620ea6c1c8331b0620d26dac8e51b6a238a6e0cdc11b6230dc6df8dbb1b0a36dc47c88fb11c6239466188db186a2304457889f111e21fc43488551b6b211c3d28848986b239447188b30f6622d2661c8e511c623243db88ca9b8337046dd8dbf1b6230dc6c28db311be238446488cb198621a443f888f113e22bc46088c3116622d4456889d111a21ec4338c35107621444238849010a101c3b84c35906630d441a4cc39b6e36cc42a8857109220ec66188349b8337046d88c371b7e36ec6c28db71b6636bc46288c7116622bc44f888f10fa21fc438886910aa215c423883d003e207c4124dbb9b0a36ec4354d8590be36144304dc19b6237044584db19146363c4524dc1986e37044504c379126361c44a4dc19b7e37044484dbf9b7e36ec440888310e221ac42f8c3710c137066e08dbf110937066e08db110dd37066e08db510b937066e08db9108937066e08dbd106137066168c2b103936fe6d88dbb10d936c66da8db110b536d66dc8db5108536e66de8db9105d36f66158c29103536ee6d88db710b136c66da8db1108136d66dc8db5105936e66148c27103136de6d88db3107d36c66da8db1105536d66138c25102d36ce6d88daf105136c66128c23102936be6118c21102536ae6d58bec9b5b2fac6d5c78517d1367e6cf8aa69b53367c5524da79b3e2a8a6d2cd9f1541368e6cf8a9e9b432a746cfc77d1535367600487e10015366e00487df0015366600487dd0015365e00287d9000d365600287d7000d364e00287d5000d364600487c30015363e00287b1000d363600087af0005362e00087ad0005362600087ab0005361e00087a90005361600087a70005360e00087a3000536063c3877f0f2d35fe3c2877d0f2935f63bf87870f2535ee3be87850f2135e6356800a9aef1aac0054d758d52002a6b9c6a7001535c6352800a9adf1a8c0054d6d8d26002a6b5c691001535a6347800a9acf1a340054d658d16002a6b1c68900153586343800a9abf1a140054d5d8d06002a6adc67f0015356633e800a9aaf19ec0054d558cf2002a6a9c6770015354633a800a9a9f19cc0054d4d801619c40044d4b801619bc0044d49801619b40044d47801619ac0044d45801619a40044d438016199c0044d418c76001a69fc639000d34f631b80069a7718d40034d398c66001a69bc631000d34d631080069a67187c0034d318c3a001a697c61b000d34b630c80069a57185c0034d298c2a001a693c613000d349630880069a4718340034d218c16001a68fc609000d347630380069a3718140034d198c06001a68bc601000d34562ff80069a27001c2fe80049a23001c2fd80049a1f001c2fc80049a1b001c2fb80049a17001c2fa80049a13001c2f980049a0f176c0014d058bb2000a681c5d7000534062ea800299ff174c0014cfd89e6000a67dc4f1000533e6237800a99ef11b40054cf588d6002a679c469001533c6233800a99df11940054ced88c6002a675c453000533a6228800299cf113c0014ce587ae001a671c3d5000d33861e9800699bf0f440034cdd879e001a66dc3cd000d33661e5800699af0f240034cd5878a000a669c3c3000533461e08002999f0efc0014ccd80060ef40004ccb8756000a664c3a90005331e1c78002998b0e340014cc38716000a660c2b9001132fe15b8008997b0ad40044cbb8566002265cc2b1001132de1578008996b0ab40044cb385560022658c291001132be1478008995b0a340044cab85160022654c2890011329e1438008994b0a140044ca385060022650c27f0011327e13e8008993b09ec0044c9b84f2002264cc2770011325e13a8008992b0024139800a99270024138800a99230024137800a991f0024136800a991b08a40024c8b844e0012644c2250009321e1118004990b08840024c83843e0012640c21d000931fe10d800498fb08040024c7b83fe001263cc1fd000931de0fd800498eb07e40024c7383ee0012638c1f3000931be0f8800498db07bc0024c6b800a07b40034c69800a07ac0034c67800a07a40034c65800a079c0034c6383b20002630c1d70001317e078800098bb03bc0004c5b81da000262cc0eb0001315e05d800898ab02e40044c53816e0022628c0b50011313e0598008989b027c0004c4b80be0012624c05d0009311e02d8004988b01640024c4380ae0012620c055000930fe0298004987b01440024c3b8002013c0014c39808e000261bc045000130d60198000986700c40004c31805e) (q (ReplayFast.packedGroup 6 0xa943c44f698f06174440185ce9ecf0e0c3b74f65841e1e22722c1af0f3639127b1cd851b953d863c4821306693d7e72e83309ebb1d7c3c54f5b872a0e0a7accaa90b2e2aaa7abcabb157a067c0d1878c9eab0fcc1fd8d7c9ea70d346bd4f518ec21e2a7a7c75b0f153cc620787709e673ccc7984f4d88b61dca7a5c479073212da7a4c2ff05f632ec7a3cca31afd3d1618683070e8d3d0e3c181cf0f3e07527a0c5670ada1dec07d87789caf0b141638e5709c93cfe03880631e7b09141248d7a9e77150c3bc4f3982521dda72ec2a11cba1e02624c77b02aa31240ac4f3781a2033c6bf4f358eee03ec0944f3382ee15a43bd4f318ade1de2797c5a10b523b92796c6270c5635f2795c62f06653ca63b586bf0e813c9e115824504d53c960498e9d1af53c8e3b783890fca0e12787cf0f0dfa1de2790c7790216050278fc6b31b013c760e687829e37084c3c44f1981be35fa78bc44d0ee53c56384834f0f153c4e38186b10e913c4618b87889e1f0c7c3c44f0d882e1dc261fcc3f1af53c2e2f487829e1304fc3bc4f078d423c1619987889e0711dc3ba4c3d8ef2310461e813e9e0311dc2724eff82ae1dea77ec6c70ee93bee3c1819903993be63c181db1def064c0e64ef598a635fa779c78b02de0c5c7244ef18ee6112c3f384489a97352c6a182d91dce1e2a777c16f02d205c43c5877b0e0e1d7a776c1ad0f013bae3b9844b0fde1132774c13d0ef13b9e36a86d71b013b9620d84230f1d3b8e0b5818e9cbf123c72f4ee1875a0ebc3c74edf8eea0ee476ec6c709c93b6e3b783b30b160e0a76cc1dd05f5399e07a8e669daf04ec3bc4ed5892a13d425f4ed38ede1e7c014876e9d0f192c7434ec59d8a2d42768cec5169d3b0e7618bae9d9f3b0c5d84ecd9d8a2d4a765cec516a93b267618bb29d8f109c2244ec5969636545a64ec39756366c5d64ec18ef205bc09d4e7f899a39fa759c77902de3aca747ce8f16d13afe7478b669d7b3a3c5b54ebb9d1e2db275cc25b06de0bfa75bcb7b04a22df275acbd305b22f52759c3170275326617d82ff19323aaa758c1230eed348e3b984450892348c66c8d7c9d5f36546bd4ead9b320a02755c2d1059a35fa754c55f0ef53a9e0a187789d4b1dd427284ed1ae239fa751c777060e048a750c1b30f013a7e3c583731d120b446bf4e9d885202543bd4e9b8ee6117432284489d330c0c3e382fe9d2f06c43c04e958eea13942768d710d8a3602749c49d01b21de2748c77701f637e2747cb631b2e2d92746c30d1d171bc43bb4e8986e632ec1bb4e878d8e1d02742c63d0c8e35f2741cd3507f634bc3bc816f1d031d743c54e7f898e360273eccad1afd39ee11d82370e8139e601c839b0edd398e1508e629cef1b2416487829ceb32e465f83009ce702a422f87729ce31f4c1618c3505f939be18087d305f939b66978e6b99ae35f2734cd2f1af9399e07c877508ee12fa732c6511af9398e0f182fc9cc335f428283f30a81397e24d8d809cbb0a8c1528e5b874212da72cc23d046e1dcc72bc3b90f053956183830d0e91394e23d84711b0139461bc878a9c9f366c6bf4e4d841608146bd4e4b824e1dda724c3770f15391e3bb847f07d21492722c1b50f01390e60f8c2e9b1b36345924e419b1a2c8a71fcd8d164138f66c68b1e9c77363458e4d8b9b16279271ccd8b13c538de6c589e09c6b362c4ef4e339b162772718cd8b13b537066e089749b87370c4b04e2f9b86257a716cdc312b938ae6e1895a9c53370c4ac4db99b7224f2713cdb9127538966dc89389c4736e449b4e219b7224d26dfcdbf1255387e6df89289b7736ec4864e1d9b76242a6dbcdb711a9386e6db88d29ba3374445c4e199ba222da6d8cdb11151385e6d888a6986f30dc44c4e15986e225a6d9cdb31111372e6e588769c27372c43a4d859b0a2192708cd8510c5360e6c188389c1f360c41b4daf9b5e209a706cdaf1049382e61088109c131e1c38a4e078f0e1bca702c77f0b89380e3c385149c031dfc1bf4dff8f0a0d426fec785064137ee3be81a69bf304ac3bb4df785c60d941354df58a6605026f9c02d0edd37c6281850d1bdf05043bc4ded8eee37ae23b85249bd302ac05387710ee60e846f3c3e3081937960b481409bc7123424b8d809bc31dec213870f0ab5377e3c1822b037a07526eec77f0ede1e0c0ce85989bb71b0c15284bd1bb3124c2508d809baf1e040c981db035937560c981ac9ba719143a04dcd8e0e1d1261ac2cf05a635fa6c6cb191b1a2c6a6c5c9d71b1627626dfcdbb122236fc61a4dbb9b6e36ec6e64dbf9b7636fc46e4db79ba236dc45d4dbb9b6e36ec45f4dd1916622d46e7cdcf0ee60f9c1f7877100d61dba6e7c06f00ce1dbc1f587709b9b236447888f31986234a6dbcdb71b6222aa6dbcdb7186e226a6dbcdb31b6e222a6d9cdcb1b6621e26e5c87110e637166e2877307761dd26e2c04d0ede0edc3ba4dc19b8637044b14dc392aa36444ab4dc19b8236fc6dd8951128237246e188f511b6237446488cb117a22cc45a8083080a1dc26e1cdb91b8236cc6db8c371b7636c44a88dc912a624f46e38929121e370c43c888b1b8a226c45588be9b93250447187bb11c9371e4a089170f8224626e2cdb31b6e30dc6d88941121e244447e88ff11e223646e188791116226c45588bb116622d404b84350ee5) (ReplayFast.packedGroup 6 0x400c8005025a04a408a7d5cfab1f51400e8018ec8a04b40947674fab9f563b0a801cb9f200540965ce90249f572e6c7d55009a0124012805d00b200d3ebe7d78faca05340a48135009a0123aea805d00b1d793ebe7d78e8ea05340a475f5009a0122d82805d00b16bd3ebe7d78b5ca05340a45ad5009a0123b2a805d00b1d993ebe7d78ec4a05340a47685009967a4022805cb3b20153ebe59c8faea0532cdc8144da1951a3682808d0111ff5404e809900ca02b40548075031a06240b2819d0331f6140ae8158a57205d40d651790349b17362c7fe4e399c72407271bce37203d38d671a903a9c6738cc81e4fb39f66270c7184e29928638a2710c91b1c4136ce6d98dd09c2b385470c4db39b6636c270ace151c2d36ce6d98c369c2b38544438e1310963842707ce0f1c16208a7d2cf151f49433e10890cd9fce1e02865cc1b183a390a6edc6b71bb537a60588de8a0b70b1482d4f719b263dc27ebc15f1fad432619887889da73b4c6f94e899d121e2a863c15b0ef543160aa877aa187364405e50c182a61dea85fc3730f1542f62b1877aa17713ac3ba50b989ce1dd285bc4e90ee936266c48454a16b156c3bd50b38aba1dea858c1d10f0542be1988788a15b1d643c550ab8eae1e2a854c44b0ee5429e013876ea14b14f43bc50a38ac21dea850c5450ef1427e2a18778a13b14fc3bc509b8a4e1dda84cc4470ee537f67f78dfca12f367435750959b1e0f62849cd9b0d2942466ca8622a11f16ec3c0508d86ea1e2a845c37b0f1542266cc8680a10f04943bb508586721e22841c3370f1142062768774a0ff11243b9507d888a1dca83dc3890edd41e60478770a0ef10343b85075882a1dc2839c5250eed41c60e78782a0df364c0fa506d83aa1e0a835c1d30f0541a62098770a0cf00ac3b75065804a1dba6c3cd87078d418e2dc8780a0c316f43c04f0f8b6e1e026bacd751e1d417e08085130ef141763bd8cf119e6158282dc23706bd41660ef82faa0af17343c150558d3a1a646c0505380e601d46bd50519b26183a827c781042e37560ee80371ba941360b4816f20971dec383878a98ff31fc6418f42a0931e243c583171ca20bac19b50478db61b643c750458f120c5c7f54f0f9ad23f527f7cfef1e1d410e056845f0ee137b63bb83e31bd941063b48dd29b07360c427503f9b0621327d9cfb313d540f67d989eca0773ecc4f75039948a292281bca45149540d65228a46a06729b4538503194da29ca817ca6d14dd3ec67d88a80a05b3ec4541502b9f6229fa7d7cfaf168940a67d78b429f5b3eb45ba50279f5a2dca7d5cfab174940967d58ba69f533ea45dc50239f522eea7d3cfa7178540867d38bc49f433e845f94f899f122fea7d1cfa31815407e7d989f0a03b3ecc4f9501b948a293280cca45149d405e5228a50a02b29b453a501394da29da808ca6d14f1403e7d88a84a01b3ec4543500b9f5e2d1a804cfaf1691401e7d68b76a00b3eb45bc50039f562ea2800cfa917793ffe7d38bc69ffb3ecc4fa4ffb9f622a227fccfa31819370e6e189729fef3e845fa4ff59f122ff26e0cdc113193fce26884c91b013fc605f80c51afd3fbe18c87889fdb1e2c6928d290eb93fae19a87889fd30cc43c44fe78c5e08543b84fe58a0212da7edcdcf1fb53f8e31f8f549fc30e741c8878e9fbf1dc425c8537082d3f7605587709fb7147c06681229fb335a46c04de59bca1de27ebc169031d3f566788d809fa7397c2604fd18dda14927e7c4271d513f366ba8d809bd737ac3bb4fcb86ae1e2410c82a10661336e66d8ea89f93337466f8ea89f8f1de428883f30a813f163ba8479076236ba7e1cea318a2392a7e0c5030a513efe20f84271af93ef60388d7a9f770e1c3b74fb99b8a0ec41dc8ef90edd3ede0b8857d0ef13ed63c482a90661387e23e84771d6136fe32087650e8938367a181b7037e1e326d7c4e50ee937263ba84c709d536e63b8845d1b0b10347988dcb87ca3d526e3ce5f0a8536d66da88ec9b8337046e1cdc31b8e36dc6e88db1186e36cc6e58d851b06213442488471b720e8c3b84db99b8e36dc6e88db1186e36cc6e58d851b0621344238e1b010e23226e3cdc71b7636e44a68dc911d9371e6dc894f1c4e25346e389249b6b36d46618e1b11dd36d66da8d83109a36146e58db3186e36c46e88cc3119d360e6c18daf1c16203c4068e0d103e1e644104db99b7236fc70e88ff11fa387c48b87bd12313ece3ba89e909fa279a7d8cfb10ef629f40b68a7a9f633ec43c58a7d0af629ea7d8ca7d02e629ea7d7cb3f1b262d027d6cfad0ee62dc411f8b6e9f5b2dc43278b6e9f572e846cc8ba29f532edc7b58bb49f4f2efc6ce8bc09f47301c6048fa31f4b1c443bd4fa398123c546034fa197de1e247468bf09f132fdc5fc8f891e1f3c3c3c54f899f121e227cfc0fb024d3e767558e509f37321c6bd4f99955216345554f9795762af42d885a50f1d3e5623b84b69f271de463c8c7702713e4623b8e5c9f1f15043bc4f8d9b2e35f27c5c50702161de27c4cbf706322fe27c3c5290eed3e1660b8c189f070c5c19b4f8182c21dec26687749eff192c3a24f7d8de20d6c3a44f7b82b21dea7bcc4110ee13dde7bb87889e1707847854f77860e0cc27bac8c907fa232a7b9c2ff19460bea7b8c07103e93dbe4bb849d12f13db624c878e9ed7))) (q (q (ReplayFast.packedGroup 6 0x35f47df83dd1e2d451e8268746a28b1e2c8a1c16b0ef545067df877b1afa03ec2108efea27f10ac2108d7ca27b12fc3f184b8a277338483d51399c66280289bd03d1ff944d620e84250f1d44ce5548195155544c6034876e9edb12547b64f21892a12647724df19be23c843bd512f87c61dca896c1911d5931366f28f09186631343c64e459c8a1e02895c77307620f8483e51298f020ec41dc876f0f06449e01d8dd6a24b26a47f989a6a2471e040ee8eec9f1727dc7c589f8a2432f5461a8bd2a23f25e406989769ccb194c732511da0d2446e040807d1af544667498f18a22f1e2c6bf82dd222b36447735113995235fa882d0bb1b924412888c8ff012223f2658cf0919623a9a77bcef70f0539a666e8e68a21f3cdc76b510d9cbe12e2885c7750d72133485b510998aa39f287fc5892111435e14982991afd3b3e18d8f049b632dec8818b7c9ba32f547738bd29dbb0ed476e51038cba440a7ffcbd50da22f4a6c1d0211b06388c716896f1ffe38a44cb8ecb1c6637447178971130a26746e18e271316267c6c589b91d9236c476789b51f52282c50390d71446287c50d8ebf2032406c81b8d9f1d1e3af48198c371b52369c6d28ab7156a2acc5668ac9158a2b945708add201a2bf457c90fea20f066c7564d759aea3cea757ceaf1af944162668d80a207195c6be510198de35ea708cacf159638445728ae115f62bdc87fcffb21fb3b445988b2f21a240a45c9902c995732ac6bf50fb80761dba87cc31d1fd543de3b883a11e6138ee71d8b2a9d9b3b3457a50f595b22bd2879cad915e136ce5578ac09b432abc5634ebb9d763682815d02b1b4140de50b9036a06b285c81a5023a04627f27d9cfb313f9435e8118a029f4f3e9c4d64e2b932626b2761cfa713653b2e4c989b29c2b25ac4be4e2992d6260a7fbcff71c5138867108e289d9b3b346d1cda31c2a3b2c75dcebb200b40147618ecf9d9e408e8119001a0023e9e7d39021a04238ac7ffcfff1fef36d47fb4d839b06435a81fd03f1b65435681f90d49b6f40fc6db50f1a07e435a766d03f1d99368e81f8da29c2b40fc70a4ecba07e3b2a75dd03f1d75401681f90049d8740fc7614ecfa07e3b3a811d03f2045400681f90009f4f40fc7d35021a07e4082715d03f1c553ffe81f8ffe9fef40fc7fb4f63a07e3d8a7c4d03f1f1136d681f8db4a1b340fc86c4e1ba07e386a877c6610b3d43b63308432a1d71b742f850e98dba1672873c6dd09a9439638086f6a1c7095c0d550e1864a0c8a86fc325035143761aa8352a1b71c5c28b4dbb8e2e0e026dbcdb71b75435e6db8906a1b336dc86c4e1b9c36435a86ace1b21a93d8e7b189029f133e244814db39b66240a86ccf631211435e7c48908a1ab36cc4844db59b6636d27fccff918253ff67fe8c129b572f746d550d397b636aa817cbdd205d40f65ed902ea007400c5e8502da05a2f42804d0092079403e807903ca1a340245c44e0ba01e2e226c6cb011b194036580900c9c232bfc8064e1395a62ba261bcad115d140465698aea9b3f367c55c5017a02e4042813d02720213afe80b8ebe9c2f409c75f4db1941e289a70cca0d144d3e865068a289b1726f46c54dc19b822692713cdc11345387670e8e269b7736ec7d04dd19c3a3e827b1cf6311d136ce6d988e89f1336cc7c44e31982a3062707c81f1c1d407e4108e0e9feb20847fa5025a04a2f3a7d5cfab1799402e805901ea07b402c5c55029a0162e127d7cfaf205140ee7d78b80a03f3ebc5c35029a0522e0a80ed02916fd36ce6d988ce9b6f36cc6db4f639b663d8a7fccc051ff13ff66018ff89f4730047d14dab97ce36aa817cbe51b5536b65f18dac9f632f846d650039732400a816cb972005402659a9008a01f2ccc8044d8d962e3632806cb151b1939065898e409ff72c447204e3f961e38fa768cb0d1c7d38f65858e3c9d8b2c2471e4e3b960e38ea766cecd15b5368e6d18ac29d9b368c55f4e159c2a2ac26d1ce151559367e54c8d9e9b532a5c6d44da7952a369a6d2ca931b493b2e7658da29b432a3c6d14e159c2a3682765ce151521404653590109d7f29a4808501394ce404a747ca652025405653190149d7b298480a503194be40c2819ca5d20613aee75d9032a05729648194e159c2a40aa75dce1514b5405e5219016a04f290480b5019947e40627d6ca3d2031406e51d901aa00f28e480d5037946e40da81cca35206d40168029038a06b28c481c4e159c2a40d2802ca331c2b385450a4ec39432385670a89fa9d9f38544ff4d8b93aa362a71cc9d31c713b264e88e389c6f273c71b4fa9939a38da71ac9cb1c6938ce4e48e34a047408c7194fb3938a38ca70ace151f65408e4e38e159c2a26aa800c9af1c2b38544c84fa7932a385670a897aa04325fc70ace1512d138ae70a896c9c5f252c7174e2d929238b27ffcfff1c5538a64a28e2a9c2b38547144fff9c2a251a713c9271c4d3e864928e269c4b248c7124e23924238927fbcff71c45388648e8e229c2b38547104ff7923e385670a89009b6b38544824db79b6e36d270dce1b1b69385670a88e69f1323ac70ace1511993d8e70a88d09b07360c7b1503fa07e3d8a721cc1d1c85383e4068e0e9feb203c7074dab9b563fd26d6cdad1f1136ae6d58ff69b5b36b47d05003a0063ffa812d02520413eae7d58fa6a007) (ReplayFast.packedGroup 6 0x3d44382878a9b07360c83e4d8b9a823cb26c1d24d1e2d46ae73b82faa1fb3a1483f4e7d98a639f2918c2c520b1346668c923121f9384668c92311c2143469188d1921a1454e9188d1922a5481e9039231235634646c1500ba462402a7d7d2311f5d4076918901c9b47481c8d58da2a00b481c8d59004a00346ac9039000a043481c8d590209c4f389c6c5503fa35640fa86ad1ab21a93d8e8d58f629f1346ac7c44db5a35636d270dd1ab1c353b0e8d592071d8538a69038e289fef46ac7fb4db79b6e38ba878d1ab21e13b3690391ab1d99403e918900ea01348c480450039a32400a70ad2071c2940b668c902ca04b34648124fab9a323eaa705d2311c1540a69189028a07748c481d4fa7a356481c7d34ebba356481c75d5023a356481c8115251a40e25ba927d20712e1370e6e1898a9fb33edc72f8fd90ef1493666e8d391af9464e8c982faa19b0864866524b89ee1dd2889c30d0f1132ee65d91129fd30a847f452498ef20c6c6568deea48f03e485d52458ee63efc854524381ea077c6de4f0b9df21e043c1869f211e418c0ce8f0b1e3945268a48772a483132c262878ea47f17042df878ea47b0cfc1af4e7d997e39f2844c6c5211148e63b883e1247148ee3bd90b30ffa42d291cc39520ed48de1dc8774a46b163c84451f5a3ea140c3bb52339d8a38f470eccf921e536f615182faa25f05940b3912f0eed370631f870f0e89417e083905f0ef5389e6e18e27131e37044bb87c512f136de8d58db71232245c6de8e1c99f32c0c67c8b04a4632d5c8678b589a332f2c73b8bc89b87370c903c965232e259a8d5c84923561e041d38846a35721248d58771007e211a8d5c8490746211a6e0c9891b8138768788e1ca26744cc8d58780a4531e0c23c84710ede41549148780a25b44b418492069a3b347468c8f66a45f0e8483b52098d6e456c7299208a45b1f3c841522b9192446c465512d8f063974903919d09821e041ca912d0edd48a60ee9215a42a1e0a913c0c10259489655481971555488e0658eac995732f46bf52078f0639748ce84c10f020e8c1ca81dd0ede0c0c02581932162481c74b8cbd018232aa910ce5f2435487e3c083a3072a448c0c9876ea43b446c798521ba2ea37ba90cc111241d485e03d807f1af548560258ef6a42703fc7535211a32e3c0c6fc520f8612044c0878fa51d2237e43bd870723954836073877aa41733047a1518b8f123dac34c918b215d482667890809f3b3e743c550d99c563eca903c3a10f020e549034e1b9c36330c86c52078ede01b4902c3a3072a480e3b79201832641928ffcdd9097d47f615091fb83c60bea8fcc2a10f01339673f8ce3a166338c8514ce199c23394754512d819644b28fbcf551ef147d682f85031bf147ce3bd8e7f214547c61a18d7ea3df1b0c752847522b547b66e29070a3d732a46f7519f83ba1e048ce86991ca5479e36186b723ce467a8f4c1010a3a392a8f3cfb70d6e3f627dbc1731f6d47960ca8780a3c703048f0c0fd210d477e3ba90b90fee42da8eec4d91cfe132c26284bd093e1e3a8edc3b1090a36ba8ecc0ab0ee1475e17e82ff0526459a8e6c78b06123aac8e651d58206473a8e9c0c11d5547463c583171ca2412418491cb1d56473e0608df8a33b467425f51cd9ca20ca418151cb8f160c5c07e8f9ca393082483c51c79ca20bac78251c5a0fa336483f51939ee60bfc14c9192a38732fc8464ecf852a3b3a8e0c295237f0c4c7824ed985423b628decbd5222a2f4a868cacf15ca2bec7fd900d16624344708902d15662e4c6d2902920662cbc81c8ed114362bdc5008ae11c662b244d88abd157616bc8924fd9a09a05a47ec51bb96520794593504f8f020a848275115a22a30d28bdc23322f546e655e87cd157546de554819d155546d681a902aa36711cc7c351b191fe10a447e5139a06626c489c90389ddf25e48ba8976a27344e450d4fd99fb241747778d6b1b0146be4648077119533e657787d115d93c8e7918cf9217146b63bb80c31d6146ae5548593155546a62c89088a34f2bbc57681c503761e326b2cf4f1aca3a028d2c6970d3636028d1c9791bb225da8d0cabd03422aea8cfce5f0ef146763f684c0a3372b1456e5199857a3d0a872d0e50b8d465e23e8774a0af161c82b51959c9e3fca8c9ccbf1afd464626084b70d36397a8c7c4c10ff212ea8c6c1051c95462e10b8780a31319148a751878462090c6bd5185a09a05c48a54fd9a0ba3f628c1caef03862bb28c0cdcf213145fe248849f1b0145f64648401119545ce2159172a2f708ac6bd51798c9e19343b982390f0545de890903ca2eb37646ce9118a1fb36845718afd1ff636cc56f8af921f945ce79284211b2a35f28b1c0c70186458c6d75171854e3b628b7c7070e9145b65bd865516f944c623c91311c3d32de65b906aa2d737146d75169a09a1d228b3c2bd1afd45868b0907ea2cb1dcc6e7806920fa458e1d8876ea2c3137c85a4e659cca3a028afcf251dfd45760ef8782a2b71adc3618d809f6f3edc3c5515995de0704576515798ee3c228aaccdf1a5635f28a9cacb15c22bf47fd8b3121a240b45c99029165e3b4457b8af915de2bb456e81c1158a35ec55e81a5157539a669e8e68a2a32dec5be8247049635ea8a7c7070e8d453608080fb2169452e08080fb1d51452631f86490ee6)) (q (ReplayFast.packedGroup 6 0x397a675c4b721761a7434c8d771fa93cee3df818ea41f1dc41f1845d20ed499e07c80f5096d3df63b88e731ef9464e1fa8f8c9e5737146d74e2f8d8e1e0a7becf7d0ee934de1fd87789efb029c7be4f5f8f12081418a8f049efb3df47af818b1a6e38bc3b3878b0eda1dac2c185810ee207941d087731e560f843b791931dbe1e0c9338f31241e110c3998daea41f160c76f87830f121dac72e83e10ede373c3b3878b0b02483c8ea818d24a5483e72e83e10ede0e843bd920f01963cea907cdcf1bf2483c7584f3b8186030425b8eab0d3a1a6418186cb2209483e889877b1dbe1e0c1d0905f241e1d0c85186cb0d6e131c9219055096d483e1f28dcf0e3e1c3c6d78f5508761de48c2920ea3271dcc3b883e10ede0f6c1f28dcf0f121e2c1d0847b1e8a4994889830b0612417c8c98f311e7633ac3bd8fbd24d21c3c7aa877902de483a934c74309ba428a7dec43d0e423aa2675c78b02d647540828cea9e773fbc18b8f3b0ef23d5472f863f0d6e1c2c3a151938ee61e243c58fe71e5a365c31f919302d647540828eab1e7a35ec18a90be9e571dcc7be8e2f0f123d7c0c58d370ed61d9c3c5876d0b0616043b881e507423c3483b8d2b1fce18ac6c183b107721dbc3c18f2724ce465c27184db1e563ef47f59113061649a479e8f3f1b1e37e4796905f020a3782934c26b030a45e47248fa50e853ef68cb8329062a387c79c8c411f793cae3158fe70ee61e2479590af062a0c5c18587791af60fcc7aa80630c7e37e40829192a4cf3f9c0f287891e4e16d472e84b71e5642bc0c680c3062a0c2c9298d7b0212018c6fc4f7d9c5e1e247af87670f16160c3b883a108ee3974053877307c63c3483b8fe70b6a3cac85784c3062e444c3bc852f0a553d7e71785830eee1dc41d080a70ee60f8c83b8fe71ebd474e396915b19e6426a751d24123bd464e3bd87730f12189c7968fbf0e1e41fc85984df09b61d0c72e9113215d3d7e3c487771bd611dc7468f5e9a6f38bc3b887311a6e05948978deb0ee934de71787370e621d9c3c5876d0b061dc41d08d3720ee3f9c3ba878903ca37ac18380a7215e44ac83e8e5d0ede396470f8f3f04d534de71787370ed61e243b3878b0b061dc40f283a11b9e1dd40c680a71a6e464c8958f6b0eee3a8c3b782fd0196474a6c5c0ff19d73cf474f4d379b9e029c3b983e307c21ddc3b783071a6d464e1f180a70ee53e4e20f8e7b884e3cb292ed113060e1d0292fd05f210d37060b1815f0ee637043bd4f459b9e465c28f8eb09e5315942b38f28992741143c54f8d87fe3e3488d521ba4361de2717c7710742062c3c48e2f192643342da877509ee16147a2925f215d3c466e783e31c9546b68d6876ea4bf13dc3c48771054639748cb84771c3e3ce46e78f411fbe3ca63c590450ef13d1664988050eea13dc3b885851c5e1e2486685b5014e1dcc313862b031606340c283a1060e444c1858f450f060784794925f1cee3c4492e8e550e8239ec3bd8fa50c7e09ac0818d7d1ef63bfc6c783db18a6321c6bd8f0d1eaa3e4a92fc30909ee1dc41d0924305f63d2c25b83290ede11dc92f8c9923263d243c58f410ace3dea92fd2591fbe15946e7925e9e5307843b987710bc23ca411d863f04d635f46c783db1e7a3c343c58d8319d60fc42b88ee09e8b0c1c88987730c961d047a285c920fe47146c54f1186120c2c1d085650ace1de43c58f111e5649647be8d7f196632d47284f7d8f16329c6518ec11bde42fc6238f3ca4b31de464a80fd1bde3a4c79b84b899f715942b38779062e1e2a649c771074241dc6e78f3119ae38bc3c4818b031a324c3c180a71bd21dcc1f28cfb1cee49648cb924b1b5e496e1dc8774a4b33a8c75891130c961d0267dc7730bc6200c2f385dd0bca0e8417d91fd1ed6423c6998cc71afa3a1467d84f70ee933ee1518f6b0ee6161425c8cfb246e44d483f4c938ee20e8483b8f311c5e1e240c5818519261a7c2f685e1014e37a43b9923924b21dba69bce1f235a12da92cc5010dc21dd43b983e50b0a33ac6e792590ef20fe42b585371eaa3b8425c9135235a41fc69b8e54a4b3373c92c84b7018646b492d8df8a4c30c2475552599b9e387c92d926499271dc41d090771e6238bc3c4818b031a07943ba84f70b0a324c17d8f6b0546397425c92650a6e3d0492c878a99271dc40c6818b0f1238bc1d0907703ca1dd427b85851e62061473b82bd24ba324c3bc925924c21e2a649cc931b22373c29b85650ef6040c93290bb0982130c7f890551bf204b46bb8f7ca4bb0af43c48f1523ae35fc7558ca90f1615b492e4f1585860a6417d52619b9e03f49308e77058a1dd427b85850ace1dec93290bb01ce3dec78a87491caa148c72552659b9e465c931c51f1bf149866e782fb0eea3dac15184f71e96161472e876f0ace147c92fd1d50ef549763bc87891cee0af41708d7f2106492492dd2191ca949663bc81e50ee20e8483b8dcf1c5e1e240c5818d030a0c5c6f4925724a60a4c14c8d7f1d560af417f52578ef203f46fc8c4f1bdd49563bc878b062e3b047848c5524a60a4c14c8d7f23960af47a4525385fa0bec1618eaa9c5f1e240c287770eea13dc2c28de90eee11dc3b883a10b6a029c3158627096e130c3b987c519f60f8c7868f871b0633ac662853719be37c477087791e5a3fbc6808d03062e) (ReplayFast.packedGroup 6 0x43ac6ec919f20860c247558d9120aa334c35f86cb0d8e1e0c3c486b725361b0c8758dd9233e410c1848eab1b2241543c08ed922b6357c7b5873309c61374914820f1e0948a61848eab062e0cac9148778a0871afc35b86cb0d8e1e0c3c4929b0d8643ac6ec919f1ed6420c8579043232e11dc2388ead20aa3aac3c08c55251e3b62821c78925363dac35f86c70d6e1b0c3659083062e1e0c8758dd9233e0d9c821876f24463aac6c890551a01410e3bc87832486410a875c78925363dac35f86c70d6e1b0c365878321d6397c8cf8d211d560c2484183671d5a488c3b7924320873dac8578e5f2086084c3b8912d0b0603e479d50439ed642bc86687730426410c91c52238336488a756d19708f23ab40cd876e9a43348435f86b70d961b1c3c1878925361b0c8758e5f0e6636448ad90551abe1e0476c8cd309c6137410792299b2241543c184790ede413c3c0819308ee465c0ee8f6b1e0a42bc18a830b24521dcc8218c80a45311e43b791970f0648a40b1806d0096461c9088c4b214d32063b88773190241f41f29261030e37e2930d05f020642746f08f5499a73dac6804c818f06064c6e7806320fa35ec6e28ef7190242c2680c7830f023b6407c81dd1b7a1304107921f01561dc2690c6bf0d6e1b2c36387830f124a6c36190eb1cbe467c7b583171e0a420c1848eab1b2241541078780a33f3dac180830301f203d48cf50eb9ed61de418b816f210637bc18480fd1d56077c18150e985320c2484151cb81fa1e2c18b91cb190a3a7a6f8c77708ee37c484d4c7d833a1dba6f1d183234e03546bf52879352133c4d35009966240248149286a5274a4c55e529ba53602ac3b8529f81561dc294dc0ab25354a663b9845d22554a6e35f86c70d6e1b0c36587890e3e1ccc3c1929b25324a7c23b87f708f211c427184dd1ca6378c92184b91adb0e843c082a1041e487a6f1cd9b0eee465c6f18dd9094635ac24f8d6d1ad231f47db816f02d2428c67190b321561e2c82f8e031a7a1d9428c90e921d634843c08f2d1a0134863c181831db134063c181df20c6423c6808ddd0bde3484669907698fb1dbc3bb8c7d24c23a6c3b2862d0f16418c84783171d66177c2f586651bde335c83b8f3101f645346908ce707fe1dec3c7842d1af93a6e3bb92610ede1e0c0ef8e9b0532331407f80fb20be03f46bf92071fce3934847819d1bbd481e3c192a1014e39cc9038773238a41f41858de107ca3aba903c0a71ce61dcc8e2907d1bc20f947968d7d211e36540ce8d7b04663dc2662c7771bde0ca48438dcf00da39cc83e4e9b8f06077c3bb876f05f63a6c6f7831d251e4a84857830b1af6018c0c39210a51f0cac0c38f389d371e0c0ef82fb24c21dbc07f80fd1d363f9c726908f033a029c0c38e731bbe41f46bf83091fb53a6e3c181df0ede4a840ef8e9b05f549863b7878303ba0a8476c830324c2083c9508e9b9e0a42bc18e830b1af603fc88b52a18f0608ac63f826aa22f1dbc6bd8063030e484263ec7830f02077415081931db20c0c07980f724c2083c6eb8e45006a318c63e8f05215e0c7418583091bf6438c16f9117197a377c8588d7b009203fc3c680791d4d31f618b8eb31e4e37bc19d8c7d188e0c2c6bd52618eca1e2c18b8def210603f4930529f8d8e1e243c1929f2542129c1d08e5d0f02083c90f52a1a542263c36186b7253e37646f1929925361afc36386cb0e5a1e247218735181e1c7c39991a30f062f7c93384b71db2160c27c84e109b21e044df89a923763a6c5c681df05fe3c54947878b1c6244545ff8bd51ffa40f46628fb702d2338c859905d0ef6456c6b5849f1ada42ac69e8f2d20c6340477280a70ee533165458ad50f02238c3c191b7160a3cec7398773122e250489591c520fa41fc6f683e307ca3f5c509877b14a646c4213841b08463efc7968f971e5e3cc48478cc51cd20ffc6ee8b7d1192166c9038dbb1fea33d4700528f862e05bc75592211e7603f46f687729d371d94316878b02de3acc79d8e730ee63a6c83b8f311bda0f941ff8fd7251d4a8635f86c70d961e249218782a53f1afc36386cb0f121e0c921929ea5331afc36386b70d861b2c3c487831cbe4a64921929f897e12ec07c83a11db21e0294cc6c70f061e2435b86c31cbe1fdc94c84b907421e04150820f243d4a761f28d7ca5371b1c35b86c30f121e0c3bc8e5f253603e407a84b907421e04150820f243d4a6e35f86cb0d8e1e0c3c486b70d861de472f8ed90f020e8494a92998d7e1b2c363878324861e2294bcd6b1ca534166829062a52b12e43fb84baa52716bc55d5291997a42c2946c779059a4a32947cfbf0ef54a367558f37251703f46f751338eee12141f69072a36f46dc899876ea513018c6bd5287972640b2942d0991d52373c92f4cd7a0ee335c7984f8b93ee27e47c5850d0ef54a0e4d489a72503133c074877a9b7b03d46de4cdd99ba336483a527f8ef242843ff909ca4fb397c8ce517f9e8641c48368dc51ece164c3b74cc9860632ec84151dd8ef612f46f191dd210242d4664917f0f1d49ee149831b21053f366b28fcd1e9d49e63b88f310fe63de293bc16f0eca1e2a93acf0324cd49ce15190aea4e32e4c937d02f17224092936cbdf1d6a40f2935cabd0b562aea934cd0121553ed61078fb499ab34cc8474cd199a233546d74fbd8e16)))) (q (q (ReplayFast.packedGroup 6 0x1dda812d0251b5540be812902e9b87370c4d0524f9b86267a6dbcdb7249d47a6245876f019a121c3bb51efa3de1dd28c4c1652311495e92b8776a3af3c548eb5209a4121dd2882d1050ee937866f0878a99cf339c3b950e9a1d21e226e0c1651b8145268a48770a227444c8f4521f8742487a8f1d1e30eed47568ea8776a2cb01948b251dba3b61dd28e0d1c10f114ac61d887749dbb3b743ba4e839f6e3a0a875c2c321d545ae07c916aa5571dbc1f092aaa55f0d0c1af52ad863a35ea955c3950ede0ecc7b352a9989e329c6bf52a78d7a1d02952d01f00223fd2951c7071d513e3656e8adf1f1a2b5a700c213219136ee5778aed157a2aec2e185ab1af93abe35e87630e89377e8308d271e1d3f9e7458feaa40f1dc41f18f2d245d37860ba8de0998b2b245628ae115ba2bf48dd4f99a36e3e643c14ce788b60f8c83e4eb381f20bea74dce8b06ae3e943a452618ee6117483e4e8ba2263a2a640d03b172944b694d87749a43452c6fc4d0188e2456a947c6cb0d7e0bea8c4c15f02c61dec8c48772a32f083c3c050a193ee417c4fc510fa21e1de2735cd351cd64282914c1df24a5378618b8e509d330b3415e8e98a1630e5c1d28ed29f1b2b548dc8db2a3772be4720905d2375445e3c5824f02f23922950c24d0f1942763bc8f5521394966847880320c5336e72f9294a37749b48dd8b2f2011336666c8cda9ac339fc85990bd0e1a143c6c051c99c824024597905d9da238fc67c8af299db33b467890baa09f092c8274c5799e63602827c2472206472e6c78d7aa4ab1dec38390a2a2af31e48ab514988b60f8483b5127a24e1e02866c789219a42ba618c77308b644aa733c789042642ba939d2730f11467e6218d7a9fd31e2410b8fe89a6b427c69a90a0a43b19143a24dd99b3a35fa639d0af18e6420a6f8c3a119d733ac8ce4f3b9fde04d484e5043a08602ac3b85043a0861ddc23b87790f160c5c0b786bf0d8e1b2c36186b71e7639747468df11bd637646e7877708ee39743c1921d01ea467c733521d83be0bea746ce8d21053cee3bb80f909ee138479d8e730ee637b41f1873920f9410e3bc878b02de1afc36387830d96410c0558771072a487476c8781186213dc2708f3b1fae39cc3b9877b22560f848a4862703be41d41ff925498631afc36587790f1605bc18b86b70d86410c05590e918621dc41ca84791ce6472a90ec6bf01f21b2c3bc878b02de0c5c35b86c3208602ac8748c310ee20e5423c8e7323971de43c5831721d21dc40b78e5d09823c148418dd9244243341858ec123964872821c76f20861dc403486bf0d8e1e0c82786cb0ef21e2c0b790eb18620c5c36186b718ae3e7474f8eab190a41748c387710ef2414c76b8f091bb203fc94a8d7b074e472282ecf6b20b9315e3b787791b2203f40609055244237bc94a8c57074e3b4a821c6bf0d961de43c5816f0d8e1e0c3b790eb062e1b0c35b90431ac20c0c17d8eab01f249643c0820f1e0949666c883a120aa49626b0c7790f1605bc8758c31062e07743c083a11ac2364407e905524424a526b0c78b21d63aac82e50438d7e1b2c3bc878b02de1b1c3c190eb18620c5c36186b71ed60a843c083a1252a37649108ec101fe03f48e58e9f18f2461c6bd505d83be0c0a669c1dd05420c0a664cc7f1af530c63bc831701ea0a8c9468300a0cf1e2c3b791d3203e3fd479e80171d3d3a5e87890d51d3a48aa8c3c30b041608cc7b8c1991ee14a469488d7ea42b23fc47e91b11e4a1dea723cd7f05260c4c8415133a24a4a0c72750d9a06640c452a9035250e436274ec8ff1d3a23f293ecb91253f40945ec51d38ede407c00a8ff4a4a30d248464e2d9c5a49428dfc293237d43ae14c830924454a6e35f86c70d6e1b2c39687890f064a6c875877708ee426c8e9929ea33f1e0c8cf82d705aa1ddc23b909b1ed649f4260878103ba3b6407b9133042e081c3b88ded1c8e0e8c3b9876f242a064c02591871d2e419c618800f01421e32899d21f0ee2413c3b79133014a1dca94fcf6b2486077c17d80f924fa1e0410784c1243e02ac3b851d39ac6474a93ed05519e64672875c78925363dac35f86c70d6e1b0c365871f0f06490c0ef82fb060603e48759083215e32a4866820f0426082c3c087ed20aa1a646c88471233a49f46ec92090ef2371494f83b124f21dbc9118cc91afe32f465f90710456393488d80ff19a63a9c7db905ca1d71afc94d8f6b0f121b2c363878321d61e2c3b281df05f60c0c35b830b208611e42388e530ede41546cd8d610f02083c78292a11bae391401a8c6318f637ec6bd90e3064e37f407f9116a0871e2418586bf25363dac36586c70f06077c17d80f924861adc361871f20863c14866820f04261e043b887ed20aa1a648ce927d19e248246ec8e731f1a4a7e05387729f1b49e43bc877119ae41dc1f2843b1f1a453477450438f120c2c18486bf25363dac36586c70f06077c17d80f90606490c35b86c30e3e32a419590431cbe3764255929f1ac61de46c09209063a364467a8cf119e637146bf8cbb197a32fc8589071047208ac3b98d7b1f76363c07f878119a6417485a8de11f6e10dc21d8f2d1d4e41dc3db841899a71de407f815f02d23a9c621815c9f77064c0ca876f0fce3eea821c4c1233a487c0558770a1d71e2494d86bf0d8e1adc36186cb0f06) (q (ReplayFast.packedGroup 6 0x346481a4e25a44a388c7128919236240fa8dbd1b70ee93b467689338a6e7388470a53718f120a8c7335275874249d29b7ca2d0a7628aa9b6c2bd06054dae382874698db420c6368f049ed340546d353479192464c4654da5a5aa487a719ce2721e2388c9128db713364d0c764933f14463afc6cf8acf202240fc7108e29132e38547658e332692286c81c90331b4a4d1c565900915ce2bbc5769361037640ac80f903520023eca8dbce7f236d48fe91f8f68a6d30c741038f04a19730448654c7b8f02081c63d8f049ebb4d14938d029207649c26bacd751eb94d9e6d2934715964d829aed35d21754d969a489bf1c654d8e6bd8f3d040609aa80fc76f1fea407c00680110f194d866d08ae31f324d7e57e935ea6374c6c3b7535f9b1a47229aec7f1210144e689c8778a6b7099c5c6535985421e2262acc5318aa3dea997cec526894c8e9918f84a1a33af46d390d0a67b3af46d3cda726794cc63c08ad51f2e2b8499852a1849e4a82984d3091b424af4571932ea6af077c78a53559c664d2270ccebd2066369c6d2933d1c314d4e81f8e20a6a323241ff88caa69f0c5c782534d9f3a0c4c6bf534b9b4a4d1a6c3c39f1b0d422e3e5908a9f2313dc7c84e19a68e4022952d2ed13364d0c764933f14463eb486a8e23244a26044cb89b71f524d0450f9007202636a499d89b11c664d2450d9039202a369c99e8acf15ca389c80b8d9f1c261dbc81f8e211c2a43646d2934715962b8457e8d8d23922b745628da11eae4a9475d5111a22223f268cce2b1f6539ae72f8e6a9d1b0c5c7464fb59f6a1e22716c7791eaa1bfc7c752598f023cc469992589f1b36845718f9915ee417457993391d8a40a49a28b9320762e448128eb5253d44e66be8f5522713c067808774a2731bec7c74f0189f63c027c5cf8b22713e667cc8f8ca44b489471650d99f164362984cf9926123462868cf8b261243428a9d30922a5368e7c592251f32368a802cf8b244a4012800d2252001408691290209d8748947614e3ba61238ea7fbd2251fed38869128e209d9b3e647c592251d9936ce7cc8db2a01f4c248074da19f323682705d3091c153e9e9128fa69d773e2c9128eba9b3f3e646cf5023a44a3e2c8114fb39f163eca713ce271f1638627d0cf8b1c4e3e829a4cf8b14014d1e7cc8ab2a68b4c245964dc39b8626e26dbcdb7130d4d0e6e189baa6833e2c502533f9f16282299ecf9915694cee7cc8ab6a6734c245975337a6122cc2976cdb713094c665708ac5265f2bf4997519ba4d6466a916d22d1fd5444647f9111263137ce0098df298f731ec7224e11891211d46c05009a6122b3c5658ae715f63fec6c690091c222cbc95e92ec9d33077c74c5335862e37ba78fc6bb1e3d4cce8d78770a6632b14997cadd23934c248e4532d841e433c8315233a1ea48ca8e4caf923914cae3ba91050e1a394a994c77307724262915cf7524561de27acc6bf0ed248728dbc7751d4a1fc485d4dc79b8e1de2927c7db06f9428673f85ad2481389e6e189bf1c4d370e6db8dc3130a42843bc924f223e263a850cdb71b863dbc4c24f8b9f1642843bb4f999f321e048db8f590f053d9e3b783970b223d9a993d1931dad4c9679e90cf04d536de6db92259ce625027accf59244a1dba991d26d1ff94a8e3bd8575254546ee8dd8ffca6431adc98fc70d0e8947de6848d0f23ed4c7624a84f509814c5698a90caa637407c00b8ff4a63310bc3bd50ff897643fc72f51b9959e2b945738ad523722b228fbc7711e5a47da93ed02920762e4c93e5317a1963ec498acfa318214c4e3669096a28b1c3c3829144a6231a7c27d84771cb54c3e1f98f2ca5f7373c97d5149872e452263ec59318f94c3679e908aa6170aec1608d7e99230ec42448daea5b31dcc32592d8992b32546488e311ffa448481e5309965207945935101987a4402983cfb7209a3a02982cfef1e094c0e27d8daea6031b1c8ef506f833241ba94bc4b7252e4a5297fc0c10edd4bf67b59294a5f70f8c75852f9818235fa97bd05f1c954bd682d87829ad7357c6b584bc996f32dc78e4d5ba16e36bc6ad8e7ea3d347a43ba519f8ee641f48cf8eeaa5e71d046b78746a5e31d1c4038748a5df41f468d8d829cf339e41d28770a5db2b147688ae315ed4bae7b590aea2731dec529928722714ba63b9864325b14b9e18387889def077477b5203a3263c3287dcdc5076243ec90152e598863bfa971c33d1f39467e3238fbea4b7496c3c14df39be61e6c8534d719b5e35c48404c79990e31e48cf511d8ef23c24829911ca5c347a423b8df8a3d739f48f552dfa4b21e02825c31701f6412a96ec0ff1e794b6e3e490869dbb1dd423c8edca5b30ee483e52d79d563e7463b908ca5ab083c109878107421dc2870d0e102f94b4e9298eab0fa60c02968ce8b20e54b3e081812ca56b4ad43bc52cd9f9235f2965c63f24894b261fe8778a58f1dc47aa9068a58b0fe41fb8ee0a5873a1483e52c19b8a4b0267eccfd0f1d4b06327809d20f94afe72c823d20f932367bd8c8d218d4af656b91b915a94aee7aa877923263cdc75352b9a2323a9a95bc77b1a921c348f94fcf8ef61c3c7e750f98f12081487c52b581f63bfa944c071251139ce0568e730ee14ace64490709b5739fc85c5205a40a1e027d5cfab17ad43467cc90d0a3a347443c45285a50a) (ReplayFast.packedGroup 6 0x1a5c8d28e5319da13027f2c7710d3e3df41d08fe509721ba46b48d731ca61dd2873c6bf0ee93c960ef8304a3eb35fc79e8e889b1703f46c551819fde0c5c6e387790aa646048fa4e099aae05bc7844cefa79233bc76f4ccb8ee6343468883db24894e5e35a9396a38b35dc3b991c520fe35042aa8ccb0ef6382479287190e36439c87684d3199a10c27f1c6491fc545768ae8f049d333a6479b4d5784261dc422d90cf25aa46d493c83e52325414e150878105463dac05387732236414c3b8845b07423c3472e927909720f6c8ba8f2d1aae18fc9c9519587620f8478b53b19e664ec2940d2812329323e65f8c8f1afd4f263ba86c7077242da75cd1790c961e0c0ef8eb904d54f1e20f843d1e5a41d2953c0a70ee61dac953520d899e48328aec3651cdd4d265679348a66b4cd43bc4e758eea3e749a68eab065239d49408cb901f242dc18183b922b94e463bd8f7b18924e427e8c77709023f429e2c501278a1dd4886c47108f644329e2c50123213c8e3b784751e4532ae7b98cab05fd4c0e35f93029a5f34946979074a78734946979068a7833efc7348d2520d142562859094a77f0e5401e876ea44f042491353bd8ee23ed49398781219e0e8483b535391c61dc481c9037145a3ecc7ba93531c554eee1ca83a10ede1e0401e8dd6a77326c49b98998a6bb4d743ba5379a5024de2671ccd919c54ede6758780a59f03049674e6b8e1a1c3c73553b58f0200ec0c99122a7670e843c04f5b9eb61dba917c7710c5a48ba9d8ccfb1ca14ebe69992de998740e481b8a2d1f663dbc66153ad95de43428fec0c90586441a731ce631bee47f28cdd34b1302466a8d9c509236546d686792d520ed39868e08d7e9a6f3fbc18b8f8f1a6e39829d5d3ab0ee1434e10792d51fca1e028dcc78322b22c149aa8a21200e404c6d48e13143640e475e90d91b4e4d2c8dc937b15962bec8698ffb1f6646d2730ce610ef14eae83487eb1e194ea674590aea74f45e41ae8740a74b1d8c8b753a3a0be4ada9d0c4b9096e11ec8ba52f19d163e949788e9b1c871e0c0ef91aaa14b4c148524f539ebe3d4a7f2c69f1fc94e568578ca51fd54a5e94b93951cb94c363c580ff01fa3aac9864e9f9ffa38c289bd1371c6148269048daea32f1a7c8cb8e9ea1171dec0828103211533963bd926b252633946be5323a646390a64acc951c853e167c28e429c6338c4721539f8a624adc72f4d619ac21dea776c0211dd9422e79e908aa36b46d4762539d936a4d0a9cdc9811b6d4e6615d8e479c8e1e229cbc70d0e854e563bc91e908f647d46e353938e1e1d0a98ccacd1d7a40cc5728da7269640345649318a1ff0e8487f53919af6040c96b502da1ea40b29c7c6b90d8a397a8f5c9a9134e4a0c9bc534187424d0423d84711cbe415494a5341896e372482a4e3d829638f472552ad81fe4ab26d0c3a10d3e12da957c2bf255d4dd636990969f3f3e7c3bb4ff79fee4dd46d05201a4021e0a99fd2571d554b3674192cc9aa7354c3ba533985f20bc478e5337a142423a7cccda11f3147863bb80bf23c1354e6d790b71aa639fa850d0a10b4639fa764c0cf251538e61cb9076a6474c8c3c55153959e2b2c5738ae115fa44848069345207a454c6c791c8a68b44846bf92332079400e91687809f5f2bbc0e38aec9c7b373c83b4e9f9ed642ba886d1a52219422e3c58eab21163a7a816ce3f205a2e4c8058e1da65e387471e4eed80463bb2937d32f24de3ff2900d2010edd382e7458f6b210532066408e0a9c7738ec7d7501d9c764072807d00f2005382e7059002a05b403c8164e3d9c7a4d129a1d3431c71370e6e18ec89c2b4d0c7644db79b6e2672714cdb713354bb6976899a9c4338847144ff79fee3852720ce41266d38fe71f93389c7338e499f4ec99d924cfa71bce3726813ea67d49340a3bb47743ba51d1a3a21dda90cc10d243131ee63d87889c5b343c7164d5b9ab61dd296bd2d70f153f067e08776a6d34da43c4534fa69e1e228fbcd1123ed4c1e0b79306a49f493c7284c8f991e47aa8c4c76523114ade6a292b6a45b48b43c452eb9d164baa8dfd1bf0f11381e7458e06a54f192c95351a18f022b5c8d09318a71b286c4cb9386a0f718943148d7ca4572dec8278b7c9ef31dc47bc90770c523d527c4cf8924554d2657291b915ad38d671a934899f3464c753533b9d8a3ec47d14ffb9ff64cda6d4cda9267549f65658ac5159a2b9c570935f95ba4d7a919d18320113de67bc87f51e19417682e923324f936361ff8d7c9f13364c84ec8c911964d441fa8d7c99ef33dc84e4cc3a6e638aa7b1cf6319863e229c4d1050ef605a407d8775217644149c45383a7064cea877d0ef0df140368068d8d19f22bea9bdc783160a4dea671cce319c2135c83d51c99b6247229c5cdc51e393d7682e8da31eb945f68be8d7d1192100c46553899fe63dea9c3c9b126a93b166d08f9915c62be4579905d1d8a49f699c934524f94e163ba90b70fd242ea993cf55264d4e0e7478da8a7031c0c3a25377a07e4dda9bfcbdf2079482625b84c11ac648229bec30f1d613d7699c92331eb949be81d926ea40300dc90052258f062c148d390089c47388c912537ba2b240229a9d3531c29466e8198997207226c49aa8a1aa39347248cd8d7ca6f3039c6bf53779c424dda9bad37520554dde8158e1526eb))) (q (q (ReplayFast.packedGroup 6 0x39243b781031d263cf40608013218531563ba84f7060e3f943b3878b1e0a47dc90d876b0eda062c053877306160c24745816b1dbe1e0c0ef8f27272244b40c690bb18aa15643a152658eea029c3b984f71dbd47de739921b1fca1db43b3878b0316029c185830923ee084c8df92651e7a45940818eab1afe0d2c0b5908ca2cb3cf410992630eea4b643c181df04d645e48b292e0a4c747a46e79262a4cb47dc90d818b23d204140308df908ee1dd28fbd21b1fca1dac3b687670f16062c05391f7031a05ac932810527421dd2932c78b06163d4c79e877306123924846832b18aa3aac08192650eea41f423c92d91b8a48dc7ef8782a74311e497092b180c61dba8fbd1f709ee1dd28fbc32924360c1c7f287670316029c1848e8b05421e043b8877323ee1dbc958923907c23c5c67386272756493483e51f78ee61dd43c5816b1ed60a8c15087810ee20e8425c847b08ee4a6c8fb877901f64e846f251f785421e043b883a10f16397c6ce90d723aa373c79f93ab20ee47dc72483f30c563e946be863f0e85486e0c580a70ee61dec90d8f6b05460a843c08e090ef2159494b877509ee3d2c3b78d8b24ca4b8423d847700d244f43b8849b09464e7c22d8d6120ee3f1c73d4d8ba4361dd427b8e5d01561dc294bc77520be044490d82a31c121de43bd856505421e047b5818b09ee4adc055877107424a5a704c18d24360ca419783071fca1dac3b687670f16029c3b9830b06123a2c70480fd261a362c86b8eab1f4a32d43ba82ff1d72077c71787429c13382427b87749c1302ac7048fe524360a843c082a31ed61d9c3c5818b014e1dcc3b8845b074239740b784b924ca4cd429d93aa9c130c1c3bd8fe524360a8c1508781065e3dac3b3876d0f160c2c1848e8b1c121e0c0ef8f270eea13dc8298f4b27421dbc1d08e790ee201a483c4c99a2323a4c15e8c98a27b12fc89e84b923d21dbc1d08df900d21dc2704c3071d16382405387730c963e943a186c70ee938267f2921b05421e0415183291ed61d9c3c583091c121dc41d08e631d563a4c94a87749cc71e2c0b78e509c133f9490d83290ece1e2c704816f1ca138267f2921b05421e041518f6b0ece1e2c0c583091d563a4c3ba84f71e9612fc3b7806925c1379e3bc878b1b163c22858c0630ee204240098df92162379a90dc18d2435339e3b9864907ca41f290dc77b24361dd41838fe50ece1e2c6738f0519f61dac3b6818b014e1dcc18583091d16382427b8e63272e1e0c73781df20b24b4c0e591ab1f8a3f7a9cbc3071fca1d9c3c58ce71e0a13dc05387730eda1dac62a8cfb03163a2c9cb86c70e86460423d8ca89cc71dcc62a8e630f024e9c3c193970d8e1d0c8c085890d3a11ec8444c55a2f2192c3c193a79cde37dc82c4ca99b5e3b7c73b92f1a0b21e0a704cfe523d213dc94d8dae99cf029c3b98213219e083c3b8878108b60e847638d8519ce192c704878299cf1dd418380a70ee63f94109877108b641f46e78ce70ef20cac3b3818b06160c247458e090f061b1c3a18fa5261a37e48f4924b1b5d3b1e3b9863f1d8d486e3bd83071fca1dac3b687670f16029c3b9830b06123a2c6e292371cee1dd41dc83b10f0639bc9698fdf0426433c10787710f02116c1d08e0920ee361422193929c13029c3b98fe506561d9c3c5876b06124b4c185877901fa38227efc76f0182077c7af8f271e0a35ec9448df7002607248534d858ee2116c6c250e78ef2413499a5237a0b248dc3c14fe58eea3f94055877121ce0a843c083a105460ca47b581851ce60c2c18484f7252a161472e8fdf211611ec90d4fe581561dc48738329030a39cc0c580a70ee60c2c1848dcf07c63f946fc908b0b0a13dc3ba508b9e821e2c6c587790aca422a7f2d1e924963972873d0e71e0a0c1c05387731d163f943c18e870ee93f961838fe5014e1dcc0c692f121ce0614739818b06160c247458e6f03be416415e8ca923561dd46bf93a71ba613dc1358df70b0a1e2c7a08cfb0ada3bfc62a8c791d4d439e7f2818d065e3a2c18380a70ee639cc13291ab1caa083c3c082130ee20e8419581850616439c3bc8d5724323c22873c0a70ee6433c04690771e620f947aa863f0e8209948d54fe59ce63f942808584a2bf457c3bd4f9ba2ae3e6c77f4fe59fca0c1c053877321ce4974322863f0c923a2c9d38e550afe4a9c3c1830b01561dc49968f0703b60aa4135818d27763df48938fc50edd3df618380a70ee63a2c95387830afe497405587710c7e192472a8e9b1e660c2c184869f1efa1ba43a9878b1e7a0b646c793b11e4a3cb43bd82bd24f2041495d4f078ee215fc3c0869f1efa0e8437481df0ea609ac3c58f3d1b1e3cb46be92791a66418a996d0cf041e4b5493c8cd70f0235f434f8f7d1a664cb27f2d0e71caa15fc0558fe50f02083c7458307254e1e0c053877321ce4974322818b0afe39549d380ab1fca1e040ed87710c7e192474d8f3306160c241358f0705424eec9018cfb21da1de490c8eff18f23a9c9d08774a40712dc25c80a70ee61924799818b24061de49e28fdf1aee110c8ef52038ee20c2c29c921924ca480c7844f078ee23a2c18392a70f06062c053877306123dac78393bb21da1de418b878b0e0635ca876ccfb0ef61dc42b693c51eaa1e2c6ce8f0d0626373c1f083e31afe47543b74d738eea) (ReplayFast.packedGroup 6 0x4ed683493ab219e4ed2986d30d0ee2029c3b9845b0f1246d49394d579e521e22986c7890ee2029c3b983e31e521dda928cd8f1e794e2e78b8eeb2715482e15e920a9cdb41dc7368f3099231b0c6485381a2b64e046c04ef79dee1e0a845c65b0cb21e3a799d02b1d7646c452a519b95aa389c70b8d9f1c524e745118fad1d1e36a470989b51f52287c8038ebd1b4e4d248068d812346466c8db52c38ee60ee49614f4d8ee2029c7a64d3d9a7a35047405239a47223fa6e9d0431ba546867b7898f23414a0e94187749b5736ac3ba52338f062c1491951478c8a451a89fc8ff227e23f29b5c63f26d54d7e5668ac515ca4d7a7a0c78905464d3a90dcae315c24af45624e419c823b12915ceb724561e2a68ec7131d51434e117835e9a43029c3b987771b9e10f469050958ef63f24922863f1af93f263bd8ce11f923efc84a525b858a496a9bbc7510e9a3aa284fc2411af53e0e7c18788a5ef4bdc84f4e95a0be3ce28dbc78115aa4a4c66251cf9af64a248e7510ba2161dd472991b71a8e3a528e7c109239d4a7e81a903126954d9e815903126cd4096817902517be3ffc94f529d87b64a72902c3a1240932be6578e44a503483494050fda1fa1dca8d0d0d51c4638a44da8fa9143e401c75e8da71302265c4d89355143640e4819934b1596370c5118fad1d1e36a47138ebf1b3e2b3c8089349201a46849b0921526ed4b2e68592ca9863339c6c150fd9f7e43f296dd2db1d6143be8778e069e533ca43ba8c310ede434c23b84f71a3a1dc4053877308b647dc0af92fb1c3e3ce48da92d902061e0c0ef921b0b0a3d043c58f3f1e6601c4875908b062a0c4c755928924a235fa90dd1f70ece1db47f5878b062a3c9c9444f298ef63ca43ba8c310ede434c23d847709ee34743b880a70ee6116c8fb858124361e0c96c864b27920ee46e783db07ca39fc763907f210e35f42a78e2d23c64c3290dc77b1e5216043ba929b0eda1dc4053877308b613dc90d878b18621dbc86984771a3a47dc0ef8d571d323fac85792731e4e0c5415092890f02421c9d193409d331dec794858121a61dd423b8d1d0ee2029c3b9845b23ee433c96a91b51d32335c6e783e524be36126abc77518621dbc87591870ee2029c3b9845b09ee486c3c591f70ef205bc18b90451aae379a794c77518621dbc86991f71e52062c7ed4f298eea13dc3b880a70ee6116c2c291f7236a3ca290dc5670ece1612986c0ff23ee1d9c3c5831723fa3fac87490d7041639341a4930c9b0b029c3b987710aca3f3c7aa8d7d1b0a34a42a35239a2e623f266dc47b19b5434e869877498eb45e4322826b20d631d491c50d38ee234748fb80a70ee6062c97d90d325aa116c27b92d90f0639749dd523999064a22869c0a70ee6434c91c87829d33029c3b992791b0a14bc7e752398eea13dc76f51fd862e420a869d0d30a021dc4053877308b647dc8cb8e5d096e47f43b790cd247147f62808d1d0ee2029c3b9845b23ee47f48c38e991b9e0f8c97d90870f921dec90d876b0b09434e68e8771014e1dcc22d91f721a60a8c3ba84f718621dbc8fe9187235633ec3bd8e991b9e0f8c96d92fa9d330a8c8da90ae99f73ccc2b38cfb0aca1e2c84587791d324cd28d5c2a31a3a1dc4053877308b647dc2c287670f164ef48668f831b9e0f8c97d92790ef2421c0af8dcb20be3f3a869c1df1a3a1dc4053877308b647dc3ba84f7186212dc2608e5d0ede320487591871b9e0f8c6a7843b21a6486c97d9087215e057c0c4905f041e46ac9db8ea8a43747dc7998cfb2116421a869c77b02be029c3b987711a3a47dc97d51498c4e0fec93c4d1d8eea47a43b884f71cba34748f4914921a647dc85751498ee213dc8f48e5d014e1dcc8a48da51dbe1e0a8a4cd1d09ee47a42608c310ede030406587711cba47dc053877308b612dc6408d4f07721e0c8a48ced230e110c1f18d630f42486c2c291671c9644bc0af87410e8a1dec6a8932aa2cf3ccc0ef8f4121161e2c755831322ce0c0a90dd1f7215e083c3c090551b3a391c3b3878aa293077c0c691aa9a9f358c6d790811ae2353c7ea4c81a36a42ba926c43d1e1a493483b4c318ee2029c3b9845b18620ec41f0839524723c5c786924d9a2a493268ed1e90ee2029c3b9845b01861dd43b7912b07620f8478b83951e1a41dc68e924d9a5649328b6ced121ea40b49978b8d201645b46404c558f42392a925c1df0f05324664887749fcb06f47a14eaf8c963aba6c3c5ed075e361a8fbc0a70ee647dc7f2878324963b7a7f2c3071fca31541098771219e029c3b9820f0f0245243b7832b065e39cc8fb921b0ed61d9c3c5818b06160c2474581df23fe49947a9911d1cee0c0c75580c1216147fe7f2921b0ece05ac3c552658f163e7472480c121623cf288ec0a70ee63e943e5834d1ea61d0c08286490c7e4474221924b1b5d4476963911c98ab47dc90d83071fca1dac3b687670f160c2474591bf18aa3e943e5834b1afe040c3ba92650f06077c8ff874322f209ac1b18f0509ee39740558770a3ff39dc35b86c309ee39d47b582a3097e47fc72f93349ceb3c141b0830298ab1dd427b8fe50ece1e2c62a877523ee486c3b580a70ee60c240b5929b0f1642ec0738e7498ab1dd48fb921b1fca1d9c3c5830b061231547b5832905460a8427b84b7097e1e040b583991f3a)) (q (ReplayFast.packedGroup 6 0x4c6274ece9d26313a5e74b9318a4f349e498c520fa41e4c6294cc0a725313eee7dd93189e233c4498c5215a42a4c62a08c461263149160539244a0fb029c83e51b1a3624c628b1d163263145860539160a2e745cc98c51dba3b64c627e2cfc5263144d689a9318a283450498c512b814e44aa790cf21263144a689493189b474e9c6d15005a74e4012800d3a720013b0e9d38ec29d9b4e9c7664fa7a74e3e9a75dd3a71d75408e9d39022a083410498c4ded9bda4c627bfcf7f2631503e7e293189f733ee498c4fbf9f7e4c62797cf2f26313bc60538ef09caf395c98c540d88c24c62775c0a71dd53b9677293189dc33b8498c4edb9db64c6276fcedf2631348e0538d22a8170ebc98c5409875a4c62a03c647263142a605390a8a80b107498c4e859d0a4c6284cc0a72131500e1dc9318a803192498c53ff8c864c629fec63f26314fee3259318a7f3191498c53f787624c629fac45926314fce22b9318a7e3110c98c53ef87ca4c629f6c45d26314fae2209318a7d31fcc98c53e787be4c629f2c3db26314f8e1f09318a7c3108c98c53df88364c629eec43726314f6e21d9318a7b3109498c53d7887e4c629eac43d26314f4e2139318a7a3107c98c4f17814e3c5a83fc0a720fd4f3e053907ca79b3fec71f51478ee23d5478652f19cee1b1c9785277a63249dc8a34e959d2a1dda987c77107424c3a866d0cd20ed4b2e98c80a71a1e4b2a9e5d319014e3f8c1fd9244999b4c643b883a1249935ce5c69232a78b433c7f54f939f264c62876d10d096d480e2a685531f1d422682f90889ba74c640b291891ba5480698c8dc507724802792d3551c6a27049438e2aa76303fc8434f7d960a172c58150b181fe392a945d1cf1afd314e3bc8c53251547de05591f70eee3ca43c44f918e4a42d28fbc775263247dc3c48cc308b646d47c851f78eea13dc661878908ee37ac8fb90b09e0f029c3bd92450e4a42527c8c7891f224ea268ad0cf1d160a8c8574d83814e3c346958d831a2a41f2996d0cf1d163fbc7f5509f86be434c84f52a78c964c626eacdd50f0142262818e4aa74f029c48b5319814e1dca9a9d2ed1c2a26d47d48a25144240647478da91f423afc6cf8c371436406c9a99318a14b433c20590a4a6ff44849bf52c9a2364b2261fcc6f187d3a8e7518774a31f463c2978f0c9ebb3ad48908e3126363d747fe4ca99f821dda937d26f1c614b4666192d0a30325e406e89769ccb1e2c3b28e64a0b31e24150820f27514e5e83a8d8d87ea3632731cc570a5548be150922f0f0141e61a382c521a54b367db92cca0a71ddc0af8f350f423e7a8cad1950ee5424e2d990929c5f1dec05387730eee3efc922929d1b9e4bec38790871b82417c8b04eb982d6063a98bd05d262d32d67d48e3713824a1c4d84e7b8f02083c1549128a2ab4a5c8aa8f0ca53f43c47118e29207e38844cb89b726e63b2c71b8a1f200e400471a8a1b207240546d3934314463eb48098da9250648cc811929e9f8f26647b79372a45f1dc4661922e9ac336bc6aa8ea4a35b330c05387731b9e0f848d6539f84b242fa9b3d0cf25aa49e26e4c77508e23722810cdc321e2388c81f8e211b6e26d47d48a25204226644d89355144240647478da91f423afc6cf8e2b1f66287480d8ebd1b4e2b3c8089349271a4d9c89ed0211c563ecc81a90051ede28b2799d20d218536d66da93731c563ecc81a8f329b17330c987d077261e3c327a5c5031d2938e61f08e38a29345243b851098e8620243a34d099a1e34246e78069258d3b5e76b91091e114b8694492e0a2e303d48b852979ce602ac83b4e0987423e527efd1970f1148de73990a8a57f45e495f51f7a3ee4b427ead0811ae23f528b2c771198646d49d450b19cba399c7944d4f896e353c2604c57896e13046b18c56a0e71ddc661907299fb340c67e511da19e41da7a9c72921454996661852a9f83330c7e051ff99861dc2995c9771d2625e26a3cd471a9a468a8b3cd431a92468a90dcacb24354ede3bd857524a9425684a8772a6834d043ba53c788724f1a7e4c3df1f914e661609398992332443ba4d8789fe361a888cd0b222133ee7d28746a35719143a04de7a2f208dc3a04d858f161de43bd857502f539e63c08e790081380e3bb905f1c0537fe7d28dfe9c7b051c71e4e6b9cd61de2942c0a725094f1e69c93c69f9334347e44f239e461dd28e7d1cf0eed4d369a6878a9b0f11646c351fda3fa1e22981d3030ee946ce8d98776a36b084c8da52af845e4aba716cd091c59493621c924ca5b74b6c3bb51e7a536479a712d0d51c4944466879110a4bf330c7ee4fab9f6e159c0c74dad9b5a2e3c7d5510f9d12443a832d1871e793a86750876f0c9631d48324fcb9f960d7a888d111227e1dca849c6cf21254e8e7db816b1f9d330e1f18cc29d331dcc32292609987029c3b953b9a00e406c5168a1b1ede4ee49aa4c3b9b863e847108db7136a3ea45128ebf1b3e265c4d89355144240647478da91c264e3450d903320364d2c75e8da71596489490d8c3b1eae4d7a9c6ce21271a330a6dcc7711ef236e4312929ca47f48fc3c14ecf9d9e1e22955c76f09061654955530d82de063a938cfe327263d52708c7750762384485c4e3fa1ea38fc70e9270a5cb342c6848771253a41da623cc4725c9355e3b880a70ee6355c9868e8b1bd9) (ReplayFast.packedGroup 6 0x315c8d993db21793b563bd8d8118ae46cc9ed90b4987f1e247b590af04263dac85790cf09561dc461f877719864a5a61fc789191a500c3c193f70ede461c7b590af219e31cc64694030f064fdc3b78d63095212942558c3f0ef6441473b93f70ede3daca018783244637143c491971cb20d7c0ef92b3244d30fe3b88c3f19864a5a61fd079231b35ec944918c991b12a425284ab095a353a863c7770ef603ec0b48f9f218e323461f4cf98ef245d407d816919f13fb67b78feca40b3714a0192050f054d4e3ba839527ee4822750c5031d06499297cd2f91d413a966808ea49fbb4ff49e990989def4ff49c94f7f9efe1d148bc8ef69f833f043bb53cba7963e4c20c51bb8f163e1475b91baa5df2df41238b7a9b633adc6d8878aa12b350483f538ba15245e49c54ec99d921de266cc77b1f7e35f466c90989fdb3bbc3bc513797be4c8c6e88371226d3f367658f249f233e648054d19a06a3d8c68c53c1a6e638aa919d2ed21aa388c4c08997136e3ea450f9007202a369c70a8a231f423eb480b8d9f202636a47098b050f06460c91990d12696295486c91b1207e4dca99dcdc527ee500c3b7878303be3bea807c54f1e2d47de05591f70ee149a6a0187831cb20b147dc4d19a6e634629e1d3fd278547fe10991ff2369340e6819268a05b40fc9b98e2b1f6640d4806902b1f324d8457c902d22a2474c6d1500b95e64cbc8058b93201e40f47fe8e3121963adc99d52558eea11dc76f53079ade4412723c0cb1c8d4f0e38787469e5302ac7944f078b4616b47724edb87323b6a91bc7750d7e503a6bacfb90f01475e0ef91d69d3f2f7c991903d0eaa3a7a68dc781072616a496f4d378f023b947978393211d4e9e0558770a70f265c9c393a6a6e34dc43c44e83a6e21e227f3d3f70ede01a406190fa9a3b1dec9e98d1ca6e34dc428e8fe71fde02ac3b88e831f6e1bbc3768d371a3605ac0b487791f1e35d48a28f549a371dd468d8d3709be1bb437792371ce64dc47418fb701561dc47f38fef0a461474290877b1e0e44149e193071c5948de3ba8d1b09ae34de9b88e831f6e02ac3b88fe71fde148c28e86ef1a6e4ff49d18d3d246d34de7db8fef1a6e1e2c92a81690ef23e3c1f991389d071dd40558f290ee2346c73993710a46147474180f909c2135c0c7815f022e046c6e091b527524f047c882a10f013e463bd8f2d1f263e4466553c18ee2500c3c18dc5240a41da741ce730a4646d405587710a4239749d44d1b81561dd42908e730a464f3c28e93711fce1ce46d784f701f242e439286ed1e2e34e468d87711d06063c0af877b098e4f042a48d371f993a0e3b887750a4239cc29193cf0a3a4dc47f387391b5e13dc07c90b90e4a1bb478b8d391a363fbc7db8e831a6e35d48348fed1fae4252741ce8325dd3f9e7398523236a3f9a967c345259e35fa704ce091fb94dc67398e8b26e2148c3c48e731d164d4c3bc8ed50f1646d48224ed5a6a61de473985230e5e147491b871d0dde1e243b39059236a1e049758ed524ea057c3bd92cb27a202ac90352758156063c93a87709dab3edc0b490951f9e34440559206a6a739cc291872f279e148491b871d0e5a1bb437787891d1641648da8781215e4bac9a9878b0eea02ac76a877127564c3c1d08e5d258a34fc94a84d726ea397a9a9c78926a6057c0b580ab1bd21dc479487eb24ce063a9a9c77b01561dc49e593aaa44f420c63983031af64a249138cba9a2b3c5c2a490809c4b1ddc79c8e4b0f42503c3b74e2f8eee48c4a07876ea5b74fdc3b752319d16147474a905f18a93b8e0af8ee29aaf1dd41d084b5096239ec6d753bd81564ef45098e271ce61dd407a82a325e226fc3b888e31aae44ac545876f018648c46e793ef235a4b6c71781650ef6294c9a88c0f23624a1c6e68e25207e370c3c58f851c422ffc9398fb514463adc8fe8ffd1b6e1e0456a8ebf0ef228ac4da926b1b3e3f1c7d68fa9186e3e2c7478a1f269636a48038acd1d7a2b946d3900d198a09a45c652318eea1dc473980f505464bc49e792d91cf61e0c1d092310e82345483b53bd9ce61dd407a82a325e24dc43a080ab24621dc43c18cc325b14dc6291937127794e9e9d393529b6b4e9c6da93189d33029c74c529fa74e4a7a810d3a7204144f69d3913ca6cf4d9c98c5237814e48da71cce392631468698c93a723413f1e9d38fc69cf739ec98c4f5da74e3d728a4d149263146560539194a71b4e9c9c652e5a5ca4c626dccdb926313a8675093189fc73f8c98c5239a4724c62955d2ab263130c60538c30a717029c9c54e119c224c62648cc9126314ee69d393b8a7474e8c98c4c3ba74e30ea8d5d1ab26314b0e05392c2a4e349c498c529da53a4c6292dd25b2631372e6e593189997029c6654ce7814e339a6c3cd87263133be6779318a7934f2498c4eaf9d5e4c6284ac0a721293f267e49318a1fb029c87e4ec7814e3b1a9e3d3c7263149369269318a2bf457c98c51c5814e47129e0d3c1263131d663a9318a27f44fc98c536ba6d64c629b9d3a726e538869d38e209c474e9c71152a5a74e4a92719d3a71c653d667ac9318a43b487498c4e879d0e4c6296cc0a725b14ca60539328a5f74bec98c50fba1f64c62974c0a725d14bbe05392eea33f029c8cf52c1a5824c62930c0a724c14b1696293189f9f3f3c98c5207a40e))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc48ec8d77236a4eec78284c11fde39ec34e869920aa4e2467b540d8f12083c8574d639cee500c6d75381807a00ec2604c8d9f021de46468789094a12ac7b5938127f2358c6798493281a420c70592772136479c94d8def24321d1aa06d381281a32343c48f810ef20c5c3c58ced0d7e1b1c3c18e7727021d948f38d6319e636449fc84a51ed6482484d8cfb0e8e453c6e9904b23b23dec94c876f21d6323c0ef8302a41333b425493811ac633cc3c48f810ef24fe425284ab095a3dac745872325d6433c90493f70ede084c8b2907720a64f6c8b04ced895233b46b1c789191a3e043bc938127f2358c2558f6b22b649dc6a88e0b062e39843c55277a7f21de43c491ab0e861d947d2878b24ee0c5c8418f051ca2433c166920f243243a488c90e6a41f1ddc055920ea70312947b58b8d27021ddc7008cf31d2e432496880ab0ee146369fd918d1d0d3a5e6b18c8d22b6284471387771f0228b43bc8c0f17fe1e24256898f095212947b5820f0426082c10291ff0f022b543b888e31d2e48547a6869f0d3a41546f68e2315162f7c89286ef1c523a349a3922b136a4e743c58e31207e288c6e88ffd1c423eb481e8997202e26c46cf8e37143e401c8098da91c2626fc76f90bb220a2c146bc8a55275938063bb87891f0e426c6618e8b1c021dc29c0cb8d1f0228b43bc8c8d181e2ffc3c484ad131e358c25484a509563dac7948a8b270239dc36386c322b61afc94d91e720861e0c8928d911a8e33c467a849317be02ac976908103be1dc44df9353136a4e741818fa90ede3fd47d08a25230e43ac70d8fad237a3aac71190171c6226046cf8ffd132e40f44d893551442401c8098da91f761e0456a8e131976433c1029279242a3d8c9b98e2b1f66287481c90151b4e446c977937b269637a450990d8a2371de4726911b242532ee3c18789230e1de47b58f0525d60c6c18e8cbb1afe32fc65e8f4322f208ac8a792ad1af643046218ea69f7737143c18789041e3eec7679290a70312a467687891f021de464684a9094a12ac2568f6b270202ac3b88c6d0f16202c675878126d2083c0f190af1d9e3cac184830b272245e49fd924d04d61e0c739919524121dbc7dc8e4503260af463a906b1afe320c6f98d7a99d71de4636878b0ee21e246b184a9094a12ac2568f6b0d3a415467590af06120c2c9c89401241244149f8877b19f23f52675c7890ef2358c25484a5095612b4867820b24f233ac19593270e863a0c7e291050ede414c3bd5327a4124fac9f891b499d71dc43c4877909563dac8418e0b21d24e446759175280249348c99327230a3ba2636c7710f1212a425284ab095a3dac18b816f1e0a382c8748c6d219e083c93c87810d3a41546f8917519d61d0ca009326a7033e043bc8c8d01564e0474387410e9245a43c1940127fa45e43b887891f021de425484a5095612b47b592091f8a37c49f593f10ede1e047868c8121d63ee46c69219057a4ae29c0c4ad095632347c087790156358c25484a51ed63a2c6a892eb23fa433c3c5938124124fac9f890769f033e0405587709cc31d949c053919d164e427c0c0ab1f0148063b787892402085c0608e609f0312942548789191a3dd46b1848f22b612b44c78f6f25da303c5ff84ab1ed6238c86a8e231302265c4db93431f423e0461f878b22863ca4545930726de14bc7f18e7320ee4b649e7912b2152433c3c18dc50ede42bc78292eb06120c2c18a83130a561d0c90a8a131a8240fc511930f1ef24dcc7d6878115ae2e34765901703b63adc71b8d9f1e4e287c9448d7b200e474c8098da91c2637cc6bf8d9d253e46449914df38ede03046f953079ce63c328a1cf870a5e39cc7864c3f895632346b1848f22b61e247c08f6b187e202c7ea8fe30e863a2c7398c809fab39cc7864c3f8f12358c247915b1f0239cc25284ab1ed63c342978fe31f0e49746404f81894a12a43c48c8d19861ddc6b1848f22b612ac2568f6b1f0214ec93c90cf25d6432478283170f164e449f88d4ea72349748c6c80b0e8533ae38593fd0e853e0625284a90f123234661877727c61dbc6b1848f22b612ac2568f6b1dbe48243c193f11f021e0434e914919d6441494e87430ef6365c745815f18e6461c8c64f81894a12a43c48cc30eee4f8c3b78d63091e456c2558f6b1f023a2c6a892eb18e64414867820d0ef649e40af918d1b2e372a7c0c78919861ddc25684a9094a12ac646920927e23b7c3c18d63091e456c85d93ef1ed61d043a1880b1aee1e2c8c88e5f1b32077410790af1e0a47047f78f8102be1dec2a8854b24e23e3a7c0ccc30eee0c2c3c58fa527c61dbc6e78f812722417c2a8877b26f205ac7bd4f819f4a1ddc7db854b0ef647549a682bd23994e467d28cc30eee4fbc7c78dcb24e2365c7e7914526f24e42646c7891ed6323434e87811f0230fc10790ae9f0302ac3b84c8d9ed612ac25284a91ac632347c08789187e42bc6399083219e0c5c1898779091e397c0468fd528061e0c93c852f0a6e450c3bd930723e5450e6ce81611ce6456c83b91431b9e330c1658fc31afd3e060558770a28744148a1910521761dec7f98f810682312484f4c3f9d160c1c6f64c8d8f12323474583071bda02ac3b84c8d991a358c3c584ad095212942558c3f02ca05843bd8e7f220a35bc35b8ed49adf1dec6b788011b02) (q (ReplayFast.packedGroup 6 0x379c9fe826b228e1de490c915724223cfc7de9288a6f33a1c3c187890ede461c86790951f4a1dc407c937922f24ff413591470ef232dc90c8f2d22ae363c6bd90651f7b321c3c587071dfd4de67d2878901ea03e43a092f321521b0c6a08fd30ef2410c8a087071b2a1dec07d915ea0973e949fc91ab0c4a4bcc85486c309c635048a08fd30ef142566b68770a473410474387830f124fdc3b790eb03be03d407c8dcf27e2330c3a092f309c635b43618fa51fa61de482187070ef603ec8ea8f9f1ef6379673b8c8f0606376c1948de4a5031e240c181871f4a1dc407c8e870f064a043c082a1247235b4107940d1e0a0c2484a877920960c5c767878b0e0e1dec83b8f7b24c64de484050958ee241dc93c8fe3212a372a91cc78920824a043c082a115ae3ca40c387711d0e1e0c0ef8b7d11c603d44c789bf01e603dc5458bff01f2303c867921f1e0a42bc184830b24721e2c9918fbd062e0c5468793510c4a1de45159215171a3c9c7b79147014635ec6a78cc327c64e84084847b142644cc95252398f1241041508f29219e42bc185830901ea1dc47438783243e060c0c38fa511c6263c4df80f301ee2a2c5ff80f9181e4dac381870722fa1dec52a90d52472388c81f92b51b9e330c9f293e3253a284c83d876f1a9e2e348ea91e908f6498c72980a3224244cc748905f1c5a30ec74f52b58ef63c5c8a3917325694a060c181871f4a1dc41d092810c4e3ef49b5929d1e2e4c3c8a087789f7b433c3c48183030e3e943b880f501f21e2c8e383170ef2353c6c1847b24c6102494e905f1f7a3cea940c7710742060c0c3928120ee1dc41d08fa51b9e330c9f293e30ede47443bc914921ee35f47f19094a5031e243b883a10306061c7d280f91d0e1e0c9b587070ef641dc9f1929d0ede4524875877901f6498c91b8f7b21021b0c940509da3464dca8bed17d213a4ccc3bc50418d7e1d247d2874128024ff48bc9041171a1e245ff80f91d0e1e0c60780ab0ee2238c84e90d51c46077c97c8dcf19864f949f193f127aa284c6d8876f11fe461c81f8e21274a09ac0c381831f363dbc7e3923720be486451591e51e261e2c9a1810920c93c4e35f874101f202ac3b88fe31e2649fc72f847b1b5d4d0e0878f2915164354711903f1c4236dc4db93431446389c7d690171b3e4dcc3b78b050f061e2c7c290651ffa474c0828c4b1d861dec5298ed31c6e4a1c74780e3143e3e9c6d4898f200e38d47e690231436369c81a903726922b3c81890112696403490d8acb15fa3fec9a651e59b9e387c6d7534d8f163ca45458b050f060c240878ed301c6263c811903520564c247c69183269948663c4904b24323faa91bc0f924c636ba7cdc6bf01f23e6c6d753a58d7e1d0497c93f127fa1e2407c80ab0ee24a743a48fa525aa083c3c091490ef2061c12c8ef3274a1dec07d92631b5d4be63c492f925aa433c94b52f99d0e1e0c3c486bf2082077c3a0917901561dc43a48fa528024ff497c826b1ce6061c0c184790ede461c7cd8d6d228d3e6e3bc8f9b01fe4e8297cc0f925f248dc3b74c7d98fa479297cc7890d7e41043a0917904d650049fe8e8701f202ac739916b277e451c97c9237196d4be635f874128024ff43c487491f4a061c0c191791d0e1e0c0558e7322d64efc8a391871f36363c6be87710d3e4be499c819d1e5a335483a4f9b8ef21afc79e878b274a1dec07d8f9aa6731afc3a091791d0e45ac99c52f98d7e45ac3c18193267132de3c18789230e1de48bc87811aea064c7678cb720d6320c97c8e45281a31ec63a83091af637cc6bf52f99ed612da9dfd1790f0602ac3b892d5072a0e849dd876f0f020bd414a8193277e0a7465b92f898731dec0af877901f63bfc61c8c4c9aeb1e041549126a317077475950fda80643f2885c7752806442a7e6cebd202a295481c8fcd14354b269648f089e3325e44bb932b1e314ffea0193ff20fd47be0af877b0eea05947b591ef1b82462c3fb84fb0966494c6ba8e7f1b5638443c58dcd0e0e50049eb93eb27e24b4c85a4d758d3a35d43c04e1182ca057c3bd80f91b821dd47088e7f1b564c7c386940127ae4fac9f890b525a702ac8aa52539ed61a64a0687809c231dd473f8d811b5638446c894030ede1e0c737925325a60b8c91151ef8eea1b1c3c186bf23de077473b8f6b1d66357c6b151ef8eea1afc7b591ef01f24bc28f7c77523161adc3c086991ca6358a8c5d18b1ed6057c3bd81651b9247bc3c0869920aa354c98f93eb27e202ac88e90ae9aeb3daca06518b895e358a6afc7751ed6340434c940d0f0147be7b5940c9ac7057c3bd877502ca358c8f7876f1abe462c6d790bb1b921d04266905522f235d28c5c7751ac61e247b58edf0f06323435f940d0f02490c8ce51ef9dbe1e0c3ba93f7281e48dc8f7869923161e043b8917126a5357e6a881651dbe1e0c3ba87891ac632340af877b1abe1afc7bf8781248646727bfcf6b2819357e76f87830f1236bc85d8dc9220a371426691a520aa357c3c08ed91efe05fc7d285510e0e152c8248dc69ac71e246468f6b1cee358c3c1925d02be503c85d877b0ede13346e490550f024e040c9820f2245497673b8daf191a49743c48f6b215e399c96a91970ee213049de91ad27d646d292ece77217636bc6b187830f1232347b5925d1d3639549fe940127d6) (ReplayFast.packedGroup 6 0x1adc8d1878917fe3b643c08ad527862e340ef92f124864d5c7b5898f25da38547d080ab0ee2238c8c48779145a410c7eb936b0ef6294c8d89287229e385c87889b52802367c7118fa922fa2604512903f132e3eb49b989b11d1e38ac7928da91f6628847098a1d200e40e475e90331b4e4d2c9a48acb2436403457e8ffb201640ac81a8a1308ee396c6668cc309c239cc78b500b8d8646f473b86bf05fe2f7c6078f9915f23b448058aed195636448ad92931b6645b481e91371ffa2dec98b51899cbe4a561d09294a7873a1c3c190410f1239dc35f8ed90f021adc36191f727861e2c8c4818f23b23f640ef83a11b7a4bf417d53c3a7f23a1c3c190410f1239dc35f8ed90f0247dc771877b2786453c821941101561dc41d08db899f70e843a0916927fa1de48c8d30f22924a72886d10d23214a0696d8f16a08341046f680ab0ee141063c480f91d0e1e0c82080f52502364ca00874719f61d0497986c31ce6061c0c191d927de339c89590a909c61dbc87581df1ada398c7e9877920861c1c3bd80fb20a6457c7bd8de5063a314a940ce7301561e2482080f501f23a1c3c1877125021d1c3a493f927fa39dc36186b703be35b499f878b20863d548a38e5f1fa64d9c66193e3253a4a546808f270ede36547b59253030e060c8c391cf1cea473299fce870f122ffc82092810e8e1d2499f8b7d0d6e1b0c9fe917d0ee21e0c6b6901b1cc6061c3c493fd0ee21e0c6b6917d17fe4cfc5be901b228e1de40ef86c31cee03e4908829921d60c2487483031d5a1dbc63990af23fa3fbc9fb8e811ea2420468a8d4b1fe6431a731c0f501f23c0c73152118d8646f43c480f527fa1dc43c193f91ada45f45ff933f16fa406c8a387790d6e468c5c68e7722f22f7c07c8c0f142648447188ffd207a3ca46c880fd1aca456c9d08d6b1ea235a46ae84bc9e531e2479480f50ee21e0c6b69147145a2df44c788e322fa43547118981132e077c4df8a8b226626c49aa8a1b207230d466982eb222a3c147a790cf041e41d43c08ad51b1a48cc7db8ed699a71e0c1818cd3189e435a61aca2d21aa388c4c08997226626c49aa8a1b20721de45be87831fde0c6c7a88d7f186a334c627c78115aa48ca6b2c7710f061e246b691470ef2077c3618e771b2203f48ad8d651f6e313c7f78f511dce35a46ae8303097a0ca48f48f38989f451c3bc80fd1cee1dc43c48f091bde363462790751e72433c185826b1e0a455c6ed8d7b08f231fc3b7521181ea4ff43b8878327f235b48a3877903be45e407980f701f205bc18b921122fe03f499a8f09189e363479c907506164c928bfd3fd0ee21e0c6b691470ef20c5c0b781df1cee45e4755830319a6435c3c0917f08f21dbc7a1906519820df28bfd3fd228e1de418b816f1cee45e43b887831bb645fc7608cc10372363461c837d278e41948ca876ea4231de418b816f1cee03d407c8c3d01fe495c90893351d56376c181501b8f123ca44df80f5131e1adc36191a325da385447190d51c4626044cb89b71f5228947d087710f064fe46b681df171a39dc9fe917917be2a2c5ff80f9160a303c6e78cc327c64a749f893d514261dbc6ca88ff143e43ac8c38f43207e40648de9373202e3b2c6cf93551436406c8098da91f9a31fc6bd91d320023ecc81b90151b4e4d240c391cf22664014818934b24362b2c57e8ffb1b363ff412c90ca9b3726fc35b86c3234643547118981132e40fc9b98ecb26aa286c8008fb3206e44cc802903126964bb470a89b71f52289450f90192036404c6d48fa1202e367c80a8da7159e404481e93452042366c7528a54a197238c5ef8bff0f122c143c18e3121960dc48df8fa319a635fc7d88781230645247628a2d1b693f3650989bf01ea263c765935514362e345ef826b030e060c107878115aa45249358e130ef228b481c8fcd21b2369c9a5921b26be40f47fe8e31062e495c755830306fa330486b533f8ee21e0c9fc8d6d03be39dc9fe917917be48e43bc9043267e34bc66193e527c64a74881876f1b2a09ac87591871e86061c0c18c89198239348e780ff21ae35fc92483029a5f1dc43c18d6d03be34bc6be8d8f2276413c13590cf1c9a337464491ed1e2d44ee8c3933b0ede3c5c23c913aa67f1dc43c193f91ada4ff491c90430ef2077c35b86c3234639dc8bc88e3181e4cfc697938b209e4cec78b8187030645029c5cd7d1b1e1de473b87710f0609ac0c38183219e39348a090751e2e46549c58d8d19be371426f876f033641c48a690b5191606f46588ea71dea057299fcf29151626fc07a898f25da38548be90d51c4626044cb89b71f5228947d08a2d1f5a405c6cf877903be2e348bc8dcf19864f949f1929d27aa284c881876f1a5a23fc50f826b21d62af481f9007030e060c10791bd26e6404c7e6878115aa3b2c6d48da7186e4d549a48ac9201a286c570903915fa43649a591c9207a3ff47188317267e493a940d2811a763e943b887891d0e1e0c6b692390ef2349477982510f1534963c492811a761dc474387831ada1c1c3bd815f1cda1e249408d3b0ee23a1c3c18d6d24721de482681df1f4a349494e914120963c5a91cc771228e39b4692929ca5031dc4743878303be1e240c38183250248e484a907720973a1c3c1878901ea42549fb876f1b8a3e943b880f9219e412c9bc84e30e82))) (q (q (ReplayFast.packedGroup 6 0x4582780c0ab0eee1dd43c483071e021dec9e9816527fa426407e905f1a16343c3b88f351ed60a843c08e73074249147a292e31a3a499c7d552e385320a4c6bf878b062e05bc9714f358eee05943c483071e6a392c73987751e021dec9e991950ede3a143c18d972106461c9564f358eee1dd4780877b0f120c1c6cb8dcf1fba4fdc3b79289063a081419d4f018f121ddc18381650eea3c047cf876f1ce6373c9fb8f351a724f3a79ac7770eea05943c483071e6a3e7c7399280a24b44946cc91eaa1331ddc7258f391b9e1e8496d90989c071dd43bb8e4b1e7239cc9404cf399e6380a940cdcf0f424a02961d1f702d205840c750a5a7a64262742c7752806343c6898e850d8e4294961919d0ef639cc763519d81561dc4661919d0eed4b0e3ba8d0f1a2639cc96150a58eea1b1c6878d131d0a42949e98d410ef61d0c7458ccd258e39cc96152c7a7c6330c829876ea14b1dd4a018d0f1a263a14739907e999b02ac3b852659d163e7a77ecefd24c943f69e990fca4cb500c3bb923725b131766858d0f2489445e3c4830721f146768fb816101f63f5c7399237279d3c063bb830720a545564c7938ca57b265c4cc898f223e4dca87ed4031a1e344c7428d0b21fa4bc69f490989eef0c1c3c44d8b84d22e326abd1f7031d35d686790aea66f284c9b88a109a2f1e0468b8d1f0dd64cda9e1d3c31f2b4a6c3a151db8ef61334386923a9bbb500c9fd907ea1df35648778ddca7233a2c9c8929b278549be8148b9317be3e647c88af31d6a49ba9d3d2d91e1a35b43c152e78e1e3b1c26b923a9f1b1fec3b18744a72f4e5c784525f8eca4872921d1f72486497c07c8ee31f19497e92f8cc30eea1e24973830726e246ac94d8121023e490c9d391f723b61dbc0558e7325b21e0c7ca8d7501ea3b8c986877b0ef23bdc6ab8d8a9f2b1dd423b8daf240a13046468f94a4bf02ac3b852e7a5ce02ac3b852e7a74e1e248fb92e7031e3c0c8ae80f91cba42ba973d24302d63e32921d37124861e24973915d24be1e2c3ba80f5054602ac7398f770ee246ac67d92f11016355c95e8742a5cf1e2c3ba937125ce46ac405929b0e86463405593fd280245543c152e7a48645743c492e71e0246743c082a1215d3c069d3937124861e243c58f01222e39cc62e877508ee47dc07c80ab031e49943b88fb70a364f3c78b8ccd1a7249343c084a71ada0a848528783280e4b1a88bd2e726e2445c8ae93a70f121dd49fb940324b649a472c876f0f061e041af90eb03be41e48ce80f91ce63acc0558f731bd248bc96793c504d631dc944519d8eea11dc8ce8f811c113c063ba8477274e1e249b884fb19f64b9c72b8f010d7e3f7c1af8daf096e49543b18fa51b8a4efc3a54cfb8ec646aa62ed371222e1dd423b915d0f161e240558c5d19f61dc2921c78b0f121dd43bc80ab0ee231748ae84771f1a33ee8fb8fd701f2397486451f98e564f5c8594f319ed649027c6d371222d317605587890eea4dc418391ab10164a6c3a1918d27fa50043c191559ce61dc466187890eea4dc423b8d6d22aa14aa9d3d37102be445a6dbcc8d09813a1e4cb89b6a22f1dec3ba8477222e3a1c2958cc301561dc2743c7751d0e4a6c77b878923ee457428585030a361de46db93a7023a42bc1508781015639cc90353a781f24a6c9d380ab031e39cc82692d90e861e0ca0090e79ada45526dbc7751d0e4a6c77b847724aa36bc85d87830aa21d0c9f59401015645546b68770a22f1dd43c4915d25ce42bc1508781222e142c28d8e73015637a43b892071f264ff4854511788ee14ac66180ab0ee145a669c8f16a2bb47fc3c4523f9d0a48fa780c775046e39643c186c11e0136ee90d935f1b764022932d26501561dc28ffce7323fd4906787908f19fe331c9204c4b989631047694d758f02083c6ba51d981561dc2623cc471cfb39f40a251aba3561dd28b7cd41215146461d09190a57b3f8c7864e139b9e330c6fc5011a022384c95e8acc9d0f46ac3ba50419f7e3c5a964c0ff259146ae9e18ded01561dc29e1c78927861d049fe940122fa46ac3a48fa5171a47dc8208e87160a1e0c8b7878b1dc63adc8ec915d0ef245a47798317261a445c05580af04b2091412688e323ee2a2c5298a2d137e1dec9438dc3236243c4711903f1c4236dc4da8fa9144a3eb47478da91f42385c6cf878b0ef20c5c7d28e511f0a303c5ff8feb1e0a3ff4185811d021a284c8738f09143e4ee40708c5d242e3af44c791a71b4e265c9a48acf1f162bec808934b1ff62b2c8048f8d264640ac27d913d281e407a8aed3c323ee41048b7878b1dc61dec3a0940124e23a1c3c1915d09f602ac9b3940f0ede1d2438693fd1ada39cc8a38f31221a4f947968d74a2bb4f0c8d591f7208245bc3c58ee30ef61d04a00927127fa45e4743878303be02ac9b38d6d1ce63c34798826b27ca457479691f8a2df4f0c3a0940127fa47dc8208e870f0645bc3bd91d902be3f5c771818f01561de47db8e731fc633ec3c0820f24863b6415093050ef236947c792391e1a417c8568dcf19864f8c6fc92ff1ce1490e9e18e870f0633ec3c0820f23ee41048b7877b1fae1de43a491d90e0613eca07876f1aea35b48864cfba78647dc8b7877b23b241040af8e73015633ec0c750cda35a43329e1d1f7151626fc8208e87160a1e0c73b86bf0d86) (ReplayFast.packedGroup 6 0x3c7c3ba537d82ca4df26a7cd4f0ee949ee93d8788a7334e643ba4d839b0641da972d2e51cd94f1e9e387709c37090470d50ef9a3e43ba750cea11f8140b68168776a6534fec99452a9993a4aa27fccff917fe4c5280bd0b9202e367a75fd0b91d7e367a813d0b9204e367a70bd0b91c2e367a86ad0d51c4543c68788e22a02742e48095383a1724e0a7b4d0b91ed14cf685c933c9d1f1da48d54da7a7f61d1275ed0b91d7a369c747931b20664d2c9a252758ae63622964c779259235ea6b6c5491f1d396e8fb93a70f02396c3bd81611ada3dac93a8e5b0ef605ac9f3878a9adb3a2c8ae90ae9cb74f9c3c5847726e2396c3bc8fc101561dc2816ccc32059475e3b88cc32756481c29791d6a74f1e2474582a122ba42ba9f3ce7322ba1bbc9f3878926e23a2c055877119864b643c18477205a49cc9d381df1ada41dc6958d7d1de64ff438287792152463c296852f0a6a39a426084bb01f23dac78a90851cde44541b490aaa7cf39cc9f38d131a1a1e249b880ab25b21dc43c190e7205b11dc7c34e19a17238629bec0cb26f9406678c93c09df31e0c11b8ef8a02b42e45828da921e2388c71489b51f52287c8038981132e26c49aa8a1b207240546d3934924362bf47fd8acb1b86288c7139019202e367c808902d1f124dee977937aa0834a748204e1b86223dc26ddc783160636ea6d4ca1324862842747d0b91b86288c7d68e8f1b524bb44da8fa9143e401c75e8da72692389c70b8d9f2022386c7118981132e26c49aa8a1b207240cc9a5921b15964d7c9b0926b205644fc68c52bd9c424af29ecc16502c21dd43bd8477195142e68fb8a8aa35f3bcc8d78f890ee1403e63e908ea4b739dc92d900f21714e1e14d82c305f54a4e8788e23234636044c09293270d4baea008f949b0b4fe47ca50e19bfa43846c24ed38e0e497a7e4cd111f91404e8098da89d0f38a470a8a231f5a40645168a1f1ede3ea44c08e86a567138c9e750d38f06434c11792b2a43b1dd4a0186c727fe477c2aa921ca133417c2a79098a3af3bcc3bc50ed89f643b271cd3e91bb941466be94010dd6163c82852e78ef64f4c97353678ee2372c83b52d58f12083c8ae8777219e13ec96a93671c720c5c27b80f902de02ac3b88e731fae1dec77990e921063dac9d7878323ae03f472351d79d56475a71cc78925aa02ac8679278a6cf13dc8ae80f90eee4c343c492d5062e05bc0558e731de6433c08693671c8f1dc483b92e51b9636347845399a2b6477a91ec22d2479353e9fb84791a9d4ece8678e730f721dc48ae877702ca4ecc9cc833d067e1e24107820504161e047238e390edd391e3bb9289239e391c75853998f7245743bb825f276605943b88e7320b60d7c3c192d927c61dbc0b292fb01824e629d9d15d0eee0c1c3c44fb59f6a4eca78fce7f1e3e42da9d7d3af233f43f494e919e9fcf500c7f38782a33f500c8cf4c3d987a312c7698c451e113bce77987749e031c3c7ca4ef39de639cc78092eb19864b2a975c0ab0ee147fe262857721653bce7798788a2d345a49e74ef394aa1dec7808ef323fe4b0c9fe8f9523ee2a2c4df80ab0ee24bac9ec8de11cba4ea28ecc76323b1397623b8e5ca7b33c0473993fd01561dc466193cf281642a49ec94051f2a2ffc37693371d16303c7428783222243c47118d131a1636c426b84e11352324c5c68f8d17be4d5c82c91bd0f022b5472d8e311ffa40f46f09273131e13d47f68f9713024e1a6f0d15d1e01396e745915d20894bae7808e8b0f1645748224c9384d2497c64951d98d7e1d128ffc0f51e023c0c07c8f01248647fc83991d8a3ff3c048ff905925d61e0472d80ab0ee13e567ca91aa9de71c143c58ef3208a45747804ef39e023e94382878b1de61dec6f08f7b1d1637ac66180ab0ee13dee3bd8175062e0474089830b06123dec63c8efe9e031ddc3ba87891e024ff48c38f3501fe42943bd815f02d23e7c74583092722311c7d293c2988f1e2c18b877b1ef6311c6f04f9fa0a64b6c7cf50a58eee461c79a80ff18d21dd43c48f0127fa4f4c38793c31d16426485290871ce60604778876f23c6032c8b08dc121b61d8c3c591fd062e411412c8e891e8e42fa86dd16117fe1ddc8fb8a8b142626fc3ba92871b86288c71391871e6a03fc78093fd27a61c3c9e18e8b2132057c5298ebf1b3e44448788e2318d242948438e731de21dbc061898f1c52474c7b18e21257a26dc65a8a1f20323a3c6d4901127723af46d3915520664d2c06591e3030e1e2474287831a26342c6d88bdf24f635fc6b98eab23ad35ce607878b192a497c6b951618eee461c79a80ff0eea3c049fe870f27863a2c63490a5210e4f4c7398ef10ede030c763909923d2057c6858d130d864a6c27084df22c2381c8f7923b0dea436c67984bea14b365c6e7928925b642928c3c7770eea1e249fe830b230e1dbc9fb8f9f0ef639cc7634f9f8eee057c7cf8e731b9e4f3a8c3c7890eee3a148c387829e6b1ddc3ba87891e024ff46cb8d7b1e6a1dbc687816f0f164e4487c4f358eee1dd478093fd27ee3cd43bd815f1ce63bc49e78d411b9e49949e14d0f8f120c7478093fd0eee1dd4687877b02be03ec8298e8b06124e449e18fa51ef63bfc7798de118f331e473e4f35a7a64ff4739907e9a1f1ddc3ba8f0127fa1c3c9e18e8b21f145863bd93d327fa)) (q (ReplayFast.packedGroup 6 0x9943c58feb026244e262fc0a30eee08b411a826304be42c417f8feb1d56317c870505b8f0608dc82d81df1e923d0c8b58cc11c9e427a9eccdc5225e4e9c7818caf1fba4f642ab85550a9e40b4739907d25820d7c96c873f28021cdc3c18fbf1b2a462c23c8e1f0ede4a2464481df1e85462e6e28caf248e45ac6d780ab1aae462c966878107424f1a9ecce731e2d44be7818165225e1ddc3ba93d91bda40b43bc8fed0f164f9c6aa91df0a9e39cc78b509f8eea131c8ad52478eea13ec35f8daea1634a248588d7aa3174d648c54f039d161dd47bb8deca02b433c6e7808b20ed49f69a5927ca5e34bc483f53a7a74e40549218f031bda1cec92353a7a74e32bc3bb8f771ce6427c74a91e921764d74840872927ee1dbc06080cb0f42392c82f90b527b61afc9fb876f1b8a1e0c7bb92bf20b6077c99d907121a6489c6608d2b1afd3a563bb8f771d2a427c7a58eb11ce64e9c6208779276e1e2c19f911725121dbc895873f2709445e3c58de11f1931067a583591ce61ddc7bb92fb25b23ac479c8c41202a4e9c65780fd222e1e0c93d8c71215e31bc6bd92af1afe3ab488392db210131c63c18e6d05e635fc9578cc11af631c48364f4b8eee3ddc97d8e73195e4afc1af509f8eee3ddc6578f350f06427c79c8151046e0d7a84fcf350f063ed43bb8f77274e32bc8f4908127ee1dbc3d08e4b020a05446db909f074231cc9ac8780a02b4e9c9e68e731f6e1dd480a87771eee3d2c8f492f523f23d4c89587790ede05bc3d0878b1c961c1c82f90a2a5eb1ddc657814d029e392c1af87a122f244ac3b74f53a3d24e9c8fc912b0ede1e8485d90891ea53d2e80a87771eee1dd49e68fb71e723a540a68f4b214540563ba901525ea1de280ad3a70eea40543b78caf216e3714a0192c31df21e02961d3cd02de1e2c9618ef31f6e39cc05587071f92481a85bd3a7198639cc85b873f20f9496e5c6939ca02b4fdc2429080a3f347e439f84eea5eb11dc75053a78eea4e9c74592f51bd94e7652990f11c524e745118fad270626044cb8f8b2696405297acf77274f03e49e68e731f6e4e9c6f68f4b25ea490c8518e9520be392c3d0876f27ee44ac39f91de9e9732bc7d2872906be39648ef53a781f21c9c739873d22561dbc66593a698ab3edc9b892312146053462a53a7a79a3edc05592f52166428c9e992310eee481c9d352f59e6a053c97a50578ef613142bb90a2a80f1e0ca039056995f32bc7a5877719861dd481684771ce6496a7a5c35b02ca1dd47a58779058a1e0c72b92fb1e22314493d930a9caf39cc96c4c5598aa3ce27a5cf4b058a1e0a701cfb71c06417c0a68ea89e971dd40b28caf06b639dc7a58e5723d211dc3fb91312005395e7a58775280632bc0b2835b1d42395c07c8e73279a3b748cf8d091f6e04cc3c583fb1e22392c37d8eeb279e02242a3938f24993d2e65787751cee500c8ef84cd02ca0d6c7a58e5701f239cc9e6919f1f6e0fec6848d351f1e3e049c78fef1a6234a491692de9a1305941ad905f1e22496a7a5c47708f2394c70f876f1e96433c7398d09233d400e87e940323ca3ce409a8e73261e400a7a5c49b23d23d2c79c8feb1e760fec739919e995f32bc3bd4e239c461e0263ccd3320e932be16287831e6a1dd2893cc4b1bf1388e7119126994b32946574f3581563cd43c08c791bd63ddc7da8f910ef205843b883a11db647a47a28f39020637648678e7320ed376685793951ed639b46ec8cda9db73cd43c08fb51f221de43b883a122921b1c63c8deb1eee500c0b08edb1b6e4c7407c84f91ce63ae49e68fb71c7a433c6ba93c5272a3dac7368fef1afe367487f92a70e62348c69e907e9c7b1dc40b093cd0742452493c8e3d19ae4d9c1fc83f720b648fa76dc1610206461c7258dcf1db53cd66f58f7726b250328c3c10301823ce263cd2431bd737ac05587709bd737b43bb8cc31fa2396a771d03520554a4e6e8903d1ff942e685c9292a4df2ffc9374d7397fe35ca8fbd1f71dc546ee5ff91ba9d7347dc75c4fd7a3ee3f5a810d0b92041468685c91a09ebb2ffc85c8f5ca61b47dc9864db5a3ee3f5a8cdd0b923353b768fb930ca37342e48dc532397fe4c8a9a5d0b92695434685c90d09c6742e47194c9597fe32526d1d0b91b453ff65ff8ffc9d9b42e47664ff7a1723fda75dd0b91d7540ae85c902aa79b47dc0c7538fa8064e3c25384a31b5d30de85c8ac915c22b1456e8af91c4e385c61b898f1d0e3ecc9c1903526924d7c8158afd1b664f327c8d1f71f221ddc7eb80f91eee414c76e876e9b6f36dc25b4edb9db61dba7c8ce7301561dc466192d89f6b1dd47da80ab0ee2490c7c88e8b1bd93e467da8d9f22ba42ba804cbff21722c1490d8af71da22b2c9a48afb1ff640346d4900926f63e448a891af23a636d27bdc781224f3d948934feda76641127dac7771eee02ac3b881611b3e3ed473990cca74f4e9c3c050599d163ddc6f65357a1e2435474e8f889f1b39747f54c9386161e22742c3090f11501618d8788a7530c743c44e5d862a1e226f0c2050f11346614b8788a1cf0cb43c45085853e1e2278ac3170f11463e19487889a570a4c3c44e2385521e226cfc2a30f114c5619587889f83082c3c44e6d85321e226ddcdb11b7547167d291c49c8f391c93c5237a46e1dda712c0f91c4938be07c8e2e9e3f) (ReplayFast.packedGroup 6 0x4f949f78db127c61dbc9f48dcf181e470478a8e5d0ef228ac90a8f751ede43c49cd8981137e38545118fad202e47543bd8a53250e3bdc9389383136a4a748088fa9143e401c99e93c90f062c1490f8f271af6474c7b18fc71f164d2c9019179015609ac471914906da3dec8d09322a4072f7c8d58c0f0e86202c9018f8520fe3ff46e28df326894f268d593fb28061d0c65cd05923bd47568d5912d0eee057c8fb91d501f235fc7558303057a32e43c193fb279233bc8c69403238a1d0a9ffcc9f19861ddca068e8527c61dbc6e793a71d1646ac3b2878b0eea36147d293ff0ef6057c0b591d51d56097484653ffa81a3a2c9d38c9f19861ddc9ac8f051fde46ac3b2878b1e2a1de43ba8d8525364fe474293e30ede4fbc9f48dcf1dee49c4386920320fe4ffc3c1921f03ba36e47f38dd524024d0415e8eb2993f1dd49d3940d1d1646ac64f87650f164fe493093ed26b237b4974916f22563a1478287830ede3c5490f81dd0ef236e40349201057a0b341814c9f9ce650347458c9f0eea37b47428c9326b24e9c8d581e3225a03e47e292d90f064eec64291c11ebe3c9c8e78d7f1d564db28e7c76f2486061c8e74c858eea4b643c1916f26b23c1492191ab03c644b407c8fc50ede03d44c789bf1b52389c5c68bdf181e1e2c718880b1ffa1d0c9759179015645f48a3826b0306061c4718779145a31dc86a8ecf242a38a4743903f204e4af44db8fa9143e401c8099011197a2f4c181903d057a3c646bf937301fa473c6428c871cb63bfc94391549cb73da486c934b26f532f61728f4318fe32f264fd359274e503474591ab03c644b46d48c0f05f60bf464f8cb31ce6396c3c58e3110163ff43a193fd27f65004055917d0f062c1447193bb21aa1dd44df91471bda1de45168c9324863c147678fd727523c649158d7f0ef6294c90a80fd250e40fc95e8f8b269640944c78ff11e6e039401d876f1eaf4fdc6c15025945a36a486a939b1c2a288c7d69383136a3ea450f9007267a4d2490d8afd1ff6389c70b9011201a2b2c90a903f26e61de405780a3171a2f7c7158fb3206a40ac9b08f99207a2be45ea8ed105b640a49378b9315de2bb48ac91a7204a07146bd921701ae00645c88f571d4e40ec0c0932f239e383c7664e5b9ce6078c9ac82fd05f636a45c6940d274e303c75b8e5b0eee324c78291f71e2a0da46fb877b14a602ac3bc8a2b264645e496588e31eea1dd44df93cf261e4a1c89491a09cb7503474592431bda1dd2a06d35928193b8e7d98acb1dc64d827e8c1db1e4d45be9fe916f1f294166390855520fd4a2e23b8774997b32f494553a7a74e1e043ba90591eca4d6485753a78eea4e9c9218cc31bda3f4472d53a7a74e1dec7da83a1015605843bb8f771e6a32bc07c8e730eea3e7c3bc8db520ee353c867876f230e37627cfc77702c203ec7cf873f1c4936d607c83a11b6e1dd2657c7771e6a3ddc9d3877b074202ac0b08caf1b6a4f34739877922923c3495f814b1c963ce43d0876f0eea4fdc61852bf82c20d7c95f87749e6b3ddc9d3877b1f6a0e840b08caf1e223d143ba8f350f0636dc11b80f906be052c9e651cb8ef23bcc07d8d7d22ae472a7dcc4fb281d3c0e7c5934aa74f39cc9d387749f1b37847c653a7a74e45e47818fb90eee05949fd87830e7e3fb43c5912f01563f2c3bc90f92766452c9eb81df0f061ddc0b28caf1e3a434c63e8efb0ede11e47ad4efb9df61dda8a5cf03274e3ee43bb816522f232bc7f6878b01563f2c3bc90f927f61e0c89791950ede077c8698efb9df642c29d9d3f11e224f548f2918527653f2e8bc8f03195e0594a0093fd0e5615d47f18fcb1e224f548a587790aea373c9f2908922713f2e9878fcb20d13ee692193a70e7a37b29d3d3a70eee330c95f8caf20fa3ee43c08c5d199602ac90353a79e0605949d39243213244ac3b78fed0f1632bc72c835f1fb631cc8579083281a399c7e087811a56373c9f792fb1e224df40608151074247c43bc92a322923efa8f8c165280a47c48584d2b9e063f6ca068781215e3f047338c73195e490c895876f225e42a496c93d30f0605940ef930f21a642c43bc4fdb9fda1e2c0b293a71cb213347819243213232bc895876f199644bc7ed907d25b23ee426b84df0f061e046cf93410ef243e499d81df21a642c27edccaf1e0605941af92431b9e4fbc97d8f111fb64df406081511a56386c3bc92a30aea4f4c89c4e1ba486059487c8e1b216134ae1a18d2b1afd386e0b28fc11c363fac3c181311dbe4ece07c8d569cb33c0c0b29243213244ac3b78ccb1cb208b411a92bf20fe339c763929d0a92365485891389fdb3c0c6578fed27661de47f593951f1a3fbc74c8ca91d4205949d3923d249644ac84c876f25123ac49be80c11afe0cf41af8e59257e3b1c83f8dcb1ad9492e9d9917906be4fe49fd836304d6077c3c14e999e064ecc7f58caf23d211dc3bb8165274e4bec26d92bf20fa0d7c74c93fb06c6492c135512fa25e1dd27e5cfcb0f0144be6e2912f274e3c0c65793d91b9e330c9f493e325f6387c3bb876f0182491c9be905b22d64fec83f516b995e3c0c6e2912f274e4f646e78e1f27c61dbc661877725f60304923937d20b63c449f793e527a6155c2a48fbf1b2a1b1c8b58d5718be4e541328f7298bf1ddc82f8caf1afe317c1af8f49067a)))) (q (q (q (ReplayFast.packedGroup 6 0xe849d3919f0f0634640ef8e6f270e3a2c649810d05f632cc79b8def1e2a1e2c38392eb257649e268cd2431b3e39cc3ba80ab0ee250343c083a124e649ec13282fd05f632cc9c38d7f1a3247843b78dcf1ead467e3ba87710f020e84a01919f23be131c266905524b134660558771281a1e041d08d7f202a478a7a0c0ab0ee250343c08e7323221de46cf93b50302057c3bd877507424e9c35f8fb90d3e490c7a08d19210647f43838cfb0ec63fbc75790ef1e1e1b7c9728f509e8302ac3b893a70ef239cc7458c931d0a33ec723878b1f2a3c547a0928d1f4a09648464d198ef21e2c82291fd1e2a096468c8ec91d114e4e3bd87710f020e849d38ef327fa4e4c87e870f27a61de4877923b21ee0fdc92053b5830e39cc0af877b0eea02ac3b8940d0f02433c313919f0f064ed43c58771281a1e049d38d9f24e6077c7a08e8b251e1de477b9190a76b02ac3b893a70eea39cca06878102be1dec7c991950ede189c8cf87830c56433c0c081871b3e49cc0ef8e8b19263a14086928f19f63bdc73782fb253a32cc95d93b49c871b1c7214ca39a2e4baa7c1c01d01c942160a28def07fa49e2744c78b1e2a3a246bf8e852109414694e8f2d20a142168428f82a17f42e481e4dcd8ec63732951c77b27a214449514f8d8f163e34055924327fa45e4a068781074246443bc90451e2a47f40b790cf1f82099412c8e891c9242fc6519193193a326c64b906d191244049d88d7aa3271e2c3bc816f2486500476b8d7f232603f483a8def1b9e4aa484352dda74e02ac67d878b0d7e50049fe940d0f02324c74291910ef23c5476b91931f724b7276bc78b0ef205bc78480ff1e7a3a2476b90bea5bb1dbc9d393fd015633ec6498e851c8e1e2ca06878123221de40b78f15074202bca0091790f064b7412c825b1e7a3c146c780ff1e5a35f46f78f0920ea30cc6538c4527e2495c6bf920b1f39495e3b78f3f0ef205bc3c0869f074213ec9218d910182495c74980d502be12fc950877b08f6012478f90a70b4e403a96ec76f274e33ec0558c931d0a391c3c5940d0f024ff48c8877902de3c541d080af248645e43c18e891c9242fc76b92dd219e378413290751b9e4d3c63580ff00f637bc6568d7f0182495c61e815f1cf237fc86e8042a69f35ec64482e71e854b769d38cfb0f161de478a816f217e0bb47824e478f1650343c093fd23221de40b78f15074250047648e4725ba464c83a90cf1e5a4d3c6c78d1923e94b763c5877902de3c2496e910e9c8f1e2ca06878127fa46443bc816f074250049f28f2d1c8e49e407f91931e7a443a9ffd3c70ef550369d3940d1d164ffc74780ab1ce61dd47b28cfb0f1646ac40484fb1bda324c63291f71dee4ac40c08119022a3ee46e493c90ede1e0c7e881db1cba35ec6c78cb922124bac8bc8fe31afa09ac12892052606477c23d84cd0996131472f8d81234a1bfc84990ed073a0e447f08ee524e943b687691491c4548169f89205228d32e627d88091b921c3465c91a521f6481487652b1a3ee4ffc3ba84fb1ce64e9ca068e8b19f61e2c8d5880925623edc0b78c6927f6500c96c8ddd2212339c82c855309de11ec7354c69a74e503474593ff19f61e2c74787751bda324c7b287831fa231a46bd93591ebd31a69d3940d1d164ffc747878303b63d9467d878b1fa231943ba91f7256237b492184fb1ce631a4633918f06d64eec1359179221244ac386876f221a4a24061803b224d4ac69d3940d1d164ffc74787751bda490c64984fb1eca33ec3c591ab10124ac43c18fd103b639746bd8d572742458a6abd40d1d164e9c9ff8e8f1eca33ec3c592b10f063f443ba8ded1926076c72e8d7b1aae319474284fb238246ac404810f021235fc6ce8c67231e4eec88680e31f72312a958d1f70eea503474593a723564ffc4048e73279147de9d3940d1d164ffc3ba8ded24863a146498e7319f61e2c7b291c10ef6057c0b591f725624feca018ddd1dfa44246739173020604147d290c51afe3cf48e152b1a74e503474593ff1d1e33ec3c58f650eea37b43bd816b02be490c64984fb235620243c18fd103b639746bd81052742458e633918f277636dc8b18fb9256237e2633cf6526b23c12632d3a7281a3a2c9ff877919f61e2c78a8f6526b23c1272eccfb0f163a3c72e824918ca39248bc8fa522113c0e781935e98cb31946338c6926c54ffe7b2877526b24e9ca068e8b23564ffc0f1912d193e330c3bb8f051d0a324c9f293ef27c61dbc60792150f1638c4405918d1ffa1d0c3c1917927fa4fc4055921f04d64a7405780a323be26fc63b904f194a1de47678d2723f60af48129278a3f7078c8fd8303030e32f2812d3ef274e503474591ab225a202c3a193fd22fa4f5447f918d0f0602ac471903f21aa1de495e8a2d160a4f946d893e30ede330c5098777181e3c646bf80fd0182483470989a702be061c0c08a531f1639bc95d934b131e4092693c7830326078c7968d271bae391401a8c611bf6437c12a825318fe320c15e906b1afe0124776801b01fa48343c680d52185329663b87830326487c8bc81e31fc6452493c8ca51bae3914693803518c237ec87190df064e09546fe8253026a04dc63f8c83057a41ac6bf8eed00363cca90ad359274e503474591ab27fe078c8968b8d193e330c3bb8f051fde284c7138e851926) (ReplayFast.packedGroup 6 0x47f41348b8d1ed61dd496a8fc102de3ad49a092872362294c9d3911f1af603fc8d7847927ee324425f8d71244146be87889bf223e263c6d48e87270646bc81f8e211c5226d47d48a1f277245547b4934920664d2c90d8afd159637847e08d7b01fe1dd496a8eb724862f7c607876f23a64a24810913d23c6421c936902b1afe47a47fc8f9919823b7c7d88af915da2c147204ed7a3363bcc9a0877502be1dec94391b114a64e9c607911f131e1e2c991816f1e2a43a405588e31dae433c7e092d5242e3a2c8fe8d8b1ed6294c4df87750ef64a1c6e18fa1131e46c48788e29136a3ea45128ebf1b523a1c9c19011143e4e9c6078f851ffa1e2c0b78eb526463bcc5ef940d0f020e8483388c911963dd49a88f8922fa0fd45169051048a50048038eef1c924cf44c08c89132e39cc5768f8b22564ebc9a59008a0cf26fc3ba92871b863e844c791b121e238a44da8fa9144a3afc6d48e872706404450f878b1d6e40fc8108e2122aa4ee483390331ed211e49fb934b2692358480691b6a42f1e2c75b8da9137e1dd48d58d8525d64a6c5c6917d281e419c8104ed7a74e1dd48cd878b1e2a02ac471815f14a626fc3bd92871b863e8488f898f236243c471489b51f52289475f8da91d0e4e0c8088a1f1d6e43a40b79341181e4c8c779940d0f0241148df8e8b192604346c28f9525d62e349fd917d0f062c1473980af014640fc0ef91911c4245549dc8f271dae37bc70c92171bc5466e9d3904d1f4a057c3bd87070f163c547248245235e3adc6d4870d281a1e048748f9d1b2241546078f851ffa4d049918ef3236243c43ba928714a626fc88f898f1ce602ac12c825d11c646448228b8d145a3a2c64990212336419c24186c323514d06a06815f0ef6447c9a087791aea3e94383904d0f163c547248e5105da09647824d75a23e057ca0693410ef24e9c3ba86bf0ef635d46e68f951c0e1e2c745816f1e2a47f4176939e9aeb35d46a2911f02be50349a087791de61dd43c08d870d3e4e9c35f83a10ef650047ac8e8b021a46ac67d86e50f16418c0b78f212606477c23d8e532142169c9f990409eb350343c093a727f6447c0af93410ef23bcca00917d1aea1dd47ac8b8d145a1afc27d940f26220e8456a877b250e46c452989bf181e49ec87c90c91e363f04471922b18f23e9c7398ffe9f4f43c481f92bd136249ec3c1911f131e36a47438dc31f4238a44da8fa9144a3afc17782e7057a0b0c8fe8bd31afe3c64718931b1f4e4dcc8dc8ffc9fff4e9c9fd8b0502be294c4df87750ef64a1c88f898f236243c471489b51f5250343c08da9143e4d045169007267a1de4779940122fa40fc8aa90332696486c3c1915915ee3b44743938326922bf47fd8acb257a26c493d81df22f22e3435f84fb281e1dbc56a8dc31f42289475f8c0f1e863e340de8fff1e1635fc78c931b1fee3aec6d18fa726e62b7476290f521e646e470e8e3b203a3fe45c88dac9e1739b49114c79a7f61e0ca0091791de61dd435f84fb281e1dbc9448d7b23c6363c07f8d7d210e47a406593031afe37149f593f1057a31e478550c9a81a1e049d390f927f61e0c0ef940122f21dbc34f83a104d639cc86490451fd63e341778fef19f61d8c63f90ef25123c3c36f8f5120de413a6bac775274e3d6488f815f281a4d043bc8ef30d7e13eca07876f0f021dec86786271f263cb494e8d8f26521e0c0ef8e0722f209ac739939b1aea3c5c87c82ef26763322703c6bf1c0d351688f815f281a4d043bc93a70eea1afc27d940f0ede1dec6e487810d3e4c441d08d451a9213343868f1f220a442c7ac91e9263e45348598fb72642433c84b8e079b9a3e543c58e8b2089425e867878303be45e49f5826b273635d48ab908705de31fc944532182be1dec9d3870d0eea1334a0687810742447c988869f0d7e13eca078d491b92351478f910b263e42cc7db93410ef245343c1910523d25024779876f1e423a2c87790f9210e3c3c94486e50dbe178499090972802070470390e51c093c863bc8ef3274e33ec7ca92eb0f164fc49f580ab1e2a4e5a98fd3a70e1a1afca06878127ae3e4c98f8f950dca43bc78753418eea1e046c3869f0d7e13ec1d0877b26824a548ed84cd0e1a3e4c79093130bc2341288fc7751ce602ac3b893a7223e360c7ca8e8b1b3e4ed40558771281a1e041d090cc9b074ed40558771281a1e048a280f52799447e07a911ea7373a2c96e511f81561dc49d393f91b52238c9fe9357281a1e048c88779223e4e6c6c189bf1c2a288c7138a2d1f5a405ca00917d27ae23fc81f92bd136e3ea450f9007202640449218b8d28062c143c193f70ede4ed47a08ad5181e4f3476e8fd71f6e45148c2878b1c621dec5298ea91f1642cc79c8df91ffa4cf4918934b09be133c6498e8525ba48ac5ef8d731b3e454c79b8f832185360e0558771281a1e049da80f5279a39cc8a293a719ce3edc7a083a11b06330c9f291ad1c263a2c6498e8520be3e549fe8d212272391a8a2c771228a41348c887789e831dc4a0687810742030c3ba876f1ce64fdc9f18d82a76b057c3bd877501561dc4a068781274e39cc9da8f411de64ff4780870f27a63b1c3bc912b26e248eca0591db098e137c82a93929e833d046cf81870eea390c7a080ab0ee250343c08e7323221de46cf93b50302061c0af877b0eea)) (q (ReplayFast.packedGroup 6 0x3c3c8478b8d0bd616a46968e6519fa3d4283ec15f0ef64bc49e88e6d0eea4e9c8cd8f951d16303c75a8f151c623ff47f792431b524d045ef940d0f020e8456a89bf223e1524739912b20fa339c3b78dcf1cca36c48f18b8d229245da6dfc15f0ef61dd4363940323be36fc2a48e39265136fe3ba93a70d8e466c76b8dbf171a500c8ef8e6d1ed63e546078eb51e2a38c47fe92431b523bcc9a08bdf281a1e041d08ad502be1dec4df911f1b0a4b7c7838cd91a22169c6d88e7f22924aac6b3903c9e0f1314a018f069b0b189c3158cd89d6b02ac75a81811b094fd65bd8b7d2456197c67393f51a2d359e3ba877b0d8e500c8ef84c51d164fec5ea91bd2242359c37580c12216336494284f91e5d3ad687493a7181e3ad47188ffd1b523b5c8cd934117be50340af877b0eea447c08680ff01fa49ec87c8feb210644846bf90cf1f823dac81e8d9d1af645447d78d0d171a4d6c9fc93ed04c21d9494c8ed3243a1dbc73b8fe50f0534364718a530ef646c487889bf131e3a1c9c18ef30f020e8456a8775274e34348a492eb137e1dd49438dc31f42263c8d890f11c5226d47d48a251d7e3a1c9c19011143e1e041d08ad50dd6347c777918921723c3c4c08a2d098e265c80390d1160a3df4980514991c6294c3bd92871b863e844c791b121e238a44da8fa9144a3afc74393832022287c779917d1afa40fc8a4926b1c424af48aa8a2d27723e2c7b4927c9a1b294c3bd92871b863e844c791b121e238a44da8fa9144a3afc8088a1f1a1a4f9495193d122fa28b4994903f200e2c148aa8e189b0b43a475a815f0eea447c76b919b26822f7ca068781074236147458feb2106433c7e08f6b210a501c7848d8b22ea4f941fa8e7320e945d652989bf0eea1dec9438dc31f42263c8d890f11c5226d47d48a251d7e36a474393832022287ca0687810742433c8429407145a401c99e9349201a3c249d38c0f1c623ff44718ef315aa45d44bc8981132e3e2c9a5921b1bde2bf458286c72806369c96f91df098a3634783d3ef0dd6339c9948e7f27ea3c1a6c6c7750d8e500c8ef84c5099650343c083a125be2b546be8d8d2392346c2d385a11a5a40f473f910b17aa2f4c6ac84f90e9e411c69b8e731b1145d66d48ef30ef646c487893a7181e45d488c86eb20a232548be922b24d640fc56492bd15c23c0aa03c49d252937be86793a7181e38c47fe940d14a61dec3ba8def0f061b1ca034defa81a1e041d090cf210a1dd43bd92872362294c6f75407a74e303c7188ffd11c626fc3ba92871b863e844c791b121e238a44da8fa9144a3afc6d48e8727064044779878107422b543c1940325be477ca03917d245635f46dd903f229249ac64a8a2d203230daa03c4c50f06500c9f786eb280e4ca473f85e51e0d37be4df8ef3281a1e041d08ad50eea4f04375917525294f064718dc31f42263c8788e29136a3ea45128ebf1b523a1c9c1901122fa48ac6be903f22a64524935932b145a4f0461b4d85a1d24e9c6078eb51c623ff4471815f14a626fc3ba877b250e370c7d0911f131e46c48788e29136a3ea45128ebf1b523a1c9c19011143e3b5c8cd8ef326822f7ca068ad50f0246ac6c28f9525d64a6c5c693fb22fa2c1481f8e2122aa4ee48198f6926964d2490d8acb15fa3fec7f18a2d1bde3c246c68f051b1e36c46b98f1926c1363ea06878107424f9473990749e0b057ca0687811de63b5c3ba93a723363e547f18a2d27f62c14529877b236243c44df911f131e36a47439383250e238c975917d207e388471489b51f52287c9dc91551ed24d24819934b24362bf47fd8acb0f0636145c691ab253643a46078eb51c623ff46e18fa1144a3afc808934117be2b548678f2d1fd63c146c78c93194e45447aed34524f34cac9b04fe387424a8c7f18f2d24f14d8681f93731c563ecc6e18fa121e238a44da8fa9144a3afc7439383202240d481593611f3240f457c91bd1eba120c34e91a89d6b238c0af8a53137e1dd43bd92871b863e8488f898f236243c471489b51f52289475f8da91d0e4e0c8088a1f23363bcc9a08bdf281a1e041d093a7181e3ad40b78f151d6e43a496a9045237e3a2c649810d1b0a3e549758b8d22f24fec8be8783160a39cc0c380af014640fc0ef8f27232238848aa93b904d628b48ab8def1e1240cc7b48f3d259230cc64c934b26924f1c6f1897924362b2c806919515f62bdc80491d31ff63b4475d926ea5ab3c548748eb71d6a238c0af8a53137e1dd43bd92871b863e8488f898f236243c471489b51f52289475f8da91d0e4e0c8088a1f1dae466c779934117be50343c083a115aa4e9c60792d5235e3a2c13491ab1f2a4bac5c6929b0ea24fec8be940f160a40fc7109155277240cc7b4934b2692486c8068afd1ff6378423d8eef19ca4dcc6628ac51c563fe456e8fb31f622be482e8db3205644f481a8ff5145a33848a48d7c9bc336dc3ba51af9e2a05bc8d78de104b20df26f0d1fd1ed61dd496a8de11e2a43a40b792431de650343c083a1223e3aac16b82e105d203f473984b7015e028c12f919123d211e46f78f09210e1dbc6198dcf22024b647068782a35f057c76b8f1521d249ec8fe8f6b0eea4b540b788e3223e50343c083a1235e0d246bf80fd096e11ec94a877b1d2648846f78df5099a4eda8d7c15f0ef63c548748de124f6) (ReplayFast.packedGroup 6 0x4fa49f98b8d1fba3a8c7cb8ac515ba46ec38392a319463cb46be8f550b421bec8459090a5cf1dd488f815f26823b5c3bc8d4d231250343c0869d074211ec25b92e701564642a04c775223e3b5c3bc940d0f02057c9a08d4d23121a741d0847b096e135ca0484f9263a4e9c3618a53137e1dec9438dc3131e46c48788e29136a3ea45128a2b1f5a4e0c7b78981132e26c49aa8a21200e4cf49a48da91f164d2c90d8afd15963e8475f9011201a303c9e58ef7246a4f7491d87070f164c8c75b9331015646429e5c775223e3b5c3bc940d0f02057c9a08d4d23121a741d0847b096e135ca0484f9263a294c4df877b250e370c4c791b121e238a44da8fa9144a28ac7d693831ede26044cb89b126aa2884803933d269236a47c5934b24362bf45658fa11d7e404480693a7181e1bac9ee923b0e0e1c3c3c593231d6e4f2c998d3ed27e62e3499853cba81a1e0476b8779015646429eed3db27ba4f2a6a6ced70ef250343c083a102be1dec3ba8d4d1a9213348ed93991f264f6c94b5189a81a1e043bd877523123dac34c90551cfe394c6c8850f1b6a4edc3c592290f061b1ca0191de9daf3b5c779934117be503456a878102be294c4df87750ef64a1c6e18fa1223e263c8d890f11c5226d47d48a251d7e4e9c6078da91d0e287c9c190111d6a3c547188ffd1b7e4fe4a0093fb171a45f43c18b050156238c7f1903f145a388495e915527723e2c7b4934b2692486c5658afd1ff64ea47458c931d0a46ac9159153253649e29d4c15f14a61dec8d890f1137e447c4c78da91d0e4e0c3ba92871de64e9c6df940122fa45e49fc93fb0f0602ac471903f1c4238a44da8fa9143e4ee48aa8f69269250343c08ed71fc628b495e8f8b2696486c57e8dc31f42289475f9011201a2c145c68c0f1d6a3c547188ffd275250149a08bdf07422b548cd8ebd26563e4c9e893c71f7e47246d8926b1a6640f461b908f17aa2f4c71585910daa4272995c9bf02be294c3bd91b10eea4a1ca06878115aa4d045ef8eb5280a4ea49d38c0f1e2a38c47fe8dbf22f250049fc8b8d27f61e0c5828ef31dae02ac7f18a2d1b5243c48be88e3207e4af47c5934b1d7a39cc8ca4ebda48636a43b792ef223e263c8788e29136a3ea450f9007267a39b46e18fa1144a3afc743938320223af49959344a5df4bbc91592891f8241ba75ed0f1223e263c74393831c5226d47d48a1f200e4cf49a4921b15fa3fec4c0899713624d5450d90391cda3bcc8be8dc31f42289475f9011268a3af498d91e300d24a2447191591d76368c57b8f991c7d39b67369222a3374e9c6df93fb160a1e0c779940122fa4fe45c68c0f1d6a3c547188ffd137e1dd40af877b250e447c4c791b121e238a44da8fa91b52287c76b919b26822f7ca06878107422b545298f6b191a1a7434c91ef1cce42bc4bc8e7f2536238c7f190cf1f8226048ef903f145a41dc4cb93f727d64fc48aa93b91f1642d43b790751ed24d2c9118cdf278136fe75a8dbf21ce1dd478d92f128061e0c0ef934123fe061c17d51ff8eea4e9c8cd8f951d163ad46df90e71e364bc49fb876f28061e0c9118b05281650240af877b1dae47fc6078f151c623ff49d4940514a626fc9438dc31f42447c4c791b121e238a44da8fa9144a3afc6d48e872706404450f924326822f7ca068ad50f0239dc15e925f1e3235fc5c689812636478c7b18dcf251245549dc937321524bbc8ac90331ed2386471593f3269640f47cb8c3717aa2f4c8de8a2d0db235447b692949e373ad46df90e71f823c6c8678775274e466c7ca8e8b181e3c547188ffd1fde490c76b8ef326822f7ca0687810742057c529877b223e263c9ef93d11e0e1dbc83b8cc725be1e0c87781df1e1e423c9118eb31cee477c6ad84c509f23cbc82890a09d67238c9d38c0f1c623ff46d48ef317be503456a87810eea1dec94391b114a626fc4c78eb30606356c94d86c30d6e3bbc8de9115231240f47a88a2d0cc6496a6adcda90f020e8456a8775250e46c44df93a724be477c6ad8dc9171a13349fa8d431ba242fa663d3a7281a1e041d0877523363e547458dbf219e3c6c83b8f070ede3ad48738f151fde490c76b934117be26fc0af911f131e500c3c190ef198e488e1619222a0ef057c3bd87750d3a1a648f78e7f2536477c9ee93db20ed3c1e3ba8e73225536fe0558dbea5bf1e043bd92f11f261dd49d38f9507421b1c96f91df098a15247838cd90b4e3cbc27c910a9b7f1dd49d3919b1f2a3a2c8578e6d1ed63ad478a8fef24863b5c779934117be50343c083a102be1dec4df911f131e36fc83e93f72812502c8778cc723fe39cc3c08ccb21523cb494e8f0f211e34cc2d48d2d19fe1e3c2bc8d88998f4fdc47193a7181e38c47fe8da91de61e041d08ad50ef64a1c8d893df1f264f449ee93db1e1e423c8c8907519fe28b46638d331dc241447df85771dde46f46c9903d273a2e343b286631d0141f63ba93a723363e5474590af1b7e39b47b58c0f1d6a3c547188ffd1fde057c52989bf0ef64a1c6e18fa1223e263c8d890f11c5226d47d48a251d7e36a474393832022287c9218ed71de64d045ef940d0f020e8497893df1f264f4483e93e123be4a6c36186b71dde46f48c48981207a28b44cb90071f164cf49a593492436403457e8e73274e3e5456a87812256348c67390ef2392))) (q (q (ReplayFast.packedGroup 6 0x4e9ca0687811cee4fe46d489bf223e263c3bc8ef31b86385c05588e326ae38a4a00917d207e4af44db8fa9143e401c99e8e87202646449e680f9281e028c0578fb924864fec5828783171a1dd44d489a7250e483462c877b1c6603ec829903d1d0a323c5e95167960a4d2490d8afd1ff61e0c4bc897722ce460406d80df234e489457b903d1da22f4c8148b93205e2e4481d932f15e62b747cc8ac520562aec631901f227a4a1c892877a9c2f3ee491893a7281a1e0473b93f91b52389c9fd8b050f0636d43bc8ef3280245f45c6919122f22b544df8775145a303c88f898f02d205bc3bd8a530f1638c48d892871c2e33ec7fe90f117be38a474389b5270602ac7d4901111c6287c81f9007257a4cf47c593492696486c5658afd1ff649e487c927b25de39b47ae5279a74e50343c08e7727f62c146da877902d2294c9fc8da9137e447c4c7877b236243c47439383145a1dd49438e29136a3ea450f9007267a4d24779940122fa1e0c918816f0f1633ec05588e3207e4af47c5934b24362bf47fd8acb1c4e385c8088bdf181e38c47fe8b8d23222b546498e85245649e48a94fb9a74e50343c08e77246246ac39093f91b522e348c8940107422b544df87751b6a1de46e18c0f223e1dbc7dc940f08f24fdc5ef80f91ece3c8c9e68fd7261a02ac7db8ce30f1638c46d89149252548c69d3940d0f0239dc8c8940107421dd46da87791de6370c3978725015648c43b7940f01f24f347398fd7259a4ffc8ca523181561c943978e8b24865004a068781074236d43bc8ef31b8648c4829877b1c063edc96693c71d51380e6da8779274e490c745905314a628b46d489bf223e263c779917927f61e0c0ef80ab11c64d5c71487750ef64a1c4da8fa9143e401c99e940122fa46c481f92bd1f164d2c7138e87204e4e0c8088e6d21f24bbc7018bdf24f61c948c88dc3279a389407e8d7f057a35cc7a18f15208a3aac660825906f9380e9d3917927f61e0c0ef80ab1d1636d43bc927b21f21c94397924323221dd47798dc31f721dbc8298e6d1c064f341788e2505ee3d0c07e90af1afe3f040de90b09c071dec9219401281a1e041d092cd278e380a73bc7751b6a1de46e193a71cee47649e68e7325b24f3c854912b1b8a502c9b891ab0e863e94405878b1e2a392412c91c6a6e31dbc3c18dc3279a03e4a0683a11b6a1de474593711c4a49ec785905321de03f407f877b1afe3e4c6e48d9d20aa3c3c0f290f922f641c40de8efaa8174e9c3ba8dc323b239cc895876f279e502c96c878321524f3407c8e77281a0e846da8779223e1afc94d86b70d864acc26f8bdf2356468c4d48e8b266e4dc4391923124f63c2c82990ef21461dec6748f9323fa3c3c8478cff23b947f605588e30ef646c4a068ad5137e1dd46da87791de628b49d38c0f223e263c7b59055215e47f46c88fc11b1635fc9ce8c94a3b31dd46da87791b8605a4826877b23b239cc9d38f951d164f3c89584df18aa1dba8ecd3a71b6a1de4826877502de1e2c8ec8bdf1f2a4dc474581690ef639dca0683a11b86497c73980ab25b24f3c854912b0f0643bca058f9327be1dbc0ef907518aa3cc417d525fa74e36d43bc877524be2e34745927b181e05bc7188ffd26e24cdc0b4877b250e46c43c58a53209a3edca068ad5137e3bcc5168dc3223e263c07c8e251c5e3724a0780fd026204bc95b90e91fd63d844bb90551afe3f044718c951ab6500c9ce4e778eea39dc16187831ce64b62712ce8b26e2389292fd04d02de497c3c54e779ce6490c73b87751b6a1de46e193a725b244ac3c1876f057a501407e80c11bf23ce474591ab0e863e94405904d0f164f3478a8f3f05ca0df2a02cd7f24f6501474591ab0e863e94405904d1f39464639c8733235536d66da940d0f0136d60558db51ce646448f4877b27a63b1c387923b09b61dd28f4ce731b6a47a41d08dc3223e4ff474593711d623ce480a81031bb21dd29fed3a71ce646446da93fd22de1dd29fed3a727fa365c6e18f4524c6324c7428105020635ec7f78fa50e0a451496b4fef9f2a1dd26dace731b864e9c88f8db5279a3fbc055914523224ff47ca87749fdf02ac88f8dc31ce636d49e68fb707424e9c8a291911de64ff47f790831ede12ec3a291e70ee93fbe6db87749edf39cc8c88ef31b86447c6da93cd1f6e3dbc841d3711d160e847398dc31ed612a48579083202a3fbc97b4f6f9ce646447798a2b266e447c4c78f6f1eea238c86a8981132e444481f93731d964bb44db8e37143e401c6898d0b1b624e9c9fe8dc31b6a4f348a28e271d1636845ef8fb7281a0e8460784bb093212547d093a31f9e1e2c71893650eca3ff450d8b8d20723da48b493e31e224bec3b78775137e05340a481030196385474390d914aa269c8908a23202e4e0c9a58e2b207a40449a48ee2a2d3342c9b8929722d24eac854932d199e39a489a90ab1a061dd468393f7280643bc8304fa1a0be14bc78893aa9b4336d49e693a71b4202ac37186e7228a46449fe87449b874e9c607911f131e057c3ba89bf0ef6294c8d8928721e2370c7148fa1136a3ea45128ebf281a1e0456a83a126823b5c3bc8a2b1ede3eb44c09383132e40444d893551442401c99e9349201a36a47c5934b24362bf46a6918908f61b0c34e84b7263a4a5427c84992812477c26592e727da) (ReplayFast.packedGroup 5 0x36d43bc87751cee330c9f18ffd1c623e1476e80f9223e46449f893d5246e479482f80fb1d164ddc8d5511f9b6a1de46e193a7181e4f8c7fe8e311dba03e47c2940d0f0239dc1d08775223e3e547458f451b6d3e568d5880b1f294f8e73b93e30ede330c6e787751b6a1de46e193a727de3bcc9e693e51d1646ac7ca8fa5101647429f2cdc327de3bcc9e680f91cee50343c083a10eea447c7a28db69de739dc9f1876f281a1e046da87791de64f94796929d1986373c1d087751b864e9c7db8169209a05bc3bd8f950f163a2c88990571e8a315495b8ea9098e41549ed92df21de377c8478f2f0b4e456c66853ef9cee4f8c3b793ef27ca36c46618a131b9e50343c083a115aa26fc3ba8db50ef2370c9d3911f27f24f545c693fb1f6e05a4826816f230a3484754878b1e223284060911319f602ac8a453fba74e4fe45c68e7727e246449fd93ef27ca36c46618a1327d250343c083a115aa26fc3ba8db50ef2370c88f93cd015603e491b91e501f603f4742939b229345249bf4e77a81a1e043ba93a7181e39dc9fd92311ce64a5c7fe8e1717be4b7467d8f8ca52f50343c09297281a1e0473b93fb0f06077c6da87791c623c5477993c5192645e294bc3a1252d45e69fc9179281a1e048678f2d24a209aa70bcdb50ef23bcc6e193a7281a1e0473b8e170156238c9ab940122fa46447dc93cd01f246c481f92bd281e028c05792431b524fec3c19179137e1dd4516911f131e389c9a58f8b20a63a140ef80f324562954943938d2062436489e9373203e3c640dc9198a45736d43bc93a7281a1e0473b92431f7226fc3ba8a2d1b523bcc6e18e170156238c9ab940122fa46449e680f9236240fc95e8e2726963e2c8298e8522f24fec3c1922b223e40cc8aa92831e3248328d8c77511fe46c474e913f27ae1dec6ca8daf01f64b82713d40d0f0239dc8bc940127f24fec3c18fb91b86385c9158db5145a36a471389bf223e263c3bc8ef30156238c9ab8e87204e38a473993cd248645f45c683a115aa1dd481f8fa9257a295452989b7250e32d407d9053271a287c6498e85200e404c7b481df2022486c13590cf262a4e5a90dd21b0ef203ec8ab8cbd207a4dec9af926b239532f65ea8bd305a632f2915cb7b245609646498f709f534e9ca0687811cee4fec58293f91b5226fc88f898f1b6a1de47798dc31c2e02ac47193571d0e28b4714940122fa40fc95e89b71f52287c8039013267a4d2490d8afd1ff6389c8139011201a2b2c8c893cd01f2503c05180af171a2b543ba916726e648347158fb3186e40d455d902b1f324c2457c8e3f207a368c5e98c5b18c6407a906cdb5145a)) (q (ReplayFast.packedGroup 2 0x1dc28aed15d20e602ac3b8940d0f020e846618e8b215e3dac73993ab25163e1c25d8cdf23ad5036a0687711d163fa2945d28b1b85475e8eb8dc2a2bb45746e153a7a74e37b27c3d3a71f0d330e6618dc2a0e71dd46e193a708ee02ac8ae877120e63a2c9394dc38eee4e9e9d380ab0ee14e9e9d38c0f1b86) (ReplayFast.packedGroup 0 0x45743ba93a70156))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2100000000000000110002000000000100020002000000020100100200000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2100000000000000110002000000000100020002000000020100100200000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2100000000000000110002000000000100020002000000020100100200000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [33, 44, 56, 65, 97, 113, 128, 169, 184, 188, 248, 253] 0x2100000000000000110002000000000100020002000000020100100200000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 32 ≠ false
    have hv : Q7.OrbitH7.ext p d 32 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
