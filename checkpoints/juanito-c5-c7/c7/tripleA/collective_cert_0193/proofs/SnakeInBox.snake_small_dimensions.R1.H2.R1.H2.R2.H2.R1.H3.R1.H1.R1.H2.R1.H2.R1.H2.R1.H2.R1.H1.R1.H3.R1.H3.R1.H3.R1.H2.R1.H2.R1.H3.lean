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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x42004)) (.fork (leaf 0x12621441803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd212423845) (leaf 0xeb5cf252)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11d88a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xda19431825) (leaf 0x114e2226a)) (leaf 0x1f23c4748c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x13225c4a889) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1005f925e)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd65a5348)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x12ce524a2)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1a626c4a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xf5de4258)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcbd90240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12163b272)) (leaf 0x1e23bc76871)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11a884)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x10a60d418)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xdf5b724c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x140850)) (leaf 0x1fa3b46e87d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(prev h 35 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x670ae13c24045086)) (.fork (leaf 0x15226444809) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x10914b) (leaf 0xf0dda3b2)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xc458123c)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a46c8c9)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x106605262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xdadae24a)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13e84c)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xfa1d41e835)) (.fork (leaf 0x13225442815) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xfa5ed25c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd259d244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x128649276)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xb956b2d4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1348b8)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe55c3250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(prev h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 5 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 24 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 12 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x43)) (.fork (leaf 0x15226444887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xee5d5254)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x11e80c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x117e2826c)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da3345688d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x63e))) (.fork (.fork (leaf 0x109159) (leaf 0x103e00260)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd8daa248)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x12fe5827a)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x14226410819)) (.fork (leaf 0x13a2644a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf7de83ce)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xcf597242)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x124e42274)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb6d662ca)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x10815f) (leaf 0x10ce12266)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13ee764ea)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(finish h)⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 1 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x9211404805)) (.fork (leaf 0x19a27446885) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc8589310)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11e635270)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xb0559232)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x108609264)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x134e6227c)) (leaf 0x2023f47a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe21b42884d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xfcdf225c)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd45a1340)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a64d276)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbbd70238)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1358ba)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x149e8c288)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 0 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 10 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x5a034)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1478de))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xecdd2254)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xbfd7823a)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1368bc)) (leaf 0x1f23a464869)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x15a29446885)) (.fork (leaf 0x1b22644b889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x101dfc260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xd7da8248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12de544a6)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1322540c815)) (.fork (leaf 0x1a626c49883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf6de625a)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcd593242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x12363f272)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xb4d622c2)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1338b6)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe05b9370)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13b66f280)) (leaf 0x4007e8fa1e83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 25 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 4 4 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 20 2 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 1 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15626c4788b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf1ddc3b6)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc6585308)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1388c0)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x2023fc7c8f7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x107607262)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0xc216428849)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x123816)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x12964b276)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x11c888)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x110e1a268)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xe6dc6250)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x144858)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 6 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x73)) (.fork (leaf 0x1922a444885) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xefdd8256)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xc2d7e23c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1378be)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc5f8b7)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x105603262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd9dac248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x130e5a27a)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1c628c31823)) (.fork (leaf 0x16a2744c895) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf8dea3d2)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd0d9a244)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126645274)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb7d68236)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x10de14266)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x141e7c284)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 20 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x11e21c07807)) (.fork (leaf 0x15a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf4de2258)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x11fe38270)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xb255d2b8)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10960b414)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12689c)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x136e6627e)) (leaf 0x2023f46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ae2644b817) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xfe5f525e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd55a3344)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x12be50278)) (leaf 0x2023e474879)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbcd722e2)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x113e2026a)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14ce9228a)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 5 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x4e01c)) (.fork (leaf 0x18a23444885) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xbed7623a)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11562326a)) (leaf 0x1e23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x15229444885)) (.fork (leaf 0x1422644b889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1308b0)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x124898)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12d6534a4)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x19e23c2780f)) (.fork (leaf 0x1a626c4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x121892)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12263d272)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x10ae0e41a)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xdfdb836e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13a66d280)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 4 2 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 35 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1922a444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xba13425845) (leaf 0xf15db3b4)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xc4d82302)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11c63126e)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023e4788e9)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x106e06262)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xdb5af35c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13365f27c)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x13a25442815) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xfadee3da)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xd2d9e244)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x128e4a276)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xba56d2d8)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x10fe18268)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xe5dc4386)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x145e84286)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 9 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x64048)) (.fork (leaf 0x19226444885) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x12b826)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc1d7c23c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x118e2a26c)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1622b4548a5)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1318b2)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd95ab248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x13065927a)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x820f41081d)) (.fork (leaf 0x16a2744a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf85e93d0)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x122894)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x125643274)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11b886)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x10d613266)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x142854)) (leaf 0x1fe3dc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 33 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x9a11406805)) (.fork (leaf 0x15a2344280d) (leaf 0x14c868))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x120890)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x11ee36270)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xb155b2b4)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x108e0a412)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x13f84e)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15687c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f8ae)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd4da2342)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x13c848)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbc571238)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x10a163) (leaf 0x11361f26a)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1458da)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x5d03a)) (.fork (leaf 0x14e23c43883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xed5d3254)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xc0d7a2f2)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x116e2626c)) (leaf 0x1de3b4758e3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1d232454889)) (.fork (leaf 0x1b22844c889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x102dfe260)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd85a9248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x13d8ca)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13225c0c817)) (.fork (leaf 0x1a62cc49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xf75e73cc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xce595242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x13a8c4)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb5d642c6)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x10c611266)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe0dba372)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13be704de)) (leaf 0x4007e8fa1e83b06e0bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2744888d) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12c828)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0xc758730c)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11de34270)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x119802)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x132834)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x13466127c)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2644b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xfc5f125c)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd3da0246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x129e4c276)) (leaf 0x2023e47b8d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xbb56f238)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x111e1c268)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xe75c738c)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x148e8a288)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 27 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x7f07e)) (.fork (leaf 0x15226448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xf05d93b0)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc3d8023c)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x11a62d26e)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023fc608bf)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x105e04262)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12581a)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13165b27a)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xe21a418829)) (.fork (leaf 0x13a2644a815) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea15429815) (leaf 0x12e82c)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd1d9c244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13b846)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xb85692d0)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x10e615266)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe45c124e)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 5 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 2 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x11e22c0780b)) (.fork (leaf 0x16224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xf55e3258)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x139842)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xb355f2bc)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x109e0c416)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xdedb624c)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x137e6827e)) (leaf 0x1fa3d47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d638c35863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xff5f725e)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd5da4346)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e21c436869) (leaf 0x12c6514a0)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xbdd742e6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11462126a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0xea5cd252)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14685c)) (leaf 0x2023e4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 56 [54, 52, 120] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x4c018)) (.fork (leaf 0x14a23444885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12a824)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xbe57523a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x114e22442)) (leaf 0x1f23c4748a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x13225444885)) (.fork (leaf 0x1b22644b895) (leaf 0x2b3))) (.fork (.fork (leaf 0xc216424819) (leaf 0x130830)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x124818)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12d653278)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x15e23c1780f)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf5de43c6)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x121812)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x121e3c272)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb3d60234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x10ae0e264)) (leaf 0x1fe37c6b8cf))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xdfdb824c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1408d0)) (leaf 0x4007e8f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(filled h 11 (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 1 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x19226444809) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xf15db256)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xc4581300)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11be3026e)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3b46e8cd)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x106605408)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdb5af24a)) (leaf 0x1141b3)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13e8cc)) (leaf 0x2023f47d8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x16a2744a885) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xfadee25c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd259d338)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x128649490)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xb9d6c2d6)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc216428821) (leaf 0x10f617268)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xe5dc4250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 126 [125, 128, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xc3)) (.fork (leaf 0x15226444885) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xeedd63aa)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x11e88c)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11862926c)) (leaf 0x1f63ac718cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1422744c895)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x131832)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd8daa352)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12fe584ae)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13a25449885) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xf85e925a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1660dc19823) (leaf 0x122814)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x124e42482)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11b806)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x10ce12422)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe1dbc24e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x13f6774ec)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 33 3 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 14 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11221404805)) (.fork (leaf 0x19a2b446885) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf3de03be)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x120810)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x11e635468)) (leaf 0x1fa3b45686d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xb0d5a2b2)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x108e0a264)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x134e624c2)) (leaf 0x2023f47a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e2644b887) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f82e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12a64d498)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbbd702de)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x2c41c8350660c818c21022) (leaf 0x112e1e26a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x14585a)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 19 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 31 4 (by decide))⟩,(up h 118 [126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 57, 33, 17] (by decide)),(inc h 28 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x5b036)) (.fork (leaf 0x12e23c44887) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xecdd23a2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc057923a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11662526c)) (leaf 0x1f23a454869)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1b23244c889)) (.fork (leaf 0x1b22644a889) (leaf 0x2bb))) (.fork (.fork (leaf 0xf216424819) (leaf 0x1025fd260)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xd7da834e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13d84a)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13a2540e815)) (.fork (leaf 0x1a62cc4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf75e725a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcdd94242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13a844)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb55632c4)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x10be10266)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba24c)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13be70280)) (leaf 0x4007e8fa1e83b05e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 4 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 1 4 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1201c02803)) (.fork (leaf 0x15a2744688b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf25dd3b8)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xc6d8630a)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11d633270)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x2023fc7e8fb)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10760740c)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x133e604be)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe21a428849)) (.fork (leaf 0x10e195) (leaf 0x154878))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xfbdf03de)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x123896)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12964b494)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xbad6e238)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11161b268)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xe75c7250)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x1448d8)) (leaf 0x2023fc7e8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 6 4 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(prev h 34 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xf3)) (.fork (leaf 0x15222442809) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf05d9256)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc357f2fc)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x119e2c26e)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3ec5f8bb)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105603404)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xd9dac356)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x130e5a4b2)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x15229c14827)) (.fork (leaf 0x1aa2744c895) (leaf 0x151872))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf95eb3d4)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd159b244)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xb8569236)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x10de14426)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xe3dc024e)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x14267d284)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 11 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1322240c809)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf4de23c2)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xca58d240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11fe3846e)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xb2d5e2ba)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x109e0c264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xde5b524c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13766727e)) (leaf 0x1fa3d4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e25c49817) (leaf 0x1578fe))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfedf625e)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd5da4246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x12c651278)) (leaf 0x2023e46c879)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbd5732e4)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x113e2043e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14d69328a)) (leaf 0x2023f4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 19 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 112, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x5602c)) (.fork (leaf 0x3105209411822042804) (leaf 0x14785e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xec5d1254)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xbf57723a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x115623444)) (leaf 0x1f23a4648a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x13a25446885)) (.fork (leaf 0x1b22844c897) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1015fb260)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xd75a7248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12de54278)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1a624c29813)) (.fork (leaf 0x1a62cc4b893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x12d8aa)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xccd92242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x122e3e272)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb45612c0)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x133836)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13ae6e280)) (leaf 0x4007e8fa1d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 21 (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 6 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 1 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15623c45883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1342580d) (leaf 0xf1ddc256)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc5d84306)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x138840)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023f47c8f5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x106e0640a)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdbdb024a)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13365f4bc)) (leaf 0x2023f47d87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19231c24847)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xfb5ef25c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x128e4a492)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x11c808)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x110619268)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xe65c5250)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x146685286)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 6 2 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 34 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x6604c)) (.fork (leaf 0x13222442809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12b8a6)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xc257d23c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13783e)) (leaf 0x1d638c658ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x17e2ec5b8b3)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x104e02262)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd95ab354)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x1306594b0)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1422741081d)) (.fork (leaf 0x13a2644a885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xd0599244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x125e44274)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb7567236)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x10d613424)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0xe2dbe24e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1428d4)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 5 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 24 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 36 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 33 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 26 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x6a0940a805)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf45e13c0)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc958b240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11f637270)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xb1d5c2b6)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10960b264)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12681c)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13f8ce)) (leaf 0x2023f47687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2644b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xfddf425e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd55a3246)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x13c8c8)) (leaf 0x2023e4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbc5712e0)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11361f43c)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xe8dca252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14c69128a)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 19 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x60040)) (.fork (leaf 0x13222443885) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc157b2f4)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11762726c)) (leaf 0x1da3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b226444819) (leaf 0x2bf))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x1035ff260)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd85a9350)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12f65727a)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xc216410819)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf7de825a)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xced96242)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x124641274)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xb65652c8)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x10c611420)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e6754e8)) (leaf 0x1fe3ec7b8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 8 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 33 2 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 1 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(prev h 26 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x10a20c02803)) (.fork (leaf 0x15a27446885) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf35df258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11de34466)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x119882)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1328b4)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x10a177) (leaf 0x1346614c0)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc21742884d)) (.fork (leaf 0x13225c49817) (leaf 0x15587a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xfc5f13e0)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd45a1246)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x129e4c496)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbb56f2dc)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13583a)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xe7dc8250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0x14968b288)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 37 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 3 2 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1922a44c889) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x10714b) (leaf 0xf0dda256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xc3d802fe)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1a2334648c5)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x105e04406)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12589a)) (leaf 0x3643c85b0b416628849032)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13165b4b4)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2644a885) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e8ac)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xd1d9c336)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x13b8c6)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xb8d6a2d2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x10e615428)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1288a0)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x143856)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(prev h 2 4 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x12223c0880f)) (.fork (leaf 0x1a625c4a893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf55e33c4)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xcb58f240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x120e3a272)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11a804)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x10a60d264)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xdedb636a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13866927e)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23a43c869)) (.fork (leaf 0x1422644b895) (leaf 0x158880))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xffdf825e)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xd65a5246)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x12ce52278)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x11d80a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xda19431845) (leaf 0x114621440)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xeadce252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1468dc)) (leaf 0x2023e4708c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 19 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 32 2 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 13 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(inc h 35 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x255271ece391c7a258a71cce391942253271cce391c0e24f271cce351c7224b271fce311c7d38d67188e35123538c67188e05120d38c67188e331c5a23c447988e711d2236446288bf1066230271fce3f1c6a38e471e8ca11c0e26d464d89951366267c4ce891b125a24f44a6896312fa25744af895312aa252c49d892b1232244448980c50966201264dce3d1c62381471a8e391c0e32846af8c9b1c5e2584478897b120e265c48d8977125a257449e894c9c7b38f4650894e9c7b38f4703893e9c7b38e471e892e9c7338d471c891e9c6b38d470289089c6b38c471a88f69c6338cc71888da9c67234c70188d49c5f261471789829c7f38fc6508e071c7a38e47028e351332266c4c189851abe25ec64d8961129e24fc497891f121223d4717c8e7107623a264dc9851306254c42489549abf26144c18969109a25aa71fce3f1c7238f46508e071c0a38c44bf898112d225ac6af8909123e24bc49f894f12c2258c4a98955129a24f4496891b120e326c46d88f111ce23a405284811005326e4698c9b11a9357e71a8e3111ea23dc47488db1abe235271fce3f1942381c71e8e391c0a38d47188e2d12ca259c4a9894f127e24bc48e891f1222242447a88f711ce237400d88bf118938e67028e391215381647f8e05120138fe6508e3f12a132864a18e0f128938fe7038e3f1281381e4998e07126938fe71e8e3f126138f671e8e391242248c488890b11fe32844804e3f9c7e38f44924e3f9c7e38bc4874e3f9c7e38cc47e4e3f9c7e38dc4724e3f9c7e38ec4684e3f991e323445e4e3d9c5e38e44864e2f9c6638bc47d4e339c6e38cc4714e379c7638dc4674e3b991a322c45d4e399c5e38d447c4e2f9c6638bc4704e339c6e38cc4664e379916322445c4e359c5e38c446f4e2f9c6638bc4654e339912321c45b4e319c5e38b44644e2f990e321445a4e2d990a320c4594e2b98ba206462d4e1f9c3e2d22714ce1f168d389e70f8b449c4b387c5a14e239c3e2d02710cb3f1c3f204459e4e1d801221f40054e1b801221ec0054e19801221e40054e17800a21dc0034e15800a21d40034e13800a21cc0034e11801221640054e0f800a211c0034e0d800221140014e0b8002210c0014e09800221040014e07800220fc0014e05800220f40014e03800220e40014e019036204c4144dff903220444134dfd9026206c4124dfb902220644114df98e2e002a6fbc715001537d6389800a9be71c440054df18e1e002a6f7c70d001537b6375800a9bd71ba40054de98dce002a6f3c6e500153796371800a9bc71b840054de18dbe002a6efc6dd0015377636d800a9bb71b640054dd98dae002a6ebc00b0daa00226eac00b0da600226e9c00b0da200226e8c00b0d9e00226e7c00b0d9a00226e6c69f000d372e34e80069b931a6c0034dc78d32001a6e2c697000d370e34a80069b831a4c0034dbf8cee001a6dec675000d36ee33980069b7319c40034db78cde001a6dac66d000d36ce33580069b63199c0034daf8cca001a6d6c663000d36ae33080069b53197c0034da78cba001a6d2c0070cb600126d1c0070cb200126d0c0070cae00126cfc0070caa00126cec0070ca600126cdc0070ca200126ccc64b0005365e32480029b2b191c0014d938aea000a6c8c5730005363e2b880029b1b15bc0014d8b89ca002a6c4c4e30015361e270800a9b0b137c0054d8389ba002a6c0c4db001535fe26680029afb132c0014d7b8992000a6bcc44d000d35de22580069aeb11240034d73888e001a6b8c445000d35be22180069adb11040034d6b887e001a6b4c43d0005359e21d80029acb10a40014d63884e000a6b0c40d0005357e20580029abb0d1c0044d5b868a00226acc3430011355e1a080089aab0cfc0044d53867a00226a8c33b0011353e19c80089a9b0c6c0044d4b863200226a4c3170011351e18a80089a8b0c4c0044d43862200226a0c30f001134fe18680089a7b0c2c0044d3b8612002269cc305001134de18180089a6b0c040044d3385fe0022698c2fd001134be17d80089a5b0be40044d2b85ee0022694c2f30011349e00482f10015349600482ef0015348e00482ed0015348600482eb0015347e00482e90015347615180049a370a840024d19853e001268bc29d0009345614d80049a270a640024d11852e0012687c2950009343614980049a1709c40024d0984de0012683c26d0009341613580049a0709a40024d0184ce001267fc265000933f6131800499f709840024cf984ba001267bc25b000933d60028259000d33ce0028257000d33c60028255000d33be0028253000d33b60028251000d33ae002824f000d33a611e800099cf08ec0004ce584720002671c2370001338611a800099bf04d40004cdd8266000266dc0f90011336607b800899af03d40044cd581e60022669c0f1001133460778008999f03b40044ccd81d60022665c0e9001133260668000998f032c0004cc581920002661c07b0009330603c8004997f01dc0024cbd80ea001265dc073000932e60388004996f01bc0024cb580da0012659c06b000932c60348000995f019c0004cad800201940014cab80ba0002654c05b0001329e02c8000994b015c0004ca380aa0002650c0530001327e0288000993b013c0004c9b8066000264cc0310001325e0178000992b00b40004c938056) (ReplayFast.packedGroup 6 0x1bf437a852f1c02158c6f8856a9eeb200441a8f73804620027b8c74b1e271ad47894f679ece2f8a7b2cf6518613dbe7b38be49edb3d9c5f34f6b9eca30ca7b4c4a309853d9e5ef8e1517c13d966168e1b185d3d8e40581c1031d3d86403834d06a637fc2b28e1b1df7152477d4e7d903a0fe41fb8ee91a8639f27aac80b03823d527afc1c1101607040de81c9101a161c2e94f1b9e362fda7aecf1b17f13d6e78d8bfa9eb3301c1648c089eaf31341b58c4e9eab0e8c0c74f5387060e1c6968f449ea30ac412f4f4f8e961d347a6c173101136c640284bf098636c46b68dfc9e5f3ba43ab8f2f10393d2e70a8dfa9e930e2c7a28f479c320c1a7a2c35f06ae37fa7a1c5fd0c393d062f9880c9e7f11542338dfc9e7b065c4054f3b900e158c2b58df11df53ce6404838f02e53cde10788149e5f38547974f35903a0fd478a835f1bfd3cce25280bf10193ca6383870b1e522052798c80f099e1852797c2c104e53cb61c5885d070d3cae40784d50ffe1852794c2451e4f083440a4f25900e158c2b58df10e5a3802791c815041621ac1074f218ace201a78fc5110232202a78ec809028239e278dcbf31c2e2fd278cc41309d614fa78bc0e1101d3c561fa8d5307f13c4e39787c29e231a9c3588dfc9b3320243a585ae9b2720743ef87dd1b2636644104f0f9b7e11d46dc8ef990160704786c7dd10393bee2a28e009deb1e0c454877e9de720743ec8dc50fbd3bde0de81b9037e3bdc37e8ef29a8f351c6ff4ef3903a1f943a5880b0eae1e2406c80e701c2201440184591de61e3435487dd1b8e1312765c03f0836200277bc1bf037206f440e87e510161d5c77b81d31d9621fc3838ef5102a1e2c77d87de9d97207440587571d961f943a587891e1a380440e87e510161d5c3c587df0e6a1ce477c88150d1603844014f0d903a1f943a5880b0eae1e2478687370e7a3be440a868b01c2200a77cc32d1df13c36405881d0eae1f943a587890fb21f7c6e28ef301c2200a785c73106aa205a784c0db09a62012783c871069e39241c24f058e6e1cf41978f03871221c41c24f019b7235ac6fe4def9b7237f277fc13f100e13c429e4ef7903a1f943a5880b0eae1e143c38ef70fbe3bfc77a8def1be604fc40384f10ad13bfe40e87e510161d5c3ef88a1102a1c2c77d8ef49dfb1aec6fe4efb8e6a1ce477cc24b07093bde40587570e961f943c3878b1deb3b2c37a8e009de7202c341867d1bfa162c23685d29de3143c7004eef8dea1bf47004eed837207347384eeb81c2203a774c7610eb2202c1d5881c9dcf0cbc198841f0a6d3b9615b82b3100a3b8e21b88169dc313f42768e009dbf1d2c3e54edd871e0e543e54edb89ea139c7004ed987961e7c40e4ed787f6207276ace1b1bfd3b4e13e82771bf53b460bc88089d9f200c020804d1002117c2484ecd87f22072765c80b0a0e16242ea4ec9901213e422f85ac9d8f203c73986149d8b036406e8ec38c2a203a760c785114a1e0a75fc21110293af63a8839b10113aee407813b03b93ae66408c909c1b38345df4eb79c1a2ef275ace0d17753ace7068bb89937326c5404eb1993629fa757cc9b14f93ab664d8a7a9d57326c53c4ea9993629da71fce3f142538de71b89fe9d4f38dc4fe4ea59c6e27ea751ce3713f13a8671b89f69c1338244ed4e9f9c12276274ece0913ad3a6e70489d49d3338244e94e3d9c7a272274bce3d138d38e671c89ac9d2b38e44d54e359c6a25d2749ce3512e5393672689589d2339344ab4ca199422522747cca1128d381e70389389d1b381c49b4e319c6224a2723ce47122d3a2e72389149c0b38144824e899c0a240a719ce3311b13a1e71988d69c5b38b44634e859c5a2312741cc8311613a0640d859e9cff206c2ce4e7d90320eb2694c819102234a273dc811043939e60be88089cef200400f882b004139d61b983f105cd39ce26c80d7100539c630e880e9cdf00a44004e6d8b0e164c735c195101539a64048e6789e216b2732c0e101b2200c402841f08b21242731c1b903293986282850d1c01397e3ab87809cbb203425187970bdd396e40b82a7042a08ca72cc50b0a2a380272bc81503c6090c1034e5583c6081a729c6af0f8539463a5874d02f1393e3c787c69c930d741b28dfe9c1b2ed47068bb6993729cc7058a749c7b38e44d88e3d193538e671a8e391c9138f671c8e3d12f938d67268e3512b538e671a8e3912bd39364a989551c97392c402845d08ca200c04388009c970234041880108c2200a724c9791322264c6af89729c6b38d4650894a9c6b38d4703893a9c6b38c471a892a9c63391c71889189c8f24444898e419c82201421c88069c83018c4008435100d38fe71b8e3f140138de4f98e1113e938fe71f8e3d1c7227bc4ef8e451c6e26544bd897d12d225ac4ae895312aa028c23f88029c6f382471f8e311c6a381c71c8ca113de39144f889db1c86271c4d78e37123224ac720893b1296257a722c9df130621444c24e4393be26dc42b89b89c8338c471a8e071942277c4d789b1133a267c4c889791c6e2464495893b1296256c4a98955018212b44024e37933e26744ef89111226030c25788049c7f382471f89dc9c13273c70489d09c7f38fc71c8e3d139627344db89b91c6e25744be8c9b135e38ee4ce8853133d326e64d89949c6f26e44db89531096)) (q (ReplayFast.packedGroup 6 0x6247ff81a6a1873af41c7877ea18320240b98f391d7a1dfa85fc5391b0214da85ec68f0512200a85dc7032173161429b4d6f901216c46b785aca147428c06c8804a13f201c74285671b06427a85bc1011001338e7258ce2a16b1aa481150b3883a104441050b1900614e42e084989a5303844014e7b8eae20727c3cf871011338e2d5810b02e5327e6f48e009cc7398c40550a38496428a6e5cd771bf942be0dc81dca15b1c0c3858382a1470f741ed888107be0f8485190ad0d121a0c348867d0d16036417380e101ce34540678807212242bc725845908ae122c22888011bfa1aa426190951b96371c40683c9079a20743f28c9f0e5e1f343a387690ee24084834817309ee04242b28dff1be6040429d8d851c363802834c0ff20d1327e40b90171f5a078c64f8ce31cf6088410f82d306e20bd416882cf1a023afc107831f064e00748348d28a15f12fc7ea86b50d52205c6fe8e091c1e104c210880103c640f41078d011bf542b60708802a15706e40df881d10161d5c3ee50a98a6e14fc37a90a79b0a3802852c7710a6d428e85180e11005428e404874b08b239a440350a189463d0284fcdf31c01427640e83c91019399e7338808a13735c46b98f40a133201c279842f1d09425e68c8dfaa12b12742518dfca12712fc848ce41085e10dc847cfad100142360e1860f1015422e27b84f11e9942261098217103d421e1e383f8a10b338440f4e978b66202271ec801003e20b40124e858ac6201a716c8070a8a15a2722c45b204538264018491093219f43418d711bf9381677885d49c8f05cc0bd807d2026390e805881c9c5f38bc4c64e3f9c7e38de71b8e431c6a39346508e071c62391c7028e3311da23a44738e090842200a704ce431c6a39346508e071c62391c7028e3311da239c74980a712d1390e7218e391c1227ac722898c9c8738244f68e9f13d6390c4e14e2f9c5e357c749898e9c5f38bc71988ed1c0a391c7188e07194239346af896e9c6738cc7168e83115e22b474288bf105e2302704ce091c7a3a544cf899d1d2e26dc42989b8a107201c542857d15054206840880d2106203c58c81bf162d4206840881d1632183458b508396323fcc58b508196323fc458b507f97aa384c5eb507da0fa20145ff82b917f941f65ff86b917f941ee6128e19184d41e661b9039186941de61e8e1d187d41ce6378c7120e641d63cc880ca0e731c47e88c6ea0e3317c3a68c60a0df31947748c66a0db05040bc50198e0e4062835cdff1e8a0c841c25069829205d26b0cf451dad358e6b18d611041419e68b8dfaa0cb3ba43ab8ecca0c7042c0808577200141865a586271699417e2788536a0bb039c407505b8ba6202a7dccfb9100d416640b8625086619127dcc5771f71415e70b8dfca0ab16340a8880aa0a731ec63e5051899e200a827c6b50f8d41360d4880ca08f16442c590471015412e24a8802a09307ec40f5047901a072c0a881a8a08b20240b98e79073205146fd504390161da424385d2a06340c440e504192d211dc4b5503f9c1e37f269dc3871a760e0a81ec09104bd40ee50a8511142d40e619a8709102940de40b8643113e190281ac407100140ce0de81b9037e207440590318eae40aa817c20910623afa816ce051c8d40ae3ef881ca053104c2035027969618ac5a6502596ba2d7c0fa81ff103d408e23684751bf940863f0881ca03f20743ed88990fc1407632188169fdf124c4014ff39fe63fba80dc4cf1009406627984190a6d354e1c383831aa634ec6ff5017902e08b441a8232a02b1c2c3818388a02717f4300880d202305044054fd990121d2c7ec4ee386a20d4c7718562a01f024403f900aa01b160c2bf81dca0170af41608dfaa0131754405500782f620227c3c4f91f0d401675e83bd1de9400e0708802a003107c38385369dcf0cb477388149fff02d405b8dfa9ffb1a2477487849ff720340d28cc103513fe6089810d1bfd3fde40b83751e8a34dc1144e73901e39cc30d4ff5901205040bd4ff3839a17fc4064ecf89223b3c21188149fe307240e7880f1fdf180c4054edf8f1e1f9476f4fed8cf61a046fe4feb81b2203a7f4c2a7057a0b9a7f3c0bb1e6637ea7f2c10f0222207a7f1c5fd0c353f86405815103293f7e38d8e009fbb08a440b4fdb900200947938cd51a9a37fa7ecce6710113f5e08e8dfe9fab131c4024fd39006107c34584909fa31e441ea881c9f9f1c0c77487869f9b3ba41d187869f9712644014fc989aa20127e3c80b1f86164c0a8880c9f8b0b047664fc38326202a7e0cd2d1bfd3efe27888069f7b202c65b8cb303253eee4038fb989e2158a7dbc1a710193ed639788069f67205c0f682289f63104c29b4faf903a1fbc3ab86010fbd3eb640b82431f57078c1144fa9902e08ac437822e9f4f20740e083a31d993e9640284c5110e130a7d1c7010efd3e860e081b903862074406878f0fbd3e7e10388149f3b2014262888f098d3e6e39b87351c013e660c8880a9f2f1ce439e8e009f2b126c25088209f2706f40ee4ef18a0e3bc27c8c42b085a20827c7c807086e3e3639785629f1709141c14eff82763bfa7c4c80d0966154c2f74f8788c616b27c2c8070e5215fc2b14f838e961fcc3bf4f818d1a0a3440a4f7f8b26161c79e4f7d870e3cb409f85369ef7063c4054f79900200347ba4f77900e) (ReplayFast.packedGroup 6 0x2dcc5c44e1f9c3e2d6a87cd0f916b543b687690e6a1c743b48714f6d9eda438a741caab15853a265548ac29d372aa45624c9b94b6326a71fce3f14853a7e71f8a409d2b3a5474f4e399c723a6a745ce951d3540b681689889c6338c44c450719c6241c2703cc7918f93a1e45f8e869d1f23047434e2b917e38aa726c8c11c5541ee83d8c48a1c343847264ca1a1c2304a748d0e1181941fe83f8c0a9c9b41fc6074e319c6225ba71ace311c6940b6718902ca0e731b4839506f98b241ba754cc5720dd436660f90d8a213307486c50df979a437a883cbcb21bd38365d98e0ca1eb2ec47064eb7975e3ada879cbad1d6d3ad65d58eb4a1a72ea475a4eb3974e3aca87dcba51d6542068408b629d1b3a345a950819d1a2d3a70fcb3b1c3d43e659c8e1e9c532cdc7144e27966a389a712cb331c49388e5988e24a1cb43947114e21965a388a746ce8d1c4143967468b2ea1cf2c1c87350e3960a439a874cb0321d1434658090e8a1d72bfc8754f6795fa43aa87ecafb21f943fe57c90fc9edf3dbc87f50f795ea43fa746ce8d21ed3dbe7468af6a1db2b7c8764f6d95ba43b2877cadb21dd3c6e56c90eea1e32b5c8784f5d95aa43c2881cad32205441656891029eb73d6c8825101959a4412746ce8d22013d6e5678e8d9d1a2ac283ecab51d1b3a3454b50dd9d1a2a6a64dca7119353ac65378eb0a1b729b47584eaf94d63aba755ca691d5d3ab65338eac9ecb3d94755508394c63aaa746ce8d21053d965328e8d9d1a29227b5ca4d1d1b3a34517507994663a367468a18a1af2874746ce8d140d3a8e7468a0a9d4f27a47534ea593ce3a9283bd0771d453a864f18ea29d1b3a3475050779d1a279274fc9c51d3d3a6e4e18e9e9d3b270474e50d5a1aa3a6a74cc9bd1d353a367468e98a1ab26fc746ce8d134138be74689a49c6b38d47174e939d2638ba746ce8d130d41c64c58e8d9d1a25b2816ce8d12e138ce719902ca217442c8164eb998fe3ae2743c8ad1d0d38ae4578e86a0df41bc7159070a1b3436486a507ba0f641da86cd0d921ad41ee83d9078a1b343647b5507ba0f63d9286ccc2321b141ee610907aa1bf437c86d50e1a1c2437283fd07f20f9437e86f8f5aa1c343847ae507fa0fe3c6a86fd0df17e143868708beea0ff41fc5f650dfa1be3db2870d0e11edd41fe83f8f66a1bf2f4c86f50e197a2438283fcbcf20fd38865958e20a1cf439c86850e9a1d2438a875d0eb21c943f687e90f8a1ff43fc84050f7a1ee2bcc87d51019596440264dcc9b21a53ac675890f29d5f3abc87a4ead9d5a441a755ceab2211420e8418a611d513a864f08ea09d3326ec74c4e319c623932746ce8d1d2138c67188ca09d1b3a347474e319c62381a746ce8d124e3a2c4758e889d0f3a1c74188c2a0eb3f4483a51a3850a42f440a4e479c8e20227b0c3491ec143160c190c49fef0de47fb4ecf9d9e200a7bbc5291eed39960738e64a24f0d44893503d9c2640f2857c1ad215d42ae0de90aaa0d341a44044fe39fc6203a802d039200939ce06c8e729f7704fc7dd4f519c263d428d0ce4b08d1358e6c88d629eeb3dd47374f159e2a20728cfce170549380e7018034a33b06ac406519b834a20328ccc1a11019465e0c6880aa32b0fd440e51938bee20328c8c61b101d463e2b48806a31b1594403518b8ace201a8c4c61f101d461e30c880ea30b185c40751838bde20328c0c5f1101945fe1178816a2fb082440a517b8fb220728bcc7d7103945de2628804a2eb00944005173804220028b8c5cf101545be2fa880ca2db175c405516b8baa202a8b4c5d11015459e2d88808a2cb16bc4045163898220128b0ce170d41457e3208816a2bb383c227515b9c361bb28acc6371029455e1fb881ca2ab068c406515387fa20728a8c1771011453e0ba8808a29b0774407514b8ad6201a8a4c4c31009451e25f8804a28b102440051438166200a8a0c491100544fe2d68808a27b384c12f513b8462205a89cc0c7100944de24b8802a26b009c4005133803e2002898c635102944be3198814a22b37cc88a512d900a1abc26a84c4a257051c2cc880aa25320346c28d870be9449e15983e8a24b091c1c151238092105c40151218c7e205a76ccfd11db2203288fc6ff0dee380288ec093013237ea88dce130cd1446640a828b048a00f472a511783720704406878f103934366868d13202d44566f490a69b9712fc7ea8da71b86372a889c80908b239a2729c74d0fe6394a705ce0b026d44462c38fc6a21f0e2c79690391f6144367208433045138ce71988eea21738cc4765083a1062a1a884d0831511441e8418a8aa20b2b84572510395c22b9a880cae115c543fe5848b0ca1fb2c2458750fb96122c2a840d081163943e68408b1ea1ef420458d507fa0fe2f6283ed07d180141ee83d8c28a0f341e461c5077a0ee310287ad083151943ce8418a8ea1e32b8457450ef95c22baa876cae115d943ae5848b10a1d32c2458950e796122c52872d0811641438e8408b22a1c341fc5ed50dfa0fe2f7286ed07d1805436e83e8c04a1b341ec61550d7a0f230ea86ad0771885434e8418a90a1a342045925073a0e631ca71bce37142141c68388c62a0df41bc6344e3f9c7e28aa867c57f0b020e0a866c54d0a8e3802865d02b05921f8a864c0fb020637fa863c36d06de37fa862c80d0132))) (q (q (ReplayFast.packedGroup 6 0x494a6b6d1471ada4522960c6fd25813e2e1968f8aa58b313c7cb8c4c993f445c0dc8c9ea5872f0c1268bc0a233205419691189f2f3e5c7245289855e4a22960c7570e8e1e2295fcb5f10ce2d7295ecb4b03e22d327c3c8090e963e1a95dc99f094a2672917d0ff149e48bc88252b9942e4a0c50a522fa45e2ada894cc0718120b341658dfa993f327c8948fa1256f37ac70052b592d2026c4b54e87971a21b45c54e2b9c56100474352b3901204047a652b1969618a45a652af864637fa956c6f10df23802955ca171cb22852954cb5f03f22d72953cef110154a96446853ea5470e4c89e52a18446089475f529f89ee201a94eced521994a6e1b39152a53314fc29b86f91de14a5e0a58ed0a52b0ab415d8dfaa527445c0e1923c993f44a464f5291971a086c5c5528f92d211ec4b5528d9b9a48d293ec4a724f94a2e7cf8d3f1bfd4a261538dfaa50f1ae435b8805056a205a942c7570f0d4a0e72c8e1d1a994a06407813b229949fe866919aa4fb3f9c24f8e151bf949ee082810124ca3a1293cc75d0f0d49de1998f8aa4eb1e3c3e5522389e6488c8455273a19a20340a0904c9a9f353c89d52719c823a12937c53d222a463a936cedb0a7949ae88b87caa4d30d2c6ff5263a4c64522933c8051c9602148a39265885e2002931c55b2305498637a8780a4bf3bec2ca916ea4bb42548c0525b901e038440152598f0e14f43ae8edaa4af050492acfe71f6d494e38e872b1c014946778875d22d5493e3838814a11b423440e52438a32490a926cb8d04322e2a925d115247d49266818fc2a48f35cc6db8dfc9bdf371c6f75245980e302415f82c31bf5490e28b8e00a48305147e1523f828e05048c1523d828e05047a050c7989e431c626523b8d521acc4028dfd212a114c7ea5239903a06f4406523786c20d646ff5235a12a20346fe8141093e3eda919c4a7093e37f2918c53d110a14e2917cead153948b68b88d7322d548ae5a581e5169948a67259146a44f202c6e6878b1bfa3bc46b89168a44b1c1c8725223810a20026dcc80b0ebe36e48b852218b02201a7f0ce6d1fc2203290fc4591009487640590231bfa165c8b6521b9c9602b48a052199cc63f0c64b8cc9103d44f60ef913ca05f40bc40a5217900a10bc90ac457228d484e0578421228133ee7938cfb1f3d484640a842f086e200440b920f8082395a906cff11039482e52390cd1489331e663809f103d482640a82451f3d481e1998814a40b1604901c1db1d85480640290951fa947fe40290951f3947f65499055152947ee6278e49189947e650b8115142947de162823f05cd41260f99048a3eb117c20a91409dfb1af477e51f3a26e47c6050809d1bf5353678f8fd69a8304746a08d4d0a7210848be4f979c223e5a8f7c0ab1cf1474e12591d2a3db1c1c87290aca3d7451c8f4cce31d0947268c78e2d2391479e37a87811bd614f28f2c99f017226728f1cb5f03fa2d726a5cfc31a963cf27d5cfab102d3ebe40e87fd0eae3ebc3a187869bdf35c46f751e19a7e3cda8efcff91ef547763ab905aa3b73bc429c51d3849a091c8e98816a3b3408c3af905aa3af201c38f8549231547566698d46a3a7205420a8625225d46b63bf87810e921d7c6fe4f658de63d928d2cdeb0f053d9637d8e00a1bb362c7004e83980e471c6044f8d88663e326f2c77f1bca1e12745c68b1f4543961258814a0ef400440a51c78d8a471a685cd0b1e7938ce86b8e331d3a3a9450690771d4228d48728ead1d163a9c5078a23147638dc74f8a29147a326c52b90db1d0643745298eab154e2a8c7b28abf15762adc87190ef21e2440c87c90d11ece43fc8d28e291c4e388c5ac8b5716aa2db45b48b6517062dfc5bd90f517362e5c8d651d183de3d1a8e7c6831bf947360f48f46a32f3d2c6fe4cc1998232e48cb51cb8eba1e0a8e4c5491c01471e3608dfca38b2e3431c8b8aa3832dbc5b591a92381470e1258333070547065c18b7f17322e548d6d0f321a62f245e391ad1d22306488451bf9b5637f284ec5fb0c0242728dec3c5079a46ee40e85fd101946e66a28dfea36f010440051b587922072891c04322462002718c803083e3fba650cb79172543565bc8b8e9c432d445b04e2596a22d9a87bd0f71c493dbe7b78e20a20343dc71051039566440a83ed07d22013a8e5599100a107420c54c4f659eca2a7a83cd07914953dae5188a4aa1cb28c45284e8d9412286a750ca0914413a6674c8ea0a103420474690e51edf3dbc7adcf5b20fb41f486ed0dd1ecb3d947b59079a0f2435e86b8ea320ef41dc71790d4a15f42bc4074e339c663282885d10b1c613a4e8858e929c6b442c71a51b3a2163282840d10b21013a368858e8ca1cb442c8724f6fa2163dba7add10b1eb541f6885907ca1bb442c86e4f65a2163d927b5d10b1ed541e68859078a1af442c86b4ea3a2163a8a83bd10b20ed435688590d4a05b442c8165071a21641c2717d10b1c5d46c639f8550a35f0b4c1484e398f42168271ace351c71328671a89a69d273a4c650502da05a268a838d071134538c671889a2994338c44d44e2f9c6238ba839d07318ed41be629906e9d53314c75450d9a1b2312a884d1091895437e86f8ca0a20f441c65051ada1be30428d5d107182138365cf8e0ca1eb2e7c87a51a9973a43d28d3cb73170d46965b88b86a1cf) (ReplayFast.packedGroup 6 0x3f06774813f2072386c3ae8deb1dfe14f46658fc1211534be81c87b10fca20746b787270e5e205c12387331a760e1c1ab836906ce036407280cf01c2039c40288032672444c40087831dd234bc40a832703c637fc70880ff24a61d7440581c102863f0c7358c9719aa207c02f917522e6108490d4d2fa0720384401878301b2201488980e70e5e205c123841f1cca3f4c6b5904b08b636fc6fe8d2f1bd64eb629c88950a7534be3998727070e40e4395871d1c023b6c70890bf0a764cc47a28f530aaa361c4058d2f1c7e397292fd25f1c0135be393872f102e091c399813b24ee3cb48f68383102a0d5c194906b1c22494c06c88051ade4eac3c14d6f9e8a0d5c774875d101607047fc93a51cd603844048153100611646cc4ee19dc235ba9d5c68b1a514e96405835727494ea61599016a74f039c90b53019012040498053a59e8a3fe4915c1431cd54af695e922b10014e8e03f8dfaa7433064884539f835a20329cec75b0f1135ae8a08d6b1fdd4e6e0e09280a3fb2a4c54a91fd0b2620329ccca47148a4e5e2a5813110194e56406875f0eba425477d933a9d2b04ec74a516d901645b444c9168a097200c7f7889320954e4e7df938ca72331547ab8ea89b232d7c3168b5c9b1f363c6c8918ea71f21548a6538d827e04ec29b530390063c24981538b88de415a981c7f526054e267a28384a70f41d43e25385828a4e0e8058f34a703408c7f7537f8e9a0e3c3e1537d86a2205a9bdc1b3035a201471d880ca6f3178496b53779c964a7c2d58f4ca0af11e482b91f0a6274c4c40553758e0e1a2c3bf53739c9611647685371a56620029b7c5fb0bfa202c1d1881ca6db10dc403536b87223d129b4c34f064a0e0a9b3ce4b253e4d962d58e78a6c70d2c1c34ccb9016050c73c8ccb1cd54d861c28383069e3d129afd147269e3f52981c8031fa6107c3458fef1ad6392c38381d926064d7c06c8e65100e201440486212672116c40090631cf23d3c3c48dbf0b8e37f440586a902821f243cb880ca6bf15dc403535d9e160e0a981d3030aee201a9adcf1122914c0e401868b2606399440453598b921e02981c8030d161c1c8618fd3243e392c981935920014c0e8618ce3253e4c0c400535981b2399440292b3267220029abc8030d164ce26abccd11aad3d461cc8f509d4f0d448924c9b8e0e48947cf4e33a0720ef43bf52b19fe207048c851c1903a1d54362932b8f1e3c327cdc7270fe23e6c3a39274a3eb47d44015035a06a4cac8e04da99b524cac95890351c65438699590e0a10336a495890809eb736a49588f5aa1af36a495890d69d3f3a7c64d510ba562442a749d2b11d2540b6958902ca0e34ac48384e2fa56238ba750cda91d4138d671a8ea6a3674ac48d95107a656441a86fd32b21bd436681a90d89d1b36a47465109a06a442283dd03520f546ae99591aa9d234cac748507fa65641fa83cd2b11b5241e283ecda9256241f27b7d2b11b523dba9aacda914194d4e6d48a0e9c6f38dc5145301a60220229a8c0450a6d327e8468ef1193e202a9a7cd711b8637f29a6c577100d4d2e89581412026202c3ab902320b5398e7788e591cc54d261a99347827e463a9a2c3a308f23f0a9a1c805212a45da9a0c13b1a8f091c74a5085902a395c8178037210948ee91d88049aaf355c6a3533f9e8a4bca99ec46309f216d299cc80308ae4ce299dc80d2302225c8c153398826450299bc35f06420e227afd0231bfa1d7c7af533583d6189c40a5333878a37fa998c53b0b921e0a997c3972399328e8b98e771946207a8e6c32723994bae975858710114cb6311911aa1ab3a1c86a4ce79926339c40f4e95865e0e0a90fc1b5036e487c4044e3b8d521e5c3e34e3f835a3fd2895c14d2256203274fce371d3e28b471f8a1510b6285a71ad2b11c6a26e44db8e3b1d293a1e5d08e8717454cae5f491a317d540d66238f0b188938de71b8da994064a7c50252b191d24ac440a842511cd4ac647492b11006012c47352b191d210844734e3f944e38fa74ad1b31d2948ae91592b1102936b66d68da920694ca62099328a60f1c749298edb260d4ca62798536a56f42fc29c92b70f0d4c9e3aa8780a4b33bc492c5325828637fa991c96923e225aa8dccd5523714c469888816a6432d2c0f58b4ca63f07a498ec1091e8d4c6e6aa8dfea6333bc49895317902a1084209920903c62002939c8071e7649cc8a553158b964c4e9418e6aa61b057c986531180c23eaa987d29f1f7e39e2986c39102c6057483a8f1d1cf220343c792caa61704ac40653098bf61882983cd85229535866b0881ca60b3dac84153039c96117c860530181163d3297fc42108264bf640092fb83c644ca97cce590a7949fe79d927f22954bde20f8814a5eb092c1c152f3870e21ac1c452f1865a20526bccd751af23d02977c1411f854bb67088f44a5d744ac2c38e78a5d3203477d916ea5cf1e1c4508784a54f091440a92a50dee3b6a971c72b0e3a4b8c95352e589e62002971d08d0e3a327a970c245215942367f8908ca5bf3bc42ca916aa5bb079440a52db81fe4b660a19150a5af201c8c6889523154b563ae8780a5a7201c8c7918b09ee390489952d1885e13ec74252af86564aba967c149259b03fc73c52a5a54a14f2965c81d0746050c6b052c984f2450a963c72b0e3a39847c885090a26)) (q (ReplayFast.packedGroup 6 0x40e41968815083e4eb472c93191ec605140a192cb1e6a341485e8dfa9cfb1abc40250df848a0cb41c551a9a3522e648798bc9172a434c5e390df172243ec5e290e121b2346e60d8f5920fd465e40583a302760cbc9d2838899db20744008c991d1e393480580191e69396e8d98e931e664c8a85ec39304fa0abc0f6903c9fcf267c4ce92bb1fce203276ad20b27323b52982d0ff21fa2bc4751901126093cce4cf8f33133941ee60b907b18a132664008e8f002e39329aac3d122ad3a9675293549c7b0ddc8ca4d7b864a0e4498e525fa4be2032842d11d1f8535be6b78779210936be88f8d8725494c760f7931c9ef3343c8bf52a7a0720e241c5813f02764a9a965c143103a0e8c9658d151e693f8640484f11fc2459a94fc1f11001338608b8dfe9f8315642aa853ca023291c2a58a44a7432f2486f8e912741421684280e1100542160709084a74f4d049d3889520214216393872f0e3a1cac3998d6f0f461ed440b90851f823384278889509e615842ac8edb253e40429b5c391274940469a085391cc3107c40a832d05024c5a94fce1b253e398472c851b0a2637b480881c10fca2072808c801101240449b58f790fd21a1c40e913122b20e8c7aa864d0c9e1b2c7358d6b22823fbc0a0923f1b5e35ec23c880d104212a46fe4f7990124dac4008817048e3de41928e3d028a050489581431bfe326485e8ed322b207c472d4c99902e326406c8f0919da20146b691470726397422d919699db036478488051ada451c72e845b1fda37f48ac8e1503e237ec157903c9c7b202473583b122a2392c0458f09228d3de64048f791cd60e8c3f2881c9ef3050c40b936b10023de40f8868b22b13de6123838b0fca20747a283911e914dae40b8245065a0e2c14087e5103a0e8c735936b0785326640b82a71a1a0b9a808c817102a091419687f3050240bc80887e5103940461d18f551fd239ac1e18d09197a0e4c6fd536b82864daa670c72f1ade205c67090110a3e107c773881505024c5a808d0110e561c7467090850e4e1cbc39987b11ade205c9c685370c26091c1c3936919321f9440e4c99874607047a29319271e050c8898804a0231c9c39787331ade4d0440b4ce18e4e1cbc3998d6f102e4d049d34fc18e4e1cbc38e872b0e6635bc40b8ef11f824d049d3c53d0a7604fc20f8f8b10293f0639788171ade1c743958ef1112a3f0429c841f102a0cb41409316a21f116c6fe50858e5e1c743958d6f102e202c7789085027e04ec29c841f102a0cb41409316a10b1c9c399872f102e35bc38e872b10163bc47c58815083e4eb47e0c7270e661cbc40b93411adf1ec43fa87e5103a35bc393872f102e091c3da87330e561c747e08777210a0e1c09f910f10024e9c33e868301b2033c07381d703a620148898ce10ac2451c8a4848b26ce425429c880d1de24042670c805102e1a2c40a81e30d0619f41238387027a04e409f91a31efa14f49a8848b1de239647919177228e4d0c4058e41212220347d482af028249f46708f3d233a3264655881ea74f0384401510f848e0e1c09f84f3221e34a2842d08510024e9c0708802a74f3fac9d3508586ce0da440b8247210a0e0c9d58815064e078c7a280d901ca033c07080e7100a200c90b911301fe3de4920881f002245d48b984211c96451c2b0855f0a6d490601b800d22e93de6720805f228e207c72580371ef142161b48817048e04fc09e8377210a0ad48d18817019e038407393ab100620548178e572652078c9a88ce7253e158402f91471f52392c6529172a10b468c40b9017019e4eac40a908500be3eb27e0c7b10fe61f9440e8d6f0e4e1cbc40b82470e661cac38e8fc107060e2c09f80d901c2039c0eb81d3100a4ce4400924110163bc471e8ced19e20a9c7f482bd202e346c68c8e7d20ca0ebc3c191af1dde1bd414784e7212249fa920c72f0e3a1cac3998727103a205c12383830716038407381d31006036440291132672200492081d7019e0d9c09e8139027e42249d78ef11c7a0a9c15e90171a3634647669065030e1e0c7db87071dde151440a84e72122452a9d7c7270e5e205c1238733070604fc1c5881d0e561c749d79017234a402c1738cc71a323b3477487830e0e3bbc37a881509ce424493953af902e0a9c1578e3d1bf639641d48f62998f38f46fd8e5919fa3d8a8d2c13f0e5e205c12387330e561c746768fb31c7a390498386f5234942264018817048e42248258d6b2282331c22d805f275e415a844c817048e108420f9317102a09d4170827b03c6405c6fd8f2719324222920ccf51c7a3bc472c880b028a3cf4735809d1dd23fbc2918782a46337ac76d4e3da00604f409c813f102e38f491885390a7a4904210841f262e4a7c40a827504f637ec6598cbb1ee938f61b38817048e1c1c77786f5102a38442738f1903c63d1429f8421262e3ca467d827b1bf638f48898805056a4c4271ec10900fe38f47ba8e4100be32fc64a8cc322963cec40f90cd101a071c0d6919ca48304fc3c18eff0a7214f477488090842107c76d88151cae1d7413a827b101637ec0e092409f831ec43f2881d1ade3f0469753af855e3eca7e0c377027e40e43978817048e2074399871d01b2038407381d703a620144019339222620043c18ee91dae465416b900f202e35647e08edb0a7a400498390911029) (ReplayFast.packedGroup 6 0x3af43bf87031c66481476288051dc648941c1542ba62a170c4054ec781a63b1a976d0391dde4bb41c54f8da7de13c473c530183aa4fb43f78fe31ee2203430781cd10154de69f681d523113dc69f681d52321338608d8ce0a453469440a5425900e1fd4a12880524523dc440185771e613dc6785834d100e0d3c40b9425100a3dc49148d3102064de4406930122a202147c65301900e205c42f8f4d010a3e3640085771f194de640387f5100a10dc9bc904ea84b48a43fa8807284a13642bb8ec2a84f0514805542581aa200a9bcc80726f25092914c34f102e0d340818f0b2452200c06988030fea201435a87c327da201c40286b524ce07647a752298fea201c1a78817069a34c40818f0b09b248a4a1380d3100a413c35a84370f86499c8a48f4f035a2034a14c5ed25ad48a626c80d9100a3dc435a843724524542a13c807069a13643fa834f102e34c40818f0b284e20340d681412852202c7a68e4b27e203644028f9d209e1ad421b8dcd1b621f0aa13c34d069e205c6988f0b284e201c26c87f50c2250a49808805209e1ad421b85e322914c060d993011f1a2002a14cf7101b22012a13c7f5100e13642bb8620a84b15dc738542390be45427c6c80709e63e32a10c437228d507e2678620a83b200c0239142a8373d146b08d0322ad50661408287102a107c4015417a6c23d144388388a82b004440f54138d524d0aa08c4771015503e4019023226d3e4623984711f21503678891469f0b201c21b8f84a8174e2c7e154098d72501e77282b7228d356e8ce8d5b1f6d34768268d1d233950165bb92bf16e9500e7828efaa5d320346ea879525d145e640e87630d861cec8bc50a1901a1e5c8505051811e022482854018c562002784c17f274702449d153eda7da3c2440151bb878e0f3c8dd5051a0a220129ffc80d1df642548c9889b23054ff693e81b923394fee77d918ca7f34fac40653f7a19a4f8a9fad2ff1029493e01e924f00763b2c29b53f3900a1ae49a153f1900619f423a9136a66746548ab83a7266538de71b8a3ea6a738dc51e4e359c6a4d4a9f7c5031002042c27f8808a7db035c40284d701c6203a784c4d91e12203a6a0c1131a814c5677493149997332c4045307a60e201a9f5d1c9100d372e6e58804a76f4edc40e5241a482200264dd03919354dee0da937aa32f465c4045317883e4c5a997c34d265d4b6e96d8808a59f4b3c40452678102499a951c27f25454b469688806a7d310bc4034f8d9f1a201a787d08d1e1d35ee1a78d7a9c671d34719539ba736203a9c7d38f101d38fe71f8808a4e3488493853e78f02172429d53e5874a37ea9f1c80d037a0f2482653e18e063bd29efc7250f854f7674780131c994f6e3c78f409a5f2dec5be8d2f16ed4f662fe93c0a7af1c943f387c69b6b36d43c353b783964eda9ead15710c6454a9e7c431228d418695e9061102d3dc63fa8f70a19f0e0c86793cea7a71d341ed93d1a0ea1f2a910d221279f04fc40753cd9ade201a9e5cee922a54f26383877ea78f41d43e453c589ce494a9e1c7330e4e0e0a9c0d38110154f0640e8ff11d994efe1408814a77b488409d8ec2a7772a4c8958a94a773202c0a09084a3bf477c40553b787463b5a9dacee907721e127b2cf650f114ece691832926c13cb61ab8f2ca763040c07d8f4520d63cb61a58f2c9a5f2dd495f8e20a5872e5c75b91af258532ce120881ea0af0b1440f4cc79016408c8b451a5a2b2227c89853af9de24eb2961d39125862f1c9d04ee19dc22022844c18312d149fe75b93a1178e46be8698eb51d0e2e42964d1e723914e9e37a8eda9bdb04040828f8d1001465e0a291509b0b0404085853c9b0336046c2918e9dab04ac76a510d8eaa19f43c25019a04645c294ac2c3252942a66c38e00a3bb47744055295857e471c7078dfaa623121c82d52499a0a4922953d2531c021e2c3e5520fa41e20526d7c805099e485a7e3ccb91bf5378e6f18d811c01399e859904a9d931abc3e34fe19c3a37fa9abcee9030e45a2965d2cb01c2200a965d2cb101213c4405881d07460704393872f102e1ccc395871d26ae3b9c3a58fe122ce444c7648e671cb23f1c4028e4b1b5e3e2c40a841f0e0e15026d7c81710020184278813b1dfe14fc6d792a7262e108440a837919fe4c440f19295197644d29abc809027e15dc2af938f1e12201488984590f76451a965c7270e66207438e872b0e5e205c96580e126ad345679a8d151ac14d5e401841309e6202c1d181c126ae04fc09d938d1dce42a429f90191dde452c72c88151c2210bc7358f63048a437c40281451e8a0e440f083c3221a33fc94a53579f1620549ab80d910094d5e4018f0926ad4b2e40092cb10060214393872f102e4464399880b103a07046bd919707461cac38e8ded1ac23cd468a93a7217a200c405911d1ef63f0c72c8145275a37ec21292c8a74f1c1c88c4ded9002202c708814301fe447c98c8e6b275a33542128f74a5971c9c399880b103a07043978817100235ec1d1872b0e3a4b2c6f6838b1e8a38440a193191dde4e9c40b4ded901620740e08d7b232e0e8c1228815083e37b47088143223e4c649d64ded9016207412288150d1609240e08d7b232e3d141c4813f102a107c3839001275a44c46f68edaa5971c9c399880b103a070439788171af6465c1d1872b0e3a)))) (q (q (q (ReplayFast.packedGroup 6 0x36e49168dfc9a9f353c7ee53efa7de201a8b9c805228e45cc7ce53018f92228c3e54daba28e36ac9af52e79d96108c401511d96ca434c5c08b94a79315fc310522f901a2bbc808922e992f325c40293c901b2203a7afc1c11ebe202a7c0c80d103a4f8c1e48d571dad3af61228faa992f325c40b93c9071e21840b1816f02e20e5c75e93ed1f024474401933908b2484c8a091371fa6205497e8e41100e3e342da91391dea1e0c77485bf25cd44e67bb852f227144769e480e1101d4b9e407881d10164b9c910911c9f03325c9e48ebd02e205bc0b18861101e3ee47c080d927da4c049fb85b509e2201a980d3ab102a03649f688171c82201c7c6842f10024bf401e880306a24c027f1d38b1f953e0622c80e110053ee633e8d28a7ef169c6e551b79c8210bc8db92fca23b07048a64c97a792203c06c93c9101e0e3c43081631d7a4fb464b880308b23e7488e881d27ee33a48a351c9900619f489b8dbf1d814fde401888f0d621a9c70493f7239219f47889095093e20340de83c91f6d4fde37e86f50a5214bc9fb511d871e325c9f6880308b23e74430816302e23af488e888f0d4e38247dc85291eee14bc2da91399b12452a7dcc88f08b23bd433e8dcb0b6a3e34403511d992e4fb4401845919d2451a9fbc80722963cec9fb4c97a792038440751c9a26e1e0c6df934e9cf706e40de8e7b101533a621b8806a6231db498852ff9e224cb27ccc80b1e7a218c7cc51ff99723eda980c8050d1619f422c88150b6a50248488dcaa5cf202c40e92e71fe207048c452e79a9a331640e8d271c670f146b053c98fea4f228b9c6b1212935364058e6b1ff2353429e536da6da205a737ce6f106245ca6f8ce851be2452a9e4c807071e4fb49e4886102c605c42bb8f8d1c654f269e48cc50b0a50b69f680e11d854f2666293c9101650b41c7886102c605bc1cc81711d7a200c745867d23461a0c344881525ce4e2c98093ed0b0a3b1440291ff08b2205c7e5824305664bfc1738e411f8e48047db51ff900a133c22c91ff1f3a203493e8fb6a5cf0e3c6628ebd2792058c9808fcf1f85331666293c9285a0e3c430816302e20e5c75e93011e7a3f0c774878725ce205490193010dfa1bd481c824b070a4d746ab8807209a33a47c691c8998b4c04662881d279250b41c7886102c60e640b88ebd192e3ba43c392e72072205488e880323461a24125920323da3a9c9ae83e3102e3ee440382e71c8210dc7e39138a23b202c88e8f8127da3f8c70b880d1f6e3f1c05f80b71c06201433c8f3e992f058c9e48e6b192e331440e880b285a21841cc8397267a20348268fb71aae33747e38ca7199239cc401911d218a385c05f8d1119653cfe79f912c996720147c093ed240632cc3428679102a3cfc9798f9d26f932ce17380df196539ce34591a30d122054901824b25e60f8c173533d8bfa4cf4401868b0cfa1a0c40a93ed1ce64fa299ed3ed1fc703847f14cc5a792202ca16886102c60e641cb8cc5267a50740c49143211e200c88e93ed057a03849ec9190a11f06248a1868b0cfa1a0c40a93ed27d233a476253e9900a11649f991ff2402205c72093e906a2423a8a1d04d1f6e355c7e383fea83b4c047e1533d998a4f24405838f02e20e5c75e8ee903163f349739039102a4cf44018f81283a450c01e8ecb0dfa200494184f919d214fa662d3c9101650b41c7886102c605bc1cc8171072e3af466288151ffe218c7e68f3d20724cf4401911d1016218c79e8095012e3f3481c9203014e345c12583849a2f480c70b8f8120720da47a2836707e238447778e030cf219fc6fe8d1719d2411c7638807100a3e3479f85b49a2f336468b881f195e32c40688e6f26ba20149f48fb89a2f329c655812d1a2e467c15588169c07092c15482e6a67b468c344824b24064bd41c283e31ce93ffe9808e6a998b4b9c77493011cd549e637a92789a2f201c2bb8f8d0e3e463a674c577100d337e3818786a10b3bec40353c9a79220541c7942d10c2058c0b7839902e20e5c75e93ed210a17ec3108577100d42169f690850c0218842bb8806a10b4c048268fb7194e20349f69203103a42142c28fcf0e06188476b93c10f0e355c66f8ce90b72170c68b853d09e2201a68bcfc71a2e0b046628fff1bf6201465f933d100201040928f731cde08046578e03103d3f1e68b8d051f8d42168268fb7101a201c2bb8f8d0c424214095914b231e3c2c4488817048a49dc85687870b8614f2842c81d1e8a506c9798fff1dc620129e4c38f27da3af49e493ab1d8615dc403542d871e3af49f6942d102a421484e919127564f22842d42d102a0e3c980816307323af440593ed26ea4f24383880327561e1c8c88ee923764212a16d42d071e4fb475e839702c621841eb93012406483476c8faf0c42202c8de8171100e3e34a178ff91a9a47b429e542f9cd63ba48f687869f5f15dc4034ed99db242743ab86210f0e3ebc81c92f4a41b50b490193ed07ae48341f7909d25e618842bf8806a85b480c9f6881d241a42743108577100d480e9f692212405483640583c5071e4c041eb8163072e3af490692f30b0a1c0c7e78e6b1ff2353429e84f1100d48361cb880b078a4c041eb886102c605c41f58e6b1ff2353440385771f1a14f481c870325e94c067b89301241948164058fc323e744748f94e33900e) (ReplayFast.packedGroup 6 0x50e6a1c8a3aa89738d451c4ea1a87228e274cce991d4143de87b944a9d6f3adca1d4eb59d6a50f2758ceb12885436e86d94429d5f3abca224eab9d565112964d2c9100d521e0dc9486a6674ccc40e530d82b24c32a45d48b25a544e62949138a837506c40e5191a322203aa2cd459101d32ce0e08cb2a5d33744974535180824d42960c7e52581484e9f69212a7ab4f5440e4f719fe63dc2997c109265d4f7e35a93de9db320545bb92a91db143ee55b8a3521f5525660392951811524e1ad8dfea323133c8c84e139c264c8a95fcb83257e2dda7d7d38b1e7950fe3a99260a29f44ac8a7521da0324872879d0f3287538a6714943ea7432dac5b28b6d170a2dfca32cb7b28c938ae7158800a5234a449d051e3849a3e7a693c4791bf9431e5b78b8321ea431c7548b6b1a4e2dfc6ff8b9b23c63eba709ce1328a725a44b5945308de37f2a48cd89198d41c629891409abf51fc7b5502da05a357c8385031903a1e6c8184e87a7d620340dc814120ff201c8c793eb20fd40c640e860920615216a42943e9c1b2024278913ea1eb43d47068e8717313a3640b8ba31d19523e7208fdca91b37dc700528fa51e37f44b4847d12d541fe866904ca1f7293c75651af9c4a41845c08b97172246bc87d943d289241faa45c807231622248c754898e9644fa8cfd023233d4c9e33e9326a90f050498a5485a1a238a2a41c78b0f8d3a968858ea4a60f14dc29f8de7260d52061cb8f4ca643165477752fb807a4bea74ece9d26413a3692693a0a8ab51547464cc5825637fa752ce991d4934866908cc49d4b44047468ea51d454eee9dd8806a1a7434ca1e547f9d323a32a3ec0d9100e515ea2b880ea8f73bc4663546d8f1a1f22693cba3102e349c94890c728d951e68758e26a8ef25a49c5896aa8eb402c1734f43901e1fac7a15473a8324c5aa38ccd9209934de69b9132a7773bec9dd4f219aca3c8266bd19b19ae3edaa37d3751029388e711944b16d65172a2fd45f231d51b69d08ea8a8d736fc6fe54699bf6402c13a82e6a8cf0e9c6b04e8f90023934747800f0026207aa2ece2517024184a32cb9b28c9450e8a18800a3b3202c8ec8dfca587205495f8c551eae3aa45b593a125865172a32ce0d24fd518e44e9188a8c34efc1e1545f9122452aa2ed1c51bf9334e6688cd32099516e87d9448a7234e4482954419ece389e7139440a58720545ba8d912585516609d938ea8af15dca264fed80763fb282bc2c720ad513640787f509b23b0a9b4c24726d13a265238a45025e3a22756cead28993dbe7b390ff1c4e388ca208f6ea8ab442c74c4ed5948e3b54522545392d211e44b554519c46512aa27c86522a53a26094881ea3530d9c12083849fdb010489188151fda3fba7b7d44b27414f76a1c8a39288e436ca218abf1e363a4c74e9321143e28d452a8eab288a2aec7ae90e91c5250fc5278ead289a2adc88290eb1c4e51045b78b831d3e43b487c91a71002442c74c8e8d260a388ca258b6b16fe2e6c706927f16f62d94712902527ba3dba8f2d1e513393a967b590829cdf39bc4004d2f8f2e1a943e251a5902a3fbc6de91a4a45f3bc42a051fda3fa48ba830d0611a5d4c869908ea4a25b44b48d45305a3fa4c126d4d32120c244b46d45081a3fa4c8483090809eb747f49908f5aa1af4c8486b4e99a6423a6270fd0611c3d38868308e20a20f44b48834e25a0c238928d5d12d235541e69909078a0fb4c848fe907c9edf47f49908f6ea1f3418487c5083a3fa420a74fce9f23fa3a2274dd1fd1d3e3a6aa26d1fd1539512e8308b54a89344b45e24e379c6e295a71ace351449511e71b8a58a88b47f45505443a3fa2a92a20d06116ad50fe8308b58a87b44b45e3543ba25a2f22a1cce3514453b665bf8b6517363b6283dc0fd020e37fa8f2c99f23ca41eaa1bc0151cdd50d60fb902ea8673334667904ca23b20040f48107226540d628084ef1c014e868968b6f16d62e145cc90f31c1a4e8481a8bc7280a4472a18c2471e5950be1d18e6aa30b3fcc8c24fdf8e463f7a8ded2b51005342e6858e6a9f5f2d9476ccb7b24ff44b493f520da416201a93fcb9724fd409e40393eb0f2a3b6a991d0412646202a9a9c7270fee3b229ddc8071e7622448c74e059c0a202a74fce3714ba3a7a71bce351c6e288c9dd880b26a64af68fc8a2ca77738d471b903b144547f68fe93bb101141868308815257a409c40b519fa7163dea762c0d9101e15dc7624cb190061a2c3c085c71c613d963458f649c6b38d4990d3ed13bd409e8139321100132be89a8cbf1bf53b1e7638808a5872dfc5b28b9b16f638349614ec788b244fa823c5bb0a754e469c89072a7b7203430493da9a2f1c747ffc7950f8d4f669f68fcaa11f20342c390951e81450e74780191c9941ee255880ca57f2dbc5c18b8516ea4afc5b452ff9fda4bfc6fe507f9d2241fc60c907aa83b11b47f64f3f9c963cfa9f4c14910194a7e314929ea6fb0d241a68dfea843201435a94209b073a146c1918aa25b2f0c1268bc09967423488b8f0c9a2315ec74250c583c644ea739cee90f014e9e38e872b1de24eb49d3853e99933c2c86752318a6e48c49d64ca782fe325c73c4cdd8e9a0e3c3e1533d81fe200279fc4591e99380e07f8dfea7ef449c40b532b903a1824995522d8e924d0a80cc80b0ebe36846cd90189b73)) (q (ReplayFast.packedGroup 6 0x3da2a6ec80b222e50baa6dc80729b65374070880326ce0cb440a841f065e0ec481c81d527da0e4c1c88577275a188477390b1293a13d498954dba9ba03844019367076207549f694db1fd620141c983911c961164a6b8e79293a18842bb8806a61b37348a4549da02620749c2880b0bf65272a6bd3ef269a3b9a9b3d4dd03b64d9c7f5880529ae205c123935d26fe4c349f794df097a4d34742530d9fd62014a6e936703b6535c40b824726ba4dfc35486b31dba03840ea93ed29b64c34a6fd4dd03b64d9ca6b8817100e537c1c78feb100a091c9ae8e530e9a529c173937f0d521acc98080e110064fb4a6d839328e615dc8a086210cfa40fc833530d9006392c22c84511cf237f498694730cfa4e02a6bc38f1fd620143a68f13100d537e9b394dd03b60eec3a6838f1fd620149f682e326ba3b741408815050e200c20f83b303aa0e4ca6f880b29ae4c347e154df9fd620148d180b122823fbc22d90230d521f0c171935ca6cf4fb49b385850c41495692a880ca0cf3fcc805881d0c02404c2fe924920ce3eda9b3d36729ba0e3c7f5880529be1d3430893df102e0384a719299066e4c0c907909910014c0ea6e80e126054a669818814a9c70a049818814a6cf53740709303102a0a043a6838f27be205c7f5880529be4dfc35794db29ba184476e94a701c24c0c40a824310061aa435993d31fe60e4c1c882e70e060cb48d5936726de538c405930d1f6e3f1c79e94a5100d4d9e29b85391fd620143598ff329b64d9c4059299216237dc25e92d6a6cf200c1c985c5261a4d9c7f18fc2a9c74dbc40688030c024a64811881d1c3a3f2c1cf8e4b08ae11646ff92cf1001538676d8d810a7d537e39388069abb205c1a58d5d202d53769f69061100d515e123838ca70b050c9c25215900a10c490a4d9f900a367c6d184512685536e403857729b542d635990b4a9b7536c401880703b2515aa6dc7f528595366a188ff8a9af0a1c40184cf23465064a5c904b08b64e2a94ec42f08ae3f529cbd39725395356403872f086e462aa69c80d212a37f43cb9180a7bf3fac40287f927bd53461208367070d4c2e2a5930aa57f2dbc95f542fa85e202aa21c80d209a3feca2154cf89e220240d69222a55b1c9c40352998b0a4a6440384e709ea4ab294cc585253153368cd939723154c6e2678f3f22ed34ee69d931b070d34463938d109b8337f46e09342a99742546f78db3226d53262c8915ca98f3ba43c354c58e9e1e22a61c413008a2002869d1890bb6463a748c81504f6090c0ef8f9ea8c7518c76154559306200c88291031592420c82094551ed546ae209841f100220540228e56a4ff38dc74d8f6d21f22afc78d90d11c52469c8d98e9d292e294c7558abb1eba3d9c7138b6f170643d450f8ba1102e260c4018b6916fe2e6c879927f23562dec60c8b651d22514486990ff172a44148e28ab728a63ab488594c1949e51fc51b545fa8be201a8c2c80b230a3532662d3971989457e81b915f03d62052a5fc8150082078c9045029a0522002914cdbd2451357e88291031592420c81d8d5ea97b079c81e4ecf90063b3c020949aa977041c8e8c34f23a152e68d19419228146be40b8ba3249a46baa5bc7d110394e76377939ca96b146c8b454afa95e200aa59c3c907d152c67208e84a1730a04a0c90b910294f461f093d0a95f44dc4458fcaa95b44dc2df880aa0ab415440654ab8b8e44daa54c5dd1019529e94383e70f85529629c853709ea4a0a980c74d20ea4c049e98817048e4d72a51c75722e1513e16d944ea1731c1485c5307a60e3a12a50cf8d1a99527e45391ca9cbf1f9472f549d901a052c0a4949ca5ff37f422d92fea6631ff438190c29d733ba49b78780a7234e4475c5053a0a63ae2703ce071d714f9e9f388a726614ba62de92e91de143767378cd92891472e37a91caa28b17248254ec58bf646427f5cfeb100e1fd47625059900209341258247102a205c34584150c4a1cbc21991d320b246348a286f30df637e486e534b8f1a1e3c9a5549da016513aa4dc68b1029390e3c78e42a9333ba43e78d60a91b15dc96b86fd1b07360ca46534ba696203289accc32269511e5299446a92f287c71a52d38f2e1f12a22ccc31cdd436e1e481490296436aa21cdfb0292506a884cca1221149464058dd524a150f638f872d1de140c620f9030a23f335c6b05031a06213d42738ef1223e4eb2818c5371c5a447a9f2c14527c94876405921d2046147c7f7506da0da202296fc80b0eae1bf437a92df0e7240c2819c807086e37726f9cdf71be640ca96fc80b25be380297dd2fb102d436ea0d8dfaa2532ddc5b78b8321ea2dac89490da9bbb377440350618aee3b0a712ce2520c14b6640480fb25b13776742918b1bba3bea86dced921b14a46086922aa8d710548a04d6b9ad651aa9c8d391103947ee8fd8dff25223aa27f0cfe11de1476e122838ca55b4ab48ed518583724612824d0491e4d3ace4329154a89f20747a2944f1e6949b6778926ca1ab17249d652d58dea4b52884ceb522123064870945ba8b643547594eb1a86634d4a2454939ffe3802a24cf45289237fa91bd237103e0d8ca495449863e0e1286ccdfb22523a3297dd2fb1001441e88390d8a213441c88451aba3564422759ceb32891511ea238eb09c6f38dc86d543ba88e436a71ace351475) (ReplayFast.packedGroup 6 0x516440294e91002115c403842f242e104c7ea86a91c1153a6407880b03821fc409d94f329d2038440188a70fca4fb4a2c88051e8e3c2c9c383731d9e0d5c71f8d2f101a201c217921724763ee499c4ecf9006201422c8ecf024a04349b08e529a5f1fc440594f329d23d1c40781c128b2201409d87e5114e3c2c9c3837327da38fc40688071a5e20540208125021a4d8440b86b5086e1f14a1491489a5f202c40781c11c7e2abca799459100a1fc409d94e90fca229c7a38f0b270e038407280cf23524fb45948d2f008204947e98ff91fca392c699911d193a3dca9c3c3851e060b7440b93d50d6a4e1a697c80b29e64eac5778ac914ba201c40690111c6e2afc78d90d11c523a7c7b690f923f226dc40292bb23663a74a4b8a531d562aec7ae8f671c4e2dbc8738a1f1e16038407280cf027646a49f6836906e63a3c816947f146e47f4a288d2f29e24d82697c80710061fcc7ac87e520a630544538c75100a205c5d086b51a5e10dc3e28d9f25fe4c4c8a485ed25865354839853118d61de48d24f47901e070409d9459100a0e241c191c3049a091c40a881729e21ad47a28f47266a201c6b78437224153a6405880f03821fc409d939b29e65164a7481af101a201c0da880927da04ec402880b1d4e038440b8803086e487c8a38fd522e6538c7dc9123226e11e474b81250a6213c47e993391ff23b8c40a91cd10013a5e404880710164fbc74b913f0b2617947bf876f1a96517c086937d20f6433c8e98800a10f0af48434f099016050c6858f08a9e7202c3fa880f29e6205c3f8943106520ccc190881529e237fa9c7c8051bfa1a8c9a154f38fea203c09d8f5929e6202c3fa880f03822ca48fc8ac9271e453440289b727da03844018329065e0ccc1908c6b102a2dd46ff94f510122abc0da81ad18ea201c52e880d15de1fc43f987e5114e1ad49cc94211ade10dc95d9391286230546b6845b1a5e49fc6c892fea9eb200c40284592842201aa79c80b0fea203c199881529e303849d593ed1fa6399472592d89e4b44ac8035189a7da03848c44dd39dc6201a9ddcdfb27464b328ebd1d7100e3b6c9dd8dd31e494b360a792cca9df213c173512da25a4e429e3c74d07b64f1a711d10121fa388a8c8c5fd232152aea558780a9db44dca0785c70e921e12887c451221d4fd620f93f49ad71e046b5904a9a93352481754eb849651a4733c1e704f640f27c8c80308563e447335397a6164e5aa74c35706920e22a73cfeb100a200c267920108a24d6e9ad8804a85f1dfc91290aca6ab3fac40288030aee3cc2752d12b0b0e454276cce931d3a512c5298eab15763d747b38e27143e28d45278ead156e441487f945116d638dc55f8f1b21a238a474f90e321f22dbc87392bf21ea3b64a2e8fe71d49504e6ce9412a37f38ec3e591bf0f8d4a66989935ea6b742549ad5423a8463d3285ccdf70a9d4dbe4018feb100a133c403857726de1fd4761536fa6de201c9818801217213c42bb929910063fac40284cf29b606b479f908b200e50840a488170fea1884809881d201e3fcc0488d7b293a0e841cf8f4527464d546ff536f901a1fd44018feb100a201c2bb9303100242e4a6d8f3126de07646714ddba9aa1784827536f900e15dc4018feb100a133c310936f29b652e41e18fd3065a2052934c5fd0fd618829d7c4f5275d42e64018feb100a42e4a0c841f102a0cb48d588171f1e15dc40354e5a50e1abc173913b1a02344c9d150b9a172205c7f58805100e15dc7c750b9a172161440187031dce14dca7288012606201aa72c5852532200c7f58805099e536ca5d90bd29ca392c22c8f3f22a2217c40692690ff2188285cd29910063fac40284cf29b642e419788070aee4c0c40094bb217a376ca17880d29ca392c22c94231e7d539619788032972450434594bea85f3fcc2fe936f0bf62074a4e880b29b250ba6edc8031fd6201426787f50c4142e694c88031fd6201426788070aee4c0c29b88011fc635ec85e8e4b08b242e493487790c4149a6a6d8ff326de52748a850b9900615dc40690b9035a513285ccfeb100a200c94c94db1e7d518e33d847520954a6694c88069b5b2014401880108ae451c6d68fd4a5334fbc40185771dce4a647f5880527de518c7c288172172200c8d590baa8c7200c2bb93ef1dce3fac402946328e63e3c40b546390064a642bb93ef1fd62014267853728c61de47615463a53215dc9f7853f2606200407f810910063b9ca6d8feb100a133c29b8fe31bb210dc40b9463217a12f422c8de7106e1de431092691da2487c0d687c30f8e20346ed9026a4d33fcc1239013293a20747a2839f24d20e2aa31c24710063fac40284cf1e164d741c58f45103a076ca314dd99bce3a148a58df11bb2429a7f1c77d2281538e25a8fcb29c64502981c8031fd620142678daf085e115c20993391faa3f2ca71cda729c54a669f788031fd620142678101100e200490b842f08ae3f542098dad9f9645046d694e39b6e4d3a9efcd3b202d4e0641b8ed0a79f201435a93cea6030acc40b54a783623fd2729c8072842205a9ebc6b527ad536e3fa94daa9bf503c9024eb39d6646729b2d3ef1c964d92a6bd38b270b202c40e93851f854c4e40286b308b6451a9b3d367100d43269f790c91f1e50c440b5125a24a205a9b3d1891ade3a127b4c8050d52))) (q (q (ReplayFast.packedGroup 6 0x29749788c6b1652305445389b7130631d49c881d3232a05840af8aaf1d3e3d244058ac91cb6050474e880d15de512c95d90111eda50ec52990f9157e3aac78d8abb21a23d747148f67234e389c894945123fa28d450f8e99142a42248854f4990063f4c40a880103c6091c9f88f4923461a0c17393f3250e20348bb87c51fa23734704915706ee46aa7a4c81d100a200c89b9213216a4a643e28e4120ea45d48ab8cdb06ee0dd47a451958fea203c3f988a70fca207472593ed100648844038d6f100a426440081d703a6403c0489421102e091c978919527e24a348a09137239642d43e2907520ca1e0c37e852920fd4a3640291a30d060b9c9f99287101a45dc3e2927d1fa23eda8cac7f5101e1fcc45387e5103a392c9f688032442201c6b78805213220040eb81d3201e508440b8247101646548d186831f720b9c9f99287101a45dc3e28fd1251946563fa880f03ae074c3f2881d100a201c9108d6f2132200480780911c964fb44018fd3102a508440b81e3048e4bc44539141226e484c8ca878320721bf437a852919f641fc9f593a307a620328cac8052842205c7748dbf240a465494c82a706ea424286ac8030d161c1c20f878321aa412a996c24b048e20549968816a5e34fb43bd8e4b22824bc440b9421100d4bc64018fd329724bc48d55035900e10bc81a918ca16f4fb407080d9267220128ffcd9d1b36200c8879140997b32f48ff546fa70e508c0a483971e8952fe89b94af234652fa9decfeb100a200c9de946f08b2115c85b8808a8df3fac402857728de4ef49f78803295644fc93d810110021f046d754ab9fd62014a3793bd1006133c3df9217100204043a58808a77b15dc4018feb100a133c3fa86211fe64ef479894ab28de45f47258459243e39e47a688091e720e5c1cc949d1dd21e1c8f6852d1dc545f64018feb100a133c3fa94ab22fa450429a877f26de444a8becfeb100a51bc40184cf28121fd42bb86211e6252ac8d1867d0d061a2c872868905ce20540ec83332422451c7ea8dcb1b86538c8b28dfd2246383c9818f9f22fa20040f38d0120ce46ec6fd54a79c1e402aa47cfd51f3a523a86dc81d037a436aa55d46f0f661d2c2bb88031fd620142678f310e9a51bc40481b51e7e52ac8d1868b102a0ccc90887bf228d52ae3a688031fd62014a3785771e6220240da8f3f099e188489b91410a6a4dbc3c094ab1b7e202ca53880d0f7e48b2a37c8031fd620142678577289a1fd4a0f813b1fe651bc3a6874b10124dbca128817048e4c6c785872723da0e1c9ae91c3065220543458cb10f023ba492e93a510394c6e2bb88031fd62014267944d0fea507ca37874d0e96202498188010202509440b936f0e8e1d247f9813b26363354943948d221e12f433e8e850a5614b46b5548d902e3f4c40a833300824744907812523464504a07852b10163a147fc834b212133564048801020204ec40288030f8e41d49308fd3228e45dc40a8e411c120ccc02081e322ea14d48d591d1024a33548d194990f0149864048e4b221e508c33e880d204e1d6c930531b9fd62014354931b0f8d509640294211c9637b2a37c8031fd62014a37936f222551be3fa88030aee513409d8feb100a3c4c40b946f0f96091c98193752226200440a8101066601040f18125241e468ca17877f1bca50941a5948d1fb739047ed546f90063c2c3938d4724ee51ba98dc74d1fd6201440187a91b9a4dec98d4f01a2823c047f75483a4a6520c7004ebd9d7a205aa6dc74d29b61e12986d30d0f99387e8ee881ca1cb1a2c872506b9a4237faa06c805086e5032796cf2d276641aa80dc8031fd6406a6e3cdc71b9a3c3288ed02b24bb15dc3ab880b0e9620243a387490eaa1d4c92e81411fd626dc4028fe523663a74564920b0ed631ac7748aaf1d3e1d343fa8eed223a47e4a4b8a1f14ba511c5298eab157e2aec78d8f5d21da43a470f935522a238fca538fbd164e3b0c7388f431e56513463a8e2920a21f3c3e987d515e230544018985248a4ee46278e071ece4ad4042910b1c2e41cc713947f1bfa2dbc95f8a371c56439c52790791d5a420c55b91031d4643fc88090f716d638949c4945d17362e5c754906f1d6e31549eb91aea6ab1d5c4058ee90e9620243a387490eaa1d4c92e81410fea3bb4735811f223b3ba43a58809101605043fa8eed1cd61d9c3a3874d1fd6201488e842f10024d546c2810925054d56404814122a238fc0429354a23b202c3a588090fea1d9c3a3874d223a38fc9f68ec2a4bb3fac402880d0bfa3bec3c7925ca23b4fbc4058ee902823bb47358df125f134ce2cd916ca7f74fec4034fe5933e48cc4ce4e5381c2203a697c7490d661f0a767c7490d661f228aac80d028245529c3d15110c239e2a36c6a928d952de6048f59296d51965b68b65170651927a3c817055e090c0ef8fdca7132e045bf940516c952567ac949510394e3e40291770d564e3a82cc79d1e813cf60a18f3ca7fb4ff440654e99dd23b32a64cfeb100a2024933927b1e9935e64068d7926861aa46fe4d79901a35e484d9095299139f67f58e7c9bb7177c4064ded9012201c6f6872f2846376c40654598fea53ca9b6c35126d953ce40594f3101e0704a2c88050fe204ec45380e1100653a49f78ec70202040c07d880720b24e22a74c80f10160704070880327da) (ReplayFast.packedGroup 6 0x42340de8e1e99cb1ad440b82431c8210bc40081e321ee010402287030af614da87bd0f71e6d390e87e86b30d52468c7dc8dfd1c1e1ad440b80e11006443c357928704860b9c9d593ed1c5e20247f587f127de390c67290b509124d3c94c846f101639049e4880103c63eb489d8d4f1a26201c2ae85571dda34ac0ec81b5035a1f2c4069193113620748a1900b227a4a8c69891de9a574a1c35a88170486078c6a78fad10121fc4695914d26de477a776d08d1dda464a695c8090d6a34ac698902f29ca3d328efc80b0e063f3c7bd91df29494f2687e80e110061aa48878feb253210bc4034ce5a1fa1aa40708803221e4fb47e5841327de43f435486b5102e0384401910f0d5e4a1c12182e701ca033c9f68e2f10121acc7f587f11002078c0228e571e6e340469f8ce521ee390402f8fd5212a48cc40681ad27924b3c7a68f7527a634b464a8dff103e049c0dd919aa793205c12193a306fa343287bc8010d6a43da721d3ef0d52200c88786b31bfa468c9f686b5102e090c6e58d731c823f2c201880103c6011479b90f7a9ca44ca717c0e11c5e43dc87e80e1100651f49f686b5102e1acc3548feb0fe2390c89b940f10164f2440a87011f4647d43c4936f10023ba46bc90bd03a2056ca0553c9a1fa0384401947d1c864fb48a092130d521acca07880b226e43dc35a88171fd61fc49e48d79215e07440da815b230a203476f8dfd103a4d148e44d79a8fa1acc8a690af222e3c3c6bc53c9a792201a721d0f721fa1abc070880328fa4fb435a88170d661aa494387f123463ee49d58dfd102a383c12182e71c8652a42da858b0b22202c40690af2792201aa54d0fd100651f47f587f129523bdc8a693c9100d52a62d286b3101a42547ea91930aae201a721c1b502d605b40d687cb227a390c40650f781c2200ca3e87f1211a43dc8a694a909e2201aa54d13f0b6a06d40d694a90f9548de9f78167227d4616a3e8da31ae64a648b285b51c82100c0b3816b25f943de3f890f7230a1c0c3bf5185a1fa1acc35480e1100651f49f687f10d6a184487b91c91bfa4a1c7f58e2f230a16d42788806a30b468c401947d2392205c12385a52256372c6b9858b0b2239047e5880d1d16205440b8703082646ac7e7880103c63eb46a78d2b230938be401947d1fb2201a87bc0e1100651f49b78fd9100d43f67f58804a8ab14dc9bb90b0a9a3428c1f45323a01637ec1e99064a3cb47947f28804a253408c3e380d91b9a45da9ecc803216a4f62a79d08d037a42828bacfeb100a1144887867d235951f622c947c9d8f3b1ca3ed47d1009357e38c8d5ea127468c3bf4d5f8e423802a60cf5d21e22b2455b903b29823ab28edc32d23b5337e3ab8cdea1f73a6487d8d5ea07b40f48055145a28a14e29acc803083e1a2c29c935920954bc64018d9d08b61a0ca764dab9b7e36aa8cad19527da4bc463587e5103a1fd4594880f0fe21fcc60a8e4b136e20144c18803212631d49c8880714ba508440b824722ea202c56481c1215e454c4068aef02d605a495d9011155e53cc8d98e371d3e2afc5168e9d1eda3c6c7e9944b21f2434440a8b7714a638a475591a715763d747b38e2724762004048807f225251448fe8a35143e3a6450b8a1522163c7c4b4932326c2062c1938d14a4772014401842f2672485c7dc923aa2eb1fcc9f68e4b100e508440b82470fea46543f2881d100a200c9f8917523463fa48a18801085e485c7ea841329c5450e34588150d06203c725809100fe51a49f9880d037a06b48a651759006410472593ed0fe61fc44039421102e091c3fa880f1ade29743f292f118d6424c63a9391232a20747ac8b29182a229c4db88051306450489b90b5242e1f144009075012201fc807917502d606b4557880d15de4aec808914326c23cb481c8a2d21aa1e0c81d8ed90b9a2b1a8a1ce37157e26dc4c1880320823a4c74e910b1d3238d45298eab157643bc8688e291d3e438c87c881d100a450c86b8a37149e3ab455b90f11ece389c5b790e729a228b486a903b1eb6515489490fd21ed534629a878303a241928bad3ed1c96201ca1088171006201489b90b5242e200445391770fea203c6b790930f8a3734a07911b03e21f9440e87f3201e20dc03f809120ea4fc494c8e4122821fc41238a5d25e231ac63a9391232a2ca460a9153158e0394067921322ea53445228e2f250214d479681c50f060044006881f1dd24a6a717c8011006410440b881d100a260c51690d52076205471791431c9a4d84007801320720c9c91b93cb0f0538be5bb89b71d263a74a25943b143e28d452a8eab15823a6c78d90ed21f2293c7568abd1eba43a471491a7100a38bca3f8f6b21062ae488290eb1c4e44a4a2890ff21fa2bc495d907ca9a3200441b88031c96484c8ba80cf01ca2074807913708ee205ca688cd9069e35449ea54d1900220dc40b824729a20e0c1c3917f1fba40e41b48cab05c20a9c3c1881f27463cbc6498c9522e9454e40781c122994f5640e88031e8a37fc8ab93d522a634f40de880b070a20349f890e5265a4d0a849c807100a392c9f687b9228e4db4a0490911fa620528cad3ed1c96201440394211fa6205c40a919528121ee41a89092a32b1f9440e87f3100a1fd440787f1100e04ec9108d6f21322004807883700fe024472593ed1fa62ddca108817145a)) (q (ReplayFast.packedGroup 6 0x3fc35a8817102a078c94386af05ce200c1138d1321ee530c9d690b1256e3c7c3a68f089a1b205c12392871e161cac393871d0f764f0c80b91ed070e1dfc3c392b726ea49646aa91a31dd2205440582e703c601141938d0d1e4634ec68081432746528283fd3ed1006480c7b88feb100a3cc40ec936f277a4c0c400857720fe3c2c393872f0e3a205c7f0942f23da1d343a4878124ba48c440e841f102a092c979934b1e8a384407f92531e7e1d6c66b4fe18e3a1c9c3958f0b27da1a2c7dc90e50d0620549ae90ad064e335c2459499256d335e397881703c61c74393872b1e1620148a39177268639042b09091246645fc29e92f9054e34ec77880ff19ae4f1c784507fa7da200c7b88fd91fd6201479881d9277a4c0c40085770f8e1f0c69790750e9a1d1c8f58437102e41fc8d187690d163ee440a949922ee4d0c6e69235246637f4704880b19ae35dc98b8cc7064e0c7c7f054998e9a338c24590a4a0ff4fb44018feb0aee201479881d9277a4c0c4008fd90f861d348f587c720ea3dc49b7862120fe338c79f900101fe042440a949923ce44a283fd3ed10063fac2bb88051e62076498188011fb21f0c3a691eb26de34bc3e3913722ee3f4c6b88dcd102a37f48948dbf23cf40e43c05129a7da092c40192031ee23f647f588051e6207649b787c30e8e1d343e39075277a4c0c40085770c4210dc40b81e32252338c79f91e7231e41fc07f8109069652649a68eb0a2531f1c83a88051a5e200c9f69213226e45dc8948fd319f63a442f1880b24ae2032758cce326e63cfc96490131d6220729a6c7030f013f667ec8807277a4dbc9a64fd9900e200c404947d1fb14d367f588051006480c7b893ed269a4054725947d08b6418c3a6839707324dd440a88070aee18846658f0b06920d446e9936d07ae0f8c96b881727de4d9427a939720262074a7390c1266237949128ddd27d25122a73c80323461a24872867d05ce539c7fdcffb2015332e2bb880328fa392ca1790e5091642b49d687870a6e170c77493651016332c80981452706207280ac8071fd6201490193ed0aee4054a0491410efe50bc2948dd2a8134fb47e988152606200499785770c423fac40288031e624d347b891a30d1243947dc868328120b9c84e8f0b1ba64db496b84f51faa48049cb9233101a46748cd90132369427640293ed28124cbc2bb862124063dc485690910f0e3f549008ee92466203484e9013223e207284ec5771f6e356c84e91bb1a9a49249d18f8ca02b201c98188011fd64fb43a6934d20c63f4c40a90150f7e451a80acfeb100a39049b684371d7a0acc40b534d9fd6201440181b51e62201a831cfeb100a200c22b880124063dc49f693731e7e4ddc667880720c64d340848ee3102a1884809881d1e8a4bcc80a8f852176205c24582450f020e34774831f20d5339609d9276a95f4ef440752659dd2421a936d3ed01c2450282fc41f20bd501e9439406a0ab164c82a50a7a29637c4853534b864e4c7283fc7470e92156c3e38e8720fe37dc405934b24da207481c931d25d93f260408fc924cd376629b8dd90a7d493e765924f24ca4c1a88fc3c9223d42a629b853f1bce42a272ad2a50a7a205481c80451ca94596404947d227d511640493a32565406e8d187f51006406c89b940f10164e2ca2293b51f8605440a09164a88b1d343a58e3e996f32dca22539d877e3bd29e8d47d0b6952d6a5a8fcaa38351f44014e43942a3c7c50b538996d64e22818d031100d46468c8880e9d8b3b144074f318aee3cc28f2cd9d23c94de63a587caa4a31abc3e14e7f901620340a88e7e9d0320248958e80a43b487440152dfa5be2072976c70325d94eee9dd8808a5d3170c9745087a10e2072688cd11100d52e614394b89b9f373c92853098aee4c229c3d38710113fce7f993789d673acc40654e38962538aa11d42310114186830880ea9770ca4a5d54b19e1652c29dad1a327694b8e6b792e2a3cb36848f24de39bd2378a694d47d1a5138be84685fd229939ce401881d102e37f488790951c1e3f4c7ea88151c82078c89d903d23460b6c13d94691a323b341408e72a07b40f41735427a26e11e46df8781217a0e8ca5c8fc3284e0b9a87ed0fd0d6a205c35986a90fe238bc4048e4327da03848e081d127a206d40d688070f9620343ca878f103a1c0c2bd909910021dfc3c490bd1dd2387c766880b057a402c70781451bfa48149ce84bd1db63442745d0bd2015470607088031c8638bc40487f12382205474594af26de45328e0c0e127da390c71788090fe247048a6936f0e061dfa8e0d0fd0fe21c0c84686b5102e1abc12188030d661aa4943877f0f120a041738e1f101606e488b92b1101a47046fe910f213644da70fce1f100552be87e80e110064fb435986a90fe21c043c494af103a07044058e1f8ebe443ca0754afa11a038440193ed0d661aa43aa87571bfa443c40594af0372387a721ce4327562052721d1a31c5e202487e86b50d661aa49438feb01c24fb47dc93ab1006443c7218ce5100e34d46e592991faa3a1484a900d101934d67208817048642442178d351002078c07f8d4f0e0615ec6ff935123c2395a70fd117213533964038e4321fa1aa48d18fb901c2200c88793ab27da38bc40486b31fd633946e592991faa42544068e85201b06b42bb900d215e) (ReplayFast.packedGroup 6 0x200c90b8801020252bc3a488a70e9a1dc429a91411fde392c23a94231cf9404e3a58809100e3fac7e48803242e200408094af242a205c40287470e92229c3a6880b1c7e49a473e8da11c2a19f48098eb90f8e465c3b98535228214cc9305197914e1d243a58feb100a201c7e4874d242a205c4048803242e200408094af101638fc9348e7d1b4219f48098e151d721f1c83a881d0382391c766900f232e509c7458d6aa84f229c3a4874b1fd620144038fc90e9a485440b88091006485c4008101295e202c71f92691cfa368433e90131c2a3ae43e3881d1c8e1d1c29894269c8f3ba41d18780a84f205c123881d1016202483a81c110063fac08088051d9a0b5c16f900f232e3a2c93094269d7320740e08809020238fc4068803036a4dc48a99445228215dc31090870a6a3ae2809d4af10063c2c39392cb238647b440a841f1ad539f64068feb100a202484a9343221e392c79f87971cf949a640688091fd6200c90b8801020252bc402878f24d2404c84a9343221e392c79f8e7da2a24dec8959262a0271d5483052698aee49a2830c8030cfa52bc83081b50f8e3c2c393934123da1e02830c80326e2453478791369f93229c7f58805100e3f240708f319e62203a7e4cfc901c2203a7e4c8a7100e3f240ec90609f93201c453925b0aee3f240ed8ec29f931d2c40488a724b6201c2bb86211f92404c40e8feb100a1d3473e8e4724ce53247a78f0b0e4e4cdc8644e478e96202445388070aee18847f588050e9a485440b92870f7649ec1238f4f0112391ca774fc98e963fac40288090e9a401c728927b0f76499a73ec577242a205c3a58809114e1d3473e8fc929923d3c7688f0b0f521c9c08180fb048e4ec41c3881d1c92404c88e541f901e06f48a652158e963fac4028809114e1d3435a92151006507c4078ded0f7a201c21b85772292461ca6494d50362376a6f6d41f242a200c3a588a70e9a201c4078feb100a1ad440492670aee37b48c3541fa42a3fac402941f27de3e3c403857724b5507e90a88030e963fac40286b51012507c0da8f4f24ce201aa0fd2150e96229c3a68feb100a1ad4a0f880108623e949e78e4b28462034403872f209e17b496b541f90063fac40286b510120214a11880d100e1cbc21b904f229217b496b52158e963fac40286b51012229c3a6921510020404403872f086e50848a48e4b1e7e508c406941f101e487c82785ed25ad507e72588071fd620147988577243e37b4a0f4eaf9d563abc52f9011149d357e6af9492a9b7205414083372421491e93692471f9552c616b8ecc9eb73fd4803912b22d5377e7428ddf1e754dc6a3e8feb100a392c22b93709a3f2024a3e85ae9a4b20746928d1f037a0f246b04e239c964542878cefb247d435e8d19419209538b640384e71c5938d671b91b31d3a442c74c8e3514a63aac56090d7146e293c7568abd21de43447148e9b21c643e47b59083157243c47b38e2716de439c95f90fb1c46435c7b590831d463d6c81d8ac8a1fb1c9c3f890fd0f853f662958fca9a1b4fb47e5541da28250747e5546b88ae51aaa31d463100547567bd91d51f8541fe406878f1c9e156c8c04f71a0720cb43bf4db59b6a1dfa8e7c80327e2473a981d303100d5226a448808a6073fac4028803260620243a59112a6074ef498188011fd620144018f3103b215dc7b8920327da4dbc83f86af0d6a1aa46868fd92962450482584bd221e3a146df94db19c552c69de930310023fac40286a90d661abc35a88172962200c2bb8d0d048e4a1c798841f102a078c022942f0696497481c86fd0e06326c79485291d220e1474292c91a8a12f44068dff01fe406a92ecfeb100a1acc35486b50d5e4a1c98188010aee1e043bf8ee924ba387c3a69427097a47a2a13c80b103a205c4028803226e509c6fe8e7308de4bbc406542fa60620042bb8feb100a200c8f6942f21221e043a68e851dd2497470f908b19c6202c04894d7226d52c67f5880510060d3c8f6942f1ad61d3420f934b10293f667ec8feb100a41fc35a8817048e1aa494393ed1006480c7b88f3103b24c0c40091a30d163ee440a910f03c652c41a78327291e4c5ca7154b1a77a4c0c4008feb100a1ad4401936f0d16205440b81e30d52443c3598dfd234615dc3578d0d048e188479894b11ba2375470e8cd3298e0c7c6ff80ff2162011487b8e411faa480496b9233101a4334a5050b190063f2c9d690b108de3c7c79e880aa98f201435a8817102a078c12388031f3e4c5c75f935129c63f2c85893ef1faa11bc4058e41294a53947bd8f4f298d334e70e8dd51ba2375c401868b23461ad440b86af048e4a1c81c87710e0642b498b8ebf070a1f2c9538fcb1a8a41d43ca881d216a11bc6ff8cd31cea3d8aa58d3bd1fd6201435a88170aee200ca5890390dea3bbc98b94e0a9634a1c9de930310023fac40286b5102a205c0f188030d52443c12386b30aee52c4a668dff1e124244a478e8524024b5c91984f51fc1533640b81e3048e15dc402834b202e4244a478d59240248cca6654b1902a386c18f8edb26a23e7a784cfeb100a1ad440b9303100220540f1857701fe3c2427a9351296243da784cfeb100a1ad440b9303100220540f188030d52443c35992870aee1884784913b1c823f5490092d724663f864069397294305248ce4f099002))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404c3e150d1900e4fb409d832f224a508440b8ea720261f0a80ed01d21a13fae7f591ea9c6b407471a50d7a1ae5042a35d46b2821536ea6d9410a8c7518ca08529d9fd64a72927d24f282143ee80e90fa9c3f387ca085145a28a50428ffd1ff282143de87b9410a16b42d4a0852f1a5e250429ecd3d92821435686a9410a32b3fac8ca5359a6b2504291dcfeb24754a667f59298a91f3faca475035a06a5042a79d4f3282149469289410a61b3fac986540d9fd65032919d2332821443e8879410a6db4db4a084e459c8a50426cfcfeb1b3d4c4e7f593129ad735aca084f919f225042a6ad4d528214e3e7f5938e9d9f3b3ca0853d7a7ae50428dfd1bf282134be6979410a6b73fac9ad4f699fd63da2a71d4e32821495692a9410a9a7534ca084dc19fd63702a72d4e528213b66a08901d1db14ff69fe94109fcb3f94a085191a3225042a36d46d28213b167629410a4f749eca085033a0665042a3fd01d28fd3a6680e8e989d3b407474e53dda03a4f729a9d35328213b2676494109c7738eca084f139e265042a10cfeb2841423e84794109e7f3cfca0851b7a36e5042674cce9282145ce7f591729f0f3e1ca0853ffa7fe50429f9cfeb27e5428685094109e673ccca08504ba09650429afcfeb26bd4dce9b99410a72b4e54a084fe79fce50429a1cfeb26854ce699c94109bdb4ce4a0851479fd6451a963d2c728214aee95d9410a4c73fac931527da4fa5042968d2d12821426684c9410a46b48d4a0852179fd6485a908d211282136a680e8da8a10340748405113a2265042827d04f2821447684c9410a1234244a085095a12a50427d2cfeb1f493b8e77194109f133e24a084f9d9fd63e727cacf9528213e3e7c794109b633fac6d850c98856504299bc6b1282145de7f591769cbb3974a084f119e2250428b1cfeb22c553263539410a84f10dca0852618d6650428cbc6ad2821490e3549410a7831ad4a084e8b8d5e5042830c42f282146b625e9410a157116ca08520f89a25042934c4bb28214c2625c94109d73224ca0852af88a250429edc4572821336e2319410998712cca084f75894e50428bcc4b72821532e25894109ad312d4a08545789465042a5dc49d28213f567f58fd4a2933fac8a452d99fd6451a71fc80320463f2a892cf0b0e5e4492792cf2510115076401841f2839504ea088feb1b42504a6d6d37128fa0e3c404522f8e0e48ba97dd4111c8210dc97d545590124fbc9bb90071fea44ac40594b509125152a58c3d9296152360a28ed0a4574eec6ff4dab9fd636ac89b4f31a6ee4502981d41126063cc44034cd19016334491553a19e8a4d8e9b19448a607038498150258f7e404a711d4111fd6203484a874d101232b4354879722ee48fc7114cada8223fac4069095221e37f489b93431ae61eac8c150ff81c24dba6d3cdcd0f8d3c86a088feb100e10ac7908fd4a6834d0440b4db79fd63f2c6db935f1b4e451a7fdcffb103940767f589b6a8233fac40254a38912528a8f8d1f1282140de81b901ca3c713a48f14d379a7234daa60c0410249434671b8e9b23663a74a258a531d562b0487190f922163a6451a8a4f1d5a2af487790d11c52469c71a90fb29823a3c87f8f67195a514471390252741478e6c3853ca73b468c9ce501da03a457c8f14ffb9ff63b3281fca5d1d55349e2378d26a42b42f494a4d8d901206b47fa883720d952bea57874b0e9a201c7e48d8d20261eec7f588050d5e1aa49438803242a205c40487491fa6205412181e3207e41c4a46503fa34619f481f903ca95f201c7e494af1b5a1d2c7f5880520261aa4401910f0e8e448c405874d1b1a38fc40688090f5612d47259151247e3bec3ad8e1b252619f496c9215102e229c3c08e4729760cbc9d28dff0696515a6d6d12310161d2c3a688071f9252bc6c68e3f1fd6200c3a4880520261aa4406910f0e8e20243d584b51c96454491f8efb0eb619f490a8817114e2074a1f8f05065e4084a398f00a53b4a744024d8d8e963fac7e488030e922014809912310161eec3d58807295e20243a388a727de040493d88010aee115c2178fd5231a3634857880d212a4fec2ef867d0eb6200c402880108ae3f5440590af101a42549f78dad1ad2103ca658f9522f232cc89b8e4722a611e40aa8fc2a247404c3dd874b1fd620144038fc91006202485a9123020249ec40084570a623f2a891cfc910061d2c7f58805202642d43d586a9100e52bc90a881710121d1c3a488a70e9a448c8d1868b0cfa1da48878fcb1eea06b47fa9007225614946634f75902a201440690951faa0ccc908512390063fac40290b50d52202489b8e1f2096392c25a888322ea443c891915128464cec40090bd1c2a3dd4895880d0a92330c66d93db1e8237ec40e8ff1057a3bc46639357030a3c549578124a027201c7e494af1006485440b874b10123fac3a38749114e1d3490b880120263ae4984875724d206b49b89177241e44dca0787811bde1e349b790ab2299483e40b91a30d16483c1998814a61320247f58803242e200408094af103a4c2472593f11cfa06b40de93bd22994c26a57881d10123fac4019217100204049599151284606d4895880d1cfa367c9848d171b4219f423a875f235a41847f690751eea330c7458fa723b2331c9e09243076e049275cd0130e9620244038feb1f92) (ReplayFast.packedGroup 6 0x20547308ee527b244ba6ead3ef1006423c7ee93ed293e509c40b8e412442447440093091baa1bd42879031275e3fc440a8e4b232a09140f194c327e23984a7692f1234643dc9a1549fa44238b496b8e850bbe152476d91491faa3bbc9e0910f275e205c33e8e61293e45d26cac7950bc23b6c9a3512f8f8a229c3e351598e0e2054785871d274e4bb49fa8d3926953f769f68fdca6b3229c9ac4fdd9b4218143038897211e200c7b490e11c82509c40088171b824db412382b31dca3f7440a81f10d16107c3839159225e36547c84ff18a7236149fa4dc19b42490c6ce934328fa43844008f6928ae1e5c7628e3b1ade498c38e872b0abe15846e08ef1274e1d3429e84810ece36348b4508fa19620744018ec50276201c9de93ed26123e4c8478ff1112e453491d81b510023fb4921879728ae404c93192d29fdb040409d88031fda50847e993f1102e20541228333278652fc85a9299237e46548db4fed820204ec40192af221e391433e875f1fda38c482588150a6a14c4292852b0666448c7c79169024a43f43c18817021a40aa847d0cb103a200c76293ed2612201c9de813b1f26423c93d8fdb1c964f6c957910f1c8a200433e875f1fda38c4080904b102a14d429885250a560ccc80c85d9024a0434752874d1f1e43f43c18817205735eca0b4fdba4f6200c762813b100e4fb498490cb103a4ef47c9908f28423f4c9f88817102a4384122833310024f0ca5f81012532408c8db91951a5d49ee4018ec50276201c9f69309219620749de8f93211e06d49cd923b1002040493d94211fa64fc440b8815048a0d44199804103c64cbc1c694bf024a0d5c7ed9298a4f7392c9758ecea11f36946d08d9d24861e5c7b490a129a64d0c847912b0aa6156c725901324f64e1c9694e3b9bc2229c71d531fa486515c8b14ec5901e1fd47624de1a4864b4a767d2af215647628dfd0130f85432e9f690cb10061f943c787570c124c248df93f1228244dc85a929926861d2488d8ecf0f0a1f343c48631080a18f46f0936d071e40e43a288151002205c403931f21be092c38e8f9725da40aa8dfc8032612432c8df8f691c8a412c8c88e5f1cc23ed440b4e5fa5821f9496a8e5f0a5e14a479d51919ed239149ed88010fca1e3c9609191209e205c73092d5210a4b5a8c8c7e523221d5c30481b526421e2437a852f1bb94c863a687bf230e3fac28f85d8a37f200c3f29309235a46fc9908e4f100e3b9497b5321998639049ed88011c961e3c3048807284e1c74395855f0ab6205c77893f50bf24c846c251bfa196200c984904b08ea46fc40a8d47100e1c74395855f0ac248ba6a3c475237e205472291ad19864f6c400947d1c961f948c8878f0c124dec6a387cd0e9a201c99592b3255a47b42a993ad0b7617e2995d22102764ab69bb9000a37f1f948c8878f237e52664038f0b284e1c9c2af881719ca4e9a865c8030fca1e3c8d1868b0d0619f48728689102a42549f6930921960b9c94393f32292122ca4c91bf1e164ab48e188070abe4e9a865c80327da19f434190950fca1e3c3ab90cb2656471c36492af08da3f547e58d6722b9432e3f288030f1e18243ab90cb27da4c2416b867d0d064254345881523460fcc6b18fd52686490c8e788071c1e4a7477290912016200478594bd0e9a49d26b1d3ed0fca1a2c40a90e50cfa1e3c8878f69293246fc7858741070d46fe8878f69255e46fc7728806a9334f6c400848b0d1620543f29191244204ec0eb880729323b949d39274a2bb18248e386c70b2e45742fc8d630bb1351e957910f237e4db47b4530990062024a3e8d989f273e4c4074d999012161c6cc50e1a42e4a749309094a8b70f247664eb59d6a516c87052038f261f3289fcc09057e301a741cf591d062072896d12d10394b468bb9287291d336e9d19044a5234a444054e0b99a237fa922c725209d346e6aa8ed6a5734ae44054f4b855e3d2c9f950e1a1c2346a884c5e51fa93b96a1388171dca0d4484854b9902a078c01e824305063e7a883c7f5100e15dc981942d1005346e68d9106a2d73c94803818122d537069218dc0a3830a1c8e094b8a8bb442ca3f8f6b21063a8c87a91011c4a51745cb9109248a32648404ce186d233847054ec3a6de201c2bb8ec3100e202466d92d109f61ef489f4ec3900e15dc4008ec30f6e4c0ca1688029d874dbc404874b100e4dbc7348ec30fd620743fd87f9100e15dc901936f101251f440184f122ce3e3c742918f1dc6415440b8e4126123b9488c8d47048e4da407091891fe64a941c393df29de3ecc86985b707e20fb49858f1f201633048cc4ec3900e15dc9b788092606200c278913f1d0a4c240708ec2a4071fd49014ef9900e13c47c74dc18f2e1f229b7c8070aee4dbc3fa942ca137201c393911ca11f200ca3e93f1211d4b26406880328fa44dc9648f0f2136161c6e08ef8a3d305049fe501b8ea61d549ff4f5fa8ae52ec84a8f5f0eaa2072964c80d1e823c3c84a5059901a515c82c4e91a48637f2794d15310393b0e40785771d85497699c8800a85f20248038ed1106e44744004ce39012461c88e8800a92741844004dcf9b9e3b6a9e7c5570bda458a6edd3ef1d0d461e3a685a928233c9489593809f2706b47c951eb900e107c298852b29b63a12868c0e127da201c09d832f224a200c8689371036a)) (q (ReplayFast.packedGroup 6 0x14849278803289a376440587030e0e205412586fd1bce1474291852720724c1c9fc81ad101a4fac0eb93c2a7f320544008f8f102e078c8538e41289a4c0c12593f9027204f47438f0b24a60e2c8488fa91c224a1c17082a71aaa4a849f680cf1cae339c6a28ca5195232ac6ff934b02124f1c73791551c9601fc90d86831e953a1e9f58e87101a41d49e993791b194fe6857935d27f1493e38386fd1bce148428e85272072205414190a71f1e493c83088171cae20026ecc6fd1de2141c6f385231bb2432c9298df7225e490c93093d927da38fa6ecc707102a148428e85230a4e3b946ec50cb9bce148428e9253231d3b1638388150a42147429185271dca3762847ccfb27454bae975889722d14bae97585d89b333904a1393f5102d380e4018e03101251f46cc4e039006380c40a868b083e412c383908f1d8a432c9f6926d216e399472593d91002385c7b488071fba4eb49f394270b76205c8508dc11af642f40d690db071e3b429f3c8030d16107c825870727ce435444a9358a6071fd498150f78b7e171c8504e03a7da446a983c807082641849834f718b0e1d2c9e8511b9006446c6cc8fd327e23dc494393c12486498440b94ed212a503c40382450826530c7ea91a31002390484891ab03c6353c1a7831f1c0643da7b8c8071006446c8bb94571c12104c40093f126863dc4984511b9006446ca5d93c12486205c9ec8e610a5245d2a5dd11b10063ae4a5d87971ed233a44038561225d33a64018eb91ed23904a2b879722364fbc9ed880128fa20247258ec526da06d467488071d7a3f742ab83e7229e17e2a5dd11b27de200c75c90ab2046201ca5d91491c82509ca118816a237200c75c90ab223645648a494bb100d4566401911b1d8a4564a4c93d90f2e539440353d9900642ac81193d9221d4566401848b1c824f6c400947d10123ae48478ec5219620744039427102e09148ac910f1dca398471d8dc11ade1c74395859525aa38028acce4b1006368433e8475209645647309174a2b31bf437a852f22b24faa88dc8032782490c85a91ad102e443c33e904b1cc245d437e86f50a5e3ceaa5dd095297635a49f8530990063b149848fdd219620746cd8d9d262642ac93087490d06446c8708e41284e53b48bb94e5226e200440b94c30f2a17a42f681eb048a373c66e87f1232a44cc07f81091e8a4d1c9b14cdd9dca34ba6e7d3ef0a52373c89985cd232a1e22a5dc803242e20047b8945729764c247ee90231bfa4fc433e875f1c9651f4661904b19ba3a949b393ef0a36176489585e9270e44ba66ec80328ae408ca5d8dfd0cfa412c9f88cc30ebe485c4008f7126123f7466e8e851d4b200ca2b9023297637f433e904b27e2330c3af851f0bb2179496b4cdd9c964fbc294851b22ea176466e8ea49ee3515ca5d88031d8a4c247ee908f219620746b7872f0e3a1cac40b8ef11ee2408c6fe867d0ebe412c2ec85eb0bd2497c73092d49ee31cbc40b81e3048a1c743958ef11ade3c2c401931321561d243418e410abe52642b08fd31ee23af48bf94c30a7a33ec68793a322b13f764018ec51fba4fb4a4f923b100238c4a108fd327e2205c40a824503c634ec85692d12976178c84a91cf262649843a491370b8e53946b78788a9cb3b948974d3ba9da200c7e988152986205c0f1824527e24c24785835106960d3c69d9261281e42548d18fd523563c8c720831f29ca380c9fa4d3ba2ee178c8974e31a7da200ca4f8fdd221e391433e8e312096205469d8e4123b6205c9788f0b25ae15242a28eef1cc245d2978c245215a39848bad10f0ebe19f48ba51dba7821cbc8a485df25ad45d63c188a722e934ee4018fdd1c8a443c33e93ed1c62205476290cb103a4c24a4f923b100234ec8ed881727821cbc8a485df25ad476e122942327de03fc0848d11274134ee4018fdd1c8a443c33e93ed1c62205476290cb103a4c24a4f923b1002509c8d68817048a078ca1193ef01fe04247a28d3b23b64db41a5912f289217842bd918ea3b70914856838723b61fc48ba4d3b9e161c9c69d917ea93f200c76293ed26123f7484790cb103a4884a4f8d6f1f6a1c7439593a7102e3bc4209841f1002205412292f11c96443c245875f1f2a39048ac8ff09f2b107c40a841d08223e548a487bb1cc21e127cac71d0e563bc43938f0b0c0a177c7ca914b278a14a431792d522b60dac86f52f19006527c7da88172442423c9d384131002107c40a81e3048a3c2c9f693f125e23af4a478e4126264252978d3ed27e2200c762949f1f6a205c910908f274e107c40a82450826200438e872b1de235bc78593092196207494393f325b24bc42b08d7b25da14f2a4fc8031d8a48849f693091fba423c865881d1c5a4474400949f1c82509c40b8dd520024d1c40a85df0a921784777853d0a6e17042e18ef11c321d1c6ca9177226e4a1c8d18ebd06f646aa6cace41100646b4a11848b0f9a1f1407f87830fe24db47a290de9bab200c8478fdd27da527ca1388171c823b14910911d26124fbc27885571baa365476e919527ea53b47229422a9db200c71f868322813b76a1388171c82200440193ed26123f7476e92f12046508c7e993f129da4d0c71f8815048e468ca6181e321ed508e4018e4b221e4fd49ecc67d20953b7676e93d91c96330ca11933aa7b3509c40b88031fa6) (ReplayFast.packedGroup 6 0x49dc92c92b72652202c245848d100242bc0f1880d212a4b4285fce951f16398485f8814a8c70384a29541d883e514c3e1926b2486202ca0e9463221d46f67898247102d514e883880ea337524c7ea4db3900638fc7808db3221d49f693e919aa51f4a3ca2991bd10153ebe725908b1d094b7691093651d094a7e94f92dca3d347a439387031f5d505e294924ea3d348848f494171c1a3e1c7898817048e1c743958f0b254e32a49948801294e1dfc3c38db526ea4adc92c86830916123477488152126202c0f18327063e4b4484a9233101a06b40a08e7b233a356c70554a79e26205c91091e91c1a1cac38e94171f0e32a4a538e61271a4ebc918856125961e24a36867d221e4fb46db54a7a6522004a538e61223242fe85f92311ec9529e3bf848f256d32a60708802a54f505c88980e110053e1e789881720721c1c37a8f87278a200492794b91e3b444c4014e0da82e297409c813d03b62ca48f48a2d24423c4c40b8c7524a234bc3e187cb223a305492188011f5e40e437e87070dea379c6c1920b102a2ddca5c9027142e46b48bc92691006260c4068e0d133e493ca2981ad27de139c7df85291e3a4a9c5578e3f0efa20745648c6b019e3d649ee93909f5f3ebc40e8f13102e494412394172442447440087c324864a1c69780e11006444c65487890f0e468c33e90bd05ce529c6fe4ca9a82e1f0c78980e11006444c7d79221223a20043e590751a5e32a477494171e26205c07088031f5e1f2c83a91e924421e549188e032126202c1bb926b1dad424e7309093262d32a6774881d102e091c9219287027204f40ed880d037a394c92d8ecd1dae0b04162837706ea405c65490b50ebe37f48878e0f1a1a4c8c20f931704f62052654c80d035a202c0a08fb7195248627d7d417244247a488e88010f9641d43e192431a5e3c4c40b92750f1620347d78ee90eaa1d4c3ab8e7b1bfa3b6c4058ee10a7a463c0a081ad1cd6398c826811d1c3233127d7d24324421e243c380e110064fb47dc91131cc2443c6bd90bd271a38fc29c8fcb09ea3eba8f4c13b282d360e6c1918aa85b509c9ad4f1da282392c9ec8f1d1015516e40e81bd28b537e63a5924f1011500640191411fde36fc8875335a66a500298ec3c928663d12972cecb007a4b9429f51d7900e509c8eb4f87900e3e1c88e84f31ade493aa0bd107101d3ffe6f3853ea3e347c47e14fd7933e267495d80bd1019390e50b8a151c863f5a8cbd427232e452278cd261101a20743c7876b27da3c048105033835a203440381b5207240cc9bd8f19112a15ec29786f50dfa3bec9fd8fff103a393c3c7926122f249a48d6941723053ffe0da81ad101a48849bd8807206a3bec9fd8fff0f2a49848bc9269235a460ca0bc0e1248d40d64038efb1c024fec81a8e11284e200440b8f0326c2505c1b9931ca06740e44038f0b0e5e1c9c40b9033048a433c6fc942ca0671c1c40a4f19a23a20040d6880d1c5a3c6481c81b50dfa1c1c37a8eef1bba409c8198fff0f96205c93491ad0ee252e48a04f198a5250b26fcc8070dea4f12a16c807249f493ca168f0b1d0950b67c7942d1bf138168468e7b037238126fcc707102a1c0c40b8df91bce3c6429f813b24ed3c666f38df9249e200c78c8c7513061c1c40a8703102e09148838b290dfa1bd49059039082614d4a619317100228b48d181e319f647a49438e8b2486498480b8c1528a629747428f3b22963ddc89c8e6104f61eec4068af11b1631ac7f394950f0a06b47268e7b212e4e4471a93d1155d425e88687571bfa202c707909724e547a638388151006530c3818817048a40e4209880103c633ec29a8a2d1bce37e49278f1918ea260c8838b290dfa1bd49058a5d1e76452c7bb9139219a362c72691e927da4b628f4c80d035a2bc440b9317090251f475c92af215625ac55791491d06398413d8c6b1fce0b9460a8e35272247a48b64f198e0e20543818817048a40e46f8838b19ca3bbc29f8e111e32530c40081e3265e3c9c8dc82b3202d493e3818707102a37e46f390391c824184a138801102e09140f1924f100651347938cfb24124cbc771917f1d7a339407f82ab0a7e4e8c6cc52098e0e2054400881703c640e4a2692092346200c1228e410dea1bf4a459287248649848bc9269235a523ca078f0b10164fac9cf8e86a9171c1c40a8801102e078c1229039289a33eca4593a31c2e37dc7bc8ebc9bef1bd437e8f0b0f8634bc897918f0e9a1d2c3b38df722be5244777548b8e0e2054400881703c61c0c1229039289a3c9c37a86fd2266040407f81090a7e45fc78587c31a5e44bca45874d0e961d9c6fb915f1dde362466391691b9a12142409176a2ff45fc8dc838aa89b0114020853ea49f1c1c8308801284e205c81c94b89bf3441c40750a9a78242a4789515fa1324fac4008d8d10194dfe3a6937ea86f200407f94369fc7148c7f1537fa6fe42a645587c4a2cf1e4c92187c4a8873314a2152979bf64e8c94b4faf90164a0c0a081b91f5d4ae681d92b89d8b1a0c8ff4de78e0e205437e8de70a42147429185272072092c7628809102a3e1ca44874b100251f48b388031b0e42a414194b9007a494c40b8f9f2782509c8af8df90ad93b162908ec5249e200ca268dd90eee35bc37e8de70a42147429190a71b02463c7778df724da46b48974dd99d8a))) (q (q (ReplayFast.packedGroup 6 0x441c8579221100e3b9ca1087e5260e4004927881724ea200277fc80b220e04ec85791cf8e963be2923d3ed100651f49ba88070e9613c473092470b69478e3a581ad1df14dd69ba80e110054dd69f6947d0e96201c27885b520aa3be477b81ad1b12441ca10881726ea107c20991ab102a200481c831f064e078c8f18f710b12162c8e78eff2299467694c9136a39f201c28f850f0b7a494c3c1918f091e473c6629243233a3dd48bb51e386660c9c18f9039100e508440b82470e9613c42da8ef9220e202c85792211dfe0dec8f192d11aee17ac73f85a323623eec6b7872b290e1e1a7ddd221100e3eec9a38f211b1e45e4a728cc521714dd63a58ef9100e13c48839375101642bc91093930276411e6f3853ea6eb1d2c77c8ef7035a51f440384f10b6a441c9ba9281208d4dd6a3e874b100e508440b8ef9035a34cc9ba8c97280e0d4440a94d124d9411e72991411f961ddc8234eb58d064252664ca3514a949d640a93511cad3be64068ef92072201c27892750dea1c1c38192250dfa205477d8cc8a4eb3be440384f1101a49d46b786f50dfa4fac91080e11d69417e6e18fd49df32034070880328fa201c27885b51b123ad4910939302763be482f8817102a46ac730837b1bc247a464b82b31dca53447dd8d6f0efd47a640391e91ade3eec9a390910bce4a1c3e24de1836a059c0b591e91b3235bc7dd4eb59006203440384f128fa16d475a81b502ce05ac93a8d6f1bc24fb47af91771faa49846cc92469ebf201c40185e51c12366496b4eb5900620342788f71101651f48838eb5229a3ca464b93ed211a445ca038fd32842205440b8ee506a23f5498994d11ebe4b2275ad2751e53380c3f28f29101536266c48eb5100d36266c4880d01c247048d192910e961dfc6c488071ade13c43c18ee91dea441c401947d222616d48ca94ad24424e347dd90991b32200408480ff289d52b6857905d29593ad68e091a325221d2c3c18ee91dea20746c48eb50b0e202c0e091391cda444491b8ef9102e48dc67f91c123464a443a5877f09e2200c76391951b1251f477a881d03823e0c6778cf527da47ca7c1c24725123e0a91bd1c123464a443a5877f09e2200c76391951b1251f477a881d03821e0c8839221229a4fb49369237226e36646df92989f0713c48e0874b28fa468c948877f1b1235bc88390991d0a20047c1914d246e36649364f8389e247043a58ec723464a443c18ee91dea20747c18d89271a3bfc20f8d991e3e2054084827b1a2a51a289cc0e11b113ad63a58d8909e216d4a3e80e1100532866508eb4a4cb3bd49328782a7a34f4478b88029b13441c4075291900e1c1c40a8283100651f4278948909e21c1c40a8283100651f43a585b52522468c6c4913924d9362637a8707102a13c4141880328fa4a446c486fd1c02494c3a585b520aa36d40d68de704f609d48d18e41284e41847728817100250740f18ef70fca465440e8fcd0a92154c866944d1d6634746574fcda31e14bc9364d899b6a1c1c40a8283100651f494884f1234652243a591070b6a16246c4880b215e0b849369347227247de785909099933b948a58cc925ad36d638388150506200ca3e929109e2468c4068db523ed4a46883880ea3ef1bf437a880d24a64fac297926c9b6b13c42c7874b0b6947069f691c09a3742548c04d598a0e143c9294f159e2a0b5416c90171ab2346a935d3a3291932f665e8f139aae0662699d453100d4436a298806a80b37348bb51a79c9651f473c50e7a1ce469ca028b6ca4b7349c7aa5275a8a6201a928d0951fa946f6070880ea3e305148f85453a83a444c40180e128a550768f4941d237a1f2c3e192612486441c928881d0f1649d4406925b215e202c8868757216a37f43c38de71a663bba928d1e928a6441c928880b01c2380c7c9880ca4a347a4a29941d21fa31ac8de87c32486498494792510f9641d4943910716522974789881718ea49ac8579153101a2bbc9f680cf01c2039495d901124ea380c91d880313064e449ba88151b6a2abc8fb93b505b63b328fbcf59048e305417391f725223f341f890391e054a4676b83691d1e38d451692911e5936d6a0e880d237a1f0c93087cb28a613c4a3e816d0b6a40cc2ee85e70b2236d4a69541da37a514c3e59075220e47a47898817283a20747c9880d0f2a3e2ca31880b24d60e8c76b90fd26d239846b093a51c22050c77794dd1e3e4eb27c5d10724b5518ea29910723d2507440e8f93101a0384701541da8a646f43e192612486441c8f48f13102e49d4406925b035a42bc7c9914d1e2e202c84693ed216a507440a94631f160cb43ab880b28e6416c6d98fcb225645ec725947d27b639e499e8f06a8c7514c8f490fca83b46f48839275101a496ca2991e9035a4fb478b941d229946f68de8f0b23d242b488394631e2e200aa31d4630abe514c44a87271e16441c8f48f13102e0e0c74a877f0f0e36d49ba8683102a49dc19392e30a76104c245848d10024b647ea9287212a4f7c4068e11215e494c93c880aa5c73ba4393871d0e563c2c9718ef11bd6202c92990af1c22361c6a993ff1ac13a56a2987270e3a1cac78591e91e26205c74a8f8b1cc220549d6868b1de21e2496593ed01c251b4a005463a8c6200ca29871d0e561c9c785910723d23c4c40b90bf0efe36d49ba8683102a) (ReplayFast.packedGroup 6 0x3c449558f8d24663bd407088029deb491c40b93db1dea400440090390e06379c40a92cf289a078c1228f27071646e49d452339012441c4078e65101a06b40dc93df0e9a491c8a6880702824aac7c68e7924424fb41cb83991e163c4440b8e171b3a36848bb923327fa356c6668dff292e205412280e110064e746a1929f03c63b948145497a7da03847e952ab9c96441c40793df0e9a491c9f6880701c23f4c40a8ee525b14f7e4049107101e399440681ad100e363483688011c96418492193ed25b139966358809100e515c732881d1c0e1e749ef8c751c76491c92190730e9a4aac8b1912b02824fb493152ab9012441c4038e3b103a203c921879d28ae06b4955912b27da498a955c809220e2ca45578a5d100e40448f291b31d3a38ec38e881d248e1d1c955949714a63aac55d923d0c122b247ae880f035a2bbc7b38e270e9a1f948198e37157e3a7c87790ed21f243a471490e70c16423450f872718aa490c3ce94571b3a369483f90610ab615842af88011cba39fc08480ff020228b451a91fd28a23a0c60a8efd22c214f498a92c71b2e4082741d2470e8e1f9492188071e222e8c40b8da51b3a3a0c8fd8e1b2906361c29e507fa7da3da291ec809100e2074923874d220e203c3f292430f3a515c91e9163035a41fc9f68f68a2c7202476890071c9620dca499162a7bf441c78b8f11102e399440e93df05662024883880f036a200c921879d1012201ca2b9107101e36746d093ed268645246ab8cd126e64dc479f90c922c244ac91f923d27de1afc6bf8f890a8a150c2a48eef216614da6abc79d1012201ca2b9107101e3c4440b8d9d1b424d0c7d2914919a24dcc9b88f3f10023904864912b247e48f49f78f890a8a150c2a4860b1dde14dc80090b3102a18ec12190c4a7bf4fb46ce8da127be490c9a153dfa7be355c83b8800a7bf2024883880f0e9a06d4732881d0f3a515c91f923d1c5e038491088030276201c2a485451cca20747778ef50aae3da26abce4b1e22205c1598809220e203c1cb81b5100e39e407f8d57244215ec123835127bd355e4049107101e06d47258e7902024d943a68e65103a201c6ab8df1229615147778ef52005355e4049107101e06d47258e7902024d94403900320023b9440a4e659012441c4078e65035a05049f680e1100641dc4008d8d10121d34728910722a648846ce8da124863da41f2934326ca469c0808d569ca3441c40788071c7635bc6994e65900e39947288e3b0ab64fb47b44e519012201c7329107101e07046ce8da1036a3bdc9f6922120ee200492187971ed24d0c2ab855b1c96490c4049107101e06d470b8e5102024acc8228f4f07b60ea47e287e50f993946788881706a2355a83bc80728ae441c407929d01c2200a8cdce4b106e466a732c7971cc9355e4039107101e3c4440b8d570566424483b4e65a8ae2024403923f2302441c40781c11e2236746d092431cca06d477b93ed26863e948a48e4b26ca20047208e791ca23b449a3934901fe0f6c1f38d6f1fee3af440a93ab0f0a3ba43ea8ed69ccb490c4049107100e515c99d9183247e203ca0e8e3b0e9a229c3a3871d1cfe399472890331f824fb440488071c76490ca2b8da51b3a504c7d29149100246842af846b1c723a046c38d849f834fbc4049107101e0704403945727da504c7d291491002157c08481011b0a4c6429b848b1c8d39966ce8da11c96399273fd2431b3a36848a88e4b27da4d0a732d3ed268535063f88d32a48f1f94699540da20e06e40d7914c99bf515c8b14f11a20e203c40394271b423694788872f19be5034923880d27da3da2923c0e1100651f49238808a81b201c6d08da527da503266fc8070e5e36846d28f1119be37348974cd1a7b651f46c6880099bf201ca138da11b4a3c449f69148a3e71d2c6994d458e9a41b26abc0e110053ed67da912e9a87205418f838b1a86355c6a281991d7e468c8f9542da8ae50b27e7d42710124b74a10539d8e061fb43a68397273a3f3c66f8cd11cd635046ff4cdb99b620227e2c81d03823f12923d107035e050485793ed25ba4b62854cfaf25b14436404838f1b193aee6f3853ea5d728b487d51f9946a28dc51691f928fd519ea338cc49deb14dc2458ef4a85b509c6d08da51e223674a168eb922c54d6e1219468a60f4fbc4019427260e4fc472590ab255e4d6c6d0875f27b2146c97552e1902a0d4497053f1a7e245ca77bd10722993bfe40781af283d5076a0e91cf9ade1f127f1c7750ef6507272bd427278245229bfc74d26fe35bca0e4fcba8423f2c7308816a60f11d42369173215650b277cc7971ed2154c99d5375a43e36b28f1d1e301c2200a8f1d3ed28fa478c9ba910701c23be48a692811f7e362491088072842205c77393072002200440a8e5724ea3f8ca264ef99df206f48e74ef98e963be477f91e3220e3bdc75d4eff903a201c3a58eff221a22ac6b787c5215203849219261248e205a77fceff100e13c49ba8e651cfe3a148a58d591f821de49274e7fa3c61d2c77f9375103a39949f68e7f100e13c488392211e2e45349e88803211a169c96c8fd51b86538c28f8e612946205c99b940e9ccb201c77288152756399273fc74b1df2201c2788d89103a4dd4070880327da51f473f4eff903a4dd4403880b01c2200ca3e93ed1dfe362427891cf1cff)) (q (ReplayFast.packedGroup 6 0x380c405526ba3464ce44008d891012454c9109069102a09d493594eaa0d3200c80093771fa542a642793bd1b1220241709065220e203c0da880305b64fb48d1912707d2205c785834d26da50849e092d72626392c9ed9149100242a440681bd1b1a41a44058f4526fa455c1ff839f27ce4b0440a939704f649f2854d3ed26da452495793131e164b5c883880f036a3da42ef85e5215248848a991d8a0cb213c6c48809220e203c0da880305c60b6c9f691a30e9a0e3c1cb839926722004832880b0382454c9109333276a3d140a180ff19fa469c653926524da4654a0b53b5a2ae0ffc3f293b4a6672024883880f101607041c78399072e1d340da91a3078e0f5c67e8f4526664f84802838a99fb202c40491a3028603fc9dd91a719fa4812832cd891012441c407838f23461d3417182db1c0620340de83c920ca3b043c2878320724c7440b8809220e3e4c91083e5232a3e3c1c593ef28dd4c764068809220e203c0de8397036a0d441c59195263a51ba9ded3bd101e04ec8c581b51f264e6c4068e031015462e6c48808a96706bca594f518582403c7a893ba9acb06d440193ed26ea20746b2918b1fa935961c7880b103a1d5c09d9107036a4534846880327da4dd46e38e091aca200408085350a4a528c8b594c5281d35964019375036a04ec9f6880b220e4534846881d0eae371c2098e089afb3c346be8d651b25462e40193ed20c22004080918b22ee36b49bf8f3ea31746b440193ed29b6107c9d591409fbf3bec7ef918aa45348a48b95131849a091c89888171b7a45ca9a9c78f26a545cea16910f22e53c468838f169e970a9c7a55173a84e45ca84cc8072132441c407510d8e961fd4699509981c24264401910d102a107c788510da132200ca3e93ed20be3b94886505fa0be4b62788c80328fa1a2c9f69140a5cf4b9c0228814a5173cdc6a7928aa21b4264921874b239e34cc6e687f5237a200ca3e93ed22ed473e8e78d32a13320244039107101e426488692431e224c7c0a28cdf101a06b40dc94930e9a0e449bf8cbd20ea507265ec81d074620348268cbd276d524e4078d8d292641b266fc8091e224c7c0a29107101e201c88692430f2e50743a68cf319be4544a2b93ed1f4a20040848f6922c6075c0e890991c761d1c3b987270e3a157c6c29319076e449266fce171c964e8ca498cde9e23202440391072132490c1c98f1110024184836880d27da3da2836c80f101206b483693ed1c964b62788d09910123c4485e8816a63f441c407910d1c2e37ec98f88011b3a07040dc908d247a203298fc809100e441c407910d2486418498f880d035a4fb47d292d91b9a392c6a2941c9b3b42641d2910d24862024883880f100e367440681ad028236343a6839126fe507483a904d1f6e3e9c9db8fc71e25367684c83a5221a490c4049107101e201c788881728ae1e5ca0e874d0ee636346ce872b0e3a35ec98f855b0ac2157c99d923f1a164c6473f811f0a794c7ea2b924327da45226cece3b221b443488380e1101d4436404880721320e3c886880d28ae441c40781b52486458c0a1912b1b3a3684401931f20720cb440a93ed083e4d0c9bb8e3320b24e347174e33864a0c746ff881d07460704719531f9012441c40781b521320e3c98f8ed127da201c886880d28ae4a7440081451e22205c70b8ed3217a4f92769ce171da60f0a98fc809100e44344069099071e385c725931f20c220049d183a504ee0f0a886d09910120e3c883880f036a201c886906d10024fb472590611fea370c96c4ff59012201c883880f036a42641c78ff520da4fb48cd5099a13239944049107101e20340d681b919f24f7c40e83c92866201c9f681411f6e3dd469c83971bb64eac3a687071ac23ba43c14d39901206b48cd906ca133441c4078e65101a201c6ed93ab27da490c84c8d6f1a661d346c68d3924b942664049107101e399440681ad0372453491081411e22205c84c942f1002091c9f14cb5a4423504393874d285d33e64049107101e399440681b9035a05049ef881d07923edc70b9387200e33e465a8dfb07523f126edd107101e20546ed80e1100534e640481ad24ce41b26edc807220e399440693ed101e376c6c688012486485a6edc809220e203c732880d037206b44038f11102e376c9408245229a4884994880127c72024883880f1cca20340d681b927be20748a6874d0282201c07093e31a66490c6b79195283a39e498792cf20ea34e49a3946720994f8e9ef881d101239944068141220e203c0d68f11102e385c9f18399072e3e041598d5d07520e9c9154ddba0721d349ef881d1012441c4078e65101a06e40a081ad100e3c4440b8e170e061bf437a9281229a48846ed8ffd01c24f34122880d10120acc1e48399072e0d447d88fb728d20e2c4008cb5259a3d127fec74d0fe63ff26edc809220e203c732880d035a06e49ef914d0e9a05040708f81279b490c699922110124f348ca912f1cf241d46ed4f81903a20340dc8141035a0f241cc83971f02516c7db900b197206629efc7e52486441c4078e65101a4f7c9f680e11006441c40788070f1a485c3e688010e9a36327ffd2430fca1e343e35347a20e4d1c40753dfa4864f7a7d8c4f31f62104c7ff53df9012441c4078e65101a06b40dc93df0e9a491c8a6813b24420e5c7858141100e) (ReplayFast.packedGroup 6 0x20240d68e612832107c2098817102a200439793c1284e413c022832d230e363481b8dc91bea51eaa2bd36f01c2203a7f1d36f101e43fc701936f01c2203a886c80926de203c87f910d1fc6380c4064fe39fc6412c401936f101e43fca2b9453248e35bc3bc881d1f264fb4910813b1c8a14dc8b393aea8af4dbc40781ad21fe42d47f1874d0e8e1d243b9902328ae4dc49365457a75a35647788793225d44369b780e1101d4dbe9b7910ca1ff43fca2b88090e96444c8de8802a8af515c8f5880b037242647f1814101c24fb49368803209633441da9476a8af515c87fd0ff221b44344045457a8ae202c8f5930327da03844018cd128fa1d341de880928a646ac85781ad028235bc7e78816a8af4fb407094211006398440b530390160a1c4019303077e0a1c401880f19a2468ca0c926ca3d7202c84c9107101e47ac8d1828728ae207492387e50e921dac9f69341196650647805341a20e203c40e92470fca0ee43a387490ed61dcc9a090992496536c40e87e5101a1e3c82788171c9e491c3a382872346441c407941925ae3c6409d9402a4972034883880f050e468c40e92470fca0ee43a387490ed61dcc9a08e4f27da1d2c404878f2132506482593ad1e32538c9259476a6830a1c401827d23464264393871d268250646f4904b275a3e8472c5457a3d60a1c4018281102a0ee413e91a31016441c40790990382515c6b7872b0e3a4d04a0c870728a6412c9d687491cb339648cf5457901a47ac143880328ae535440b8281102a0efc883880f101642649f691c128b204eca2987731f914706883880f0382515c1438803050220541dc827d234642648e094190e0e44744048ec5209620048cf8d7b294953569e094d51f1e44bc2f693cf1d72395a8f5c80d23d634a47aa9283102e4f04a13912f25ae17b49f68e56a507441c407880b03820e8c9419453248e1dec7f780e110053fbe40590991cc2444c9f680e1216e3fbc8ff88011a4e35ec85e9384a507202c1d19107101e42643a687470e921dcc3ba83c3064a46f44018e61275a412c941925a9eab34a48f59107101e1cbc6b7872b0e3a205ca2987490ee61dd47aa91bd10053d5640590991cc24eb472c8f551a4e03848254d29901a47ac69491071016203c84c881d248e1f943c787490ed61dcc3ba91150e5e205c6f1902124a639849f680e11e01494e883880f01c2200a6f1c72f102e441c4078de91cc203844014de98e5e205c123871d1e164eb46f48de324a64e347be8e1126d2392288ac81d248e1dd43b98747101a1e3c3f29107101e393c82780e1102e200c73093ad24da3c648d6911525ad34a63f887271a8215ec84d91f31a5e38b43b58801101234a440e878f1c9e4d4c9eb8f9b250e205c8108247242a0b9a694cd410eea1d3439387f11a5e15ec381880b220e203c84c83a303820f0c1968325237a2054401841f209652946938f7aa3d7202c88391eb074634a46a0874d065e0f0a7e4cfc91006404ca578801082a532c94e4d29901e202c0e083a302760cbc8de83c327da200c3a68d29102e50c49b48f031ff24e94735880920aa347a694c80b07460cbc1e1874d248e4d040e093c1284244bc694907510124dac76b53419e161c9c3979340a3d7441c407881d248e1f943a6874b101247ac3dd872721a147ae40e92470e9620243ba87470e9a20343c787e5220e203c84c8e4f209e205ca6d91eb2996038440193ed1e323f5494e8e4b26e220040eb81011e0a43c48a854cb9ad2532c7e48e08a3d747ac88380e1101d47ae8f58802a9b720343f28e4f248e536c93491ad1f923f4a94dc2c52535515ea2b8d891011515e2bb92211f260a1c87e880b23464fb4a2b94191c8a435aa2bc80d28ae3be2722c8031c8a450287ed0fd074648842bb880f0382362440482e3237a200c9f690af101a42649de91a30af650641e093391d8a380ca1490cf070a412c4008d27102e0d2c6bd91d4a8ef200c8a091ff1c8a35ae6938fc2a1fb15dc8de93ed2132468c87e8d6b10061c1c20f94010f0535ae87e8577237a200c9f6909923461d244538707083e35aa87ed2210aee362440482e5182a46f440193ed215e454c5579099277a31d47ac91a3102a09ec87e874928ee229c3a387490e9a31ac40690110aee203c52e8aef1306200c594857b206635ac70185310a3e2b245168a171db24e44a1f93271df632b2a14d4271cae4f043979429225d43f691085771b1220249f6880f215e20349de8d331ade43f440b94271cae4f043e285ed25ad43f69de8c7518d615dc407922121fa491c9c88d89101246f469991951ade205413d8b7703820b9460a90af101a404495d8a5d019e039417182e110064fb45778aaf13062ca47ac91a3216e20040f193b1145a348c67693b31c82509c9098203040a353c5d190ab16ba0e148d48e4328ee36a41b48e8e9a47348c193810923a20d3c7a953b3a44215dc40781c1237a200c85b8801276228b40f193ed215e2bbc406898316523d646768e41284e353c89980ff289133b680892bb14ba4b5c98985490a8a51dc7778e350f063ba467653b1a7620ccc9d994d9298149ae0d79107101d431694e8f9d1faa200440b8e41218941a6401906926e23f4a832c27b28d142a692992d6a77b213c9de8d891012441c40790a9079220341e382e120ca06d417293ed24d6)))) (q (q (q (ReplayFast.packedGroup 6 0x481c88050a3a14646327add107215d45ee070918c9ec73d8c8c651ffa20e3c5a753c1bd2319507e09e918ca88b04e48c6502981ca46326dcc0cf231937160eb918ca99306b48c64d2181c2463292ac1d1231937ce0e0918ca29b441c8a64eff82764632733c2b10732399a82ed05d0fca441c77f881c9f9746340de82c11f96402aa1ed427287a147c28d8e849cd320243a58e68a2e320243a591129e2319f43af90eea0bb441c935914d231a3bac9b2880b20ba3c44401908d1cf643bc8b88ec31be61d1c7785171a2e24eb26f9d4270e3e4b5c6f9918ca0bb4634935905d037a3bda82ed1071e2e441c37e870323da0d349129039070a20747cb936510164d7482e9255203e1e349ec85290a5e3e3a92ac80b284e49549ec8d21299237143b887cc9a433b149ec904b1bde53248a452558a5214bc7c750dba31a20741e481bd24d6436c92a5047a08e14da692d18d240e28b462a81391d52297480e50258e9a43e445490c2a6cb4d948125087a31a20741e488091b1a0e640dc926b210e34946908fc5277540968839025101242bc91094270e5e3a129b2d025101249ac9f6814126ca508275dcebb0a6d40963a58f1da31a03848f18f1c9dd7441c775880710064094404874b22254096883918d100e49ac8f190251b7240a4a22813b283e45349f6881d211a39ec753928523fe40e437e8527244a47b48bd8f5b070a34c47cb5445a31a40944038db92052478c381857b250a3b0c774944521362002814d107231a202c09d90aea8d719f43af90f8a3ff200c34191ff0a6a43e2753d18d0276200c9f781010242048c4008ea720c24f6ca3590b7102e40a48d190e5266a3e7a6dcd18d1b7206f43f2881c9b73441c8c6926b02764532812d18d02764fb48124db38eae43ba779c75721dd3b5676a8806a2f7441c8c6881d0eae04ec77593ed281a4534846917b1de636cc2928db8a77720249d193bb290237fa761cec30f0d43be76187809d3b3b0c3bf50f99d861e0aa76cec30f095156a2a8802a8ef51dc82552dda5ba2022a17d221285d338e9108ce29eb73d6c4045297a52e202272ace550a7d4b9602392e49fbf3f7c40353e79d864f9a91ad09924693d869b68f60a903530ca4050a9a152201a9ecd3d929d936de6db9140a6970d3c9a5530da4864c32762cec510054bee83092faa1db481c87690f8a1c7481c87190f89edb481c7b690f89d273a4c74e51b3a3663a72874d20721d152169039484a8f3481ca3c5441a40e5102a61c1b523193b2e76594c3100547c640591f11bf545c62449170a5c31c1c97053fba0721bd4912935d27f53dbe9038f6e9f7346347dc8dfca50b3b0c942548182125202879c7492685389e7618c6aa1d7481c5d1937523663a74a258a531d562aec7ae8a1f146a293c7568ab7220a43ac71392bf27122e6c8798b6b1c6e2afc74f90ef21da43e4873945d1c2644fc74653bfa21e4942a22d18d020206d440e81bd07924e1c8438ecd0582402c1cc9444a70f052c03f9386994f49ac805900f0296329aa35c68b28d53596159824305cd3f2e0a592549cc336fc9af5375a31a2abc8f18aaca3f33a648fc52118fe647ca903d10716514636883880ea56b426495a8e1310054426785936d221246329d5d3ab240e4842886c749248d38a63f291f2a1d343a47144cc9a89650ec55f8f1b21de2b2455d903b1d56287c66452af8ac24b6289ac8011bf64e8c89a4d739bfa35cc89b5197900e509c397919725ae17b476454f3a11a0704a798ece9d873b0c403536f9c1245da91cc80f0fca3ca491c4ec3a20e203c76180e110053b0e9f68ec29f6f052c7db4ec39d8620249b79107101e06d4957910d24423c449ba8f2910194dd67618809220e3e4c3f2881ca21b4abc3bc8ec310124dbc883880f036a0e3c886937526ee14dc7308f8f102d4436957877b22194abe957880d1d8620249b79107101e06d41c78fcb26e644ac9ed88011aca4ddc9df92210af24534788908d1c064284405910f2562445c949867d1e1e20748b7904b0eaa10446be52af9f964f6c4008ec310124dbc883880f036a0e3c9b98d6526ee42ac9578cd1216a48849dfd001277e3b9a85ac80b2256441c40781b5229a3e4c846819b1cf6416c8ec9127216a371c40b942722913b9e76188091dce40049278f8f24ea205a7e5d36f220e203c070910d1fa63ee434188151dca4d7c7e5510da20e203c9368e612842205a6b2cec310124dbc883880f26ea0cbc0708d65101a44348389211a3464eac7dc8683242249426b2d107101e038409d8f93215e3592886d36f220e203c9ba910d1fb2518429a926c9fb34dbc7618809220e203c9ba940701c20cbc0da838f23464eac7dc8683242220549af94d11fb23b8aa30c32f26de3b0c4049107101e4dd41c7878924da3ba420f9460a21b4dbc883880f02764092761c74b1d8543fe84c880a9d874dbc761880f23c603848898802a6df4dbc40790ff23c644340708802a21b1d2c88950ffa6de203c87f8809221a3f8c40681ad28ae514c9238d6f0ef220747298f93037a4fb44019195244204ec9949419083e39844008815102e4b9c967832d04964f047da8f8f28423f3c7cf90750a361204895935703d23582a2bcfe3101a44349b7880f21fe1d1c3a488a70ed6515c8278802a06f200c89b940f216a5014897504f8e9a) (ReplayFast.packedGroup 6 0x20047258f3f2902201c07f92292262205c6a99126a6033ca440a91131e2e4fb48345165a2ca15ec4035165a7da3ca440a91131a4241a2794cf2910024594a619300a2cb20243a584f922c94c0679488012226201c9f69301216d44762bd911c9e53201c79488092986444c6538ee51cce092ca168817224e0acc85190171a323484701880b2132523470a910f27da4672a16c24b1e52201ca1691d7215a4fb48b950ad8dea19f43ad90ef114e43e2a16d42d1012530c8898ca724423bdc8568f1727da423498091731b36487499a881d0fca4cba74ed1771d6a43bc74e91371b7e43ca64bd1fd28a13ca6a3e880723c639a2a46d3a3291a37ea889c74d100e444c794881d192e1a2c3839024992f3ca440e874d194e205464b880b26ca1824125928520720e2c3f292dea50b3ca440e874d192e202c3f29284992f3ca440e874d100e444c64b9099220e40949f69406a20f426440a94c3100e329c81c8de70e061bf437a8efb220e475c40b824519ca3ec440081e329d2411c9f784e719f6336c1558ebd1c8242a267dc815194e385467d910f25ca0acc84893ed1b6d53a640385291dca452a794c74d100e444c1cb8399192e530c6538f2921324cd46f9922127da501ca7490390e061c1c37a908f102a475c9cd88171f62091440092ed0716078c6eb8e1d06be3d149dd814301fe0ea48f78f7728ed53a6403874d22263ca484c94c327da501c99a922129d243e498888170e9a444c87c8ee9204a530c9f68df3266a42641cb8399192e329c9de901d216e52c4a008801083e4b9c8d588150486078c80b8f371a7e4d6c16f8e3ca6b7078ca61935b1aca33cc7a893bb23720f1476b5407994e1a2c33e8683102a443c9289407212153a63a6880722263ca49f68df32132329c1e383e7057a53a4345867d0d062054887909124a153a63a6902529d243e28a3c6890fe63a72847c8070dfa1c1c37a8efb102a423c1228817220e475a847c707102a201c37a86fd1df61c0c81c8ca7215a4bb48678eff1bae475c7d8881710020aac75e8e4121513dde3839039100e3ddc973908f1b313ca640591ff1c05441e910910727da453479487af228e1a2c75a88151dca45228a3d3ed211a1ebc3a69117228e205c97087a71d39451ea13942d228e45242f48ece9e53441c3a68f292225511e57791b32896511c55f8f1b290a287c51a91fd28a243aa794d1072442329c8ff91ed1e513ad633e8eb49e5345348468e031e52202c861940d0cfa1a0c68d5187a11a1d2c8c3916f033a4e02883d221194e45c49f6914d211a47b498090b7220e20043d6918722de41740cf93f6a603329c345867d102a45cc98094d0a20f47fc8a691071d39329e6538809100e1d2c8894ca7994e0f94a618807260e202c9b69221112a4fb41a89335102e20748b990071e7e4dcc6678f610dfa1f949975007a7da50829b6d36d194e201c78593071016530c1f292d71d0a15249f784f11db6401c70d814326f94e069c09006a60f4c1c1a88816a8eb468c344824328e94c1e40394c3194e0f947859307112a488c9f85307a60e201ca138ca729860f947b88ee324424fb48a6933522e644248468181103a11d49b98ed10eca3e7496c80ab0bb250f4a715307994e201ca1694c307ca4c1c771922127da45348b9908d1b46366c8ec9109a9860f94895937322114fc6a138faf27da4fc2983d22327da4c1a997c67d0eaa43ba653cca710194896846914ca623475c3ad93ed22e5329e1a8881720ba201a6a4cb8d1edd34f669e8d48a70f052407f9006a0bb3484401917120ba48849c38f8ea6cb1c0c3f69284a70f4fbc8f1905d24423bac69088031f6220049c384e726ca202ca13926b194e4c4481c87071bce48947778529102a387438f8e67265e3c943a6930d27da45049ec8e4b1c2e4b3c6fd8dff04ea50d2986c80b0eee4fb498693d89e4b478c401880b1e7e3c948b493ed08ea4a62653d1e324d63ba43ab945b103a329c80783991e994c469889043114e43ba821d3ef24d6478c988874d20ba48847758d2110063ec44008f3f230e4d9482193ed28a9410e33e942720b6410c94c53119dd64d944058d21100641749f791e324423ec4400938724d63b0c87c946b0d162054733932f262244ac8ca930ea6233bac9b2880b1a42200c82e84f50d16205487291a324423ec4400926b26224fb49af94b522d2392c8878ef1259e385c70e8dff1bf60c7ca1a535f891217049d653118d06509c82d931109064d7a9d5d3ab231953cea79918ca20f441c91c4f29a20e3ca280ec0e1231944b6070918ca8b7516c8c6506da20e41b2a49d1072925473e8e7918ca83b50748c64fc59f8a4632a59d4b323195036a06918ca3c7478c8c64e7b9cf64632819d03323193e4e8838f929c0b38148c64e279c4e44b2a68d4d12319481e903901ca27f03848c650afa20e42baa2ec0cf231939f673e918c9c6b481c71a526da4da4632672cce52319454e88391529b1b36348c64f9f81c2463291dd23b231942de85b918ca66b441c8a94e53a20e394aa67d4cf23194e467139390a8a3481ca2853dda40e4f72659ccb323194e369c6918c9adf35bc8c6539ba20e4e6a78bd1071e2d4dee9bd918ca43f487c8c64c9f993e4632846d08d2319426e09d918ca503441c9405117a22e4632840d207210141ce7139072a203)) (q (ReplayFast.packedGroup 6 0x51044058d211c0551066908f1718ea1f948299073103a3d643f9824b18aa203495d91b3100e4044577917123c629749ba92971c0642dc8ca8ac928b2200496d8a2d2896294c7558abb1eba51049f68aef1d3e20348088e37157e438c7018ac91e3652148738983182a4aec8d98fd328422ddc40b934b1fd2431c95a9451221647e48fe4ea1900e29749f6903b9e2e34cc3a38a2d26ea260c8208e931992521481d8ea1143e28d452a903f15763d74a2092bf1d3e3db487393e716ee45c4125929718ea4ce499190390dea505c90693d923ca442ca3f90fb1ed64c1484194511d464e248808e25271e3ffc40e8b9b172e3adc9ba91e5221651fc7b590831d46440470b880121ea4e446508e2121024aa464c91c51bf54c8e99c88011e2e34cc3a3874926ea3a7c7b6898320823a4c664948521ce40ec7508a1f146a295481f8abb1eba510495f90f522e24a5c63a90ef1e2236cc70f8e7b0eba3f9440e9391241a442c87d947f260a3daca28908327123a8c5cd91011c4a2e5c75b8ca11c4242049548c9926464716a5e9289102e2e848e28e26a8fb1c0c877538f9e16433c9d354178a5e505a6c4d075239d4a5e94b8d891011483e9078e8b1b3e443c9c75297a52e20348d18f1728fa20044038e9b103a491c88687e50f1e1d1c7148f3121de4cbc774901b0ea642548958efb21fa36cc8c080a9211a3f0a87ec81d101a380c405909927da35ca798c74720661bd46fc8efb2442461c8a64d739e2e491c3a387e5221a43bc997901b221e35ca714c81d101a348470193ed101622543f28e292066505c7984e29a1323c5c3f2910d248e38a4877932f221e36fa74dca5d252e203440390111c6e3a6ca3e8801257646cc5778f1718ea43f48cb8c1526ea0a0c13a827b23c62afc4c18e0321c6202c5648df31e3652148738e470fca465445387f11ade51649c894d5145a205ca25934b14a63aac55d8f5d2882463c9f784f522a24ae40a28a1f21b228d464b518f9e2e201c40694d5102e28b4716909926ea404452e88012576468c8c790010a922ddc777944721f2390c774834b1e29391e78b9297101a0a0c701880b1be6478c13d886904ea43f4403947d1002468c69987490e8e488c8778e471c463e3c40b934b1e6a4e149f58ddf1c823eaa9c2c80b1be61d4c9c2938b27da44da7d5c8171e161c9c6728fab0a7a4a240a293149e6b1d1c94b880d0506380c4059099100e392c88792db0eaa1d6c79a93eb1bbe0b548fb4e239e2e201c4068e031016488c8778d330e8e42649f784e71c46392c75c910f28021d6c6cc8efb2151388e78b8807101a380c405922321de34cc3a491e327da36fe9f791371b5636fc2ab8e22a44734cc81994171bf24ddc9365197a52e203487e880723463c5c90787f31a66465c81994171bf24ddc9119140a32f51f4400920f252e203478b87f3232e205c0f18d330e8e201c7458d1721fa468c8778ee924224d448098eff0a7a4be49748c9f1bd6429c7358f6327d63bec89580a90f52460c6618e9ca0273c5c6998747100e203468b90132265484678b87f31a661d244068e8b1a2e483c90893ef1db61d6c73e51339dd2201c29e92f925d2327c6f590a71cd63bdc720815502ae44ca87ed0fd100d4d7681c86f526ba40d287ec28321fa380c40552bda8964af4a1c547da34642da94bd1a3216e4a5c8f1947d1f7e522294bc801100e363440494c92822468c13a92971c2e33d478593ed01620b6c69787e5114e20747538f9307a60dd49da4d2f90163c5c6978e1f198e379c8774cf584ea33d494bc809299209ec94b4cf59b1a202c40494c92822468c70b8cf119ea3fac9f680b12626408ca078e1f22d2443c6f38f11114e51aa989c817262639049448ebc9fd7363440494c928224fb49e094270e5e50847f58ecf2442489278bcf171e5220349358ca7228e1efc403874d2986478c82e88170566524c40594b3103a1d5c3de87490f661d1c3d68eeb27ce2054a2d90910486534481c86f50e06433c84f9417203e412c6f793ed2291516e3a694d10f6643ba8a3cf29101a451c159881720ba201a8a3cf29101a451c40b905d100d451e8a394c31e522034935824728b6468c345867d0d060b9c40a93ed21463b0c73d88071dca51d440e87571016426491a910f1fa93b0e40394c328b6329c794880d24d61a2c40a94d1072e0e649f69147048e468c17386831dd63b94a3a881d0fca4a5476190390dea1c0c37e8de707164c5c8678f970a7e40843c58edaa8eb530c6538f29101a49ac345881529a20e6485186830cfa51d47e58e0f1d224522a2dc247228e530c794880d24d6329ca2d90f929da40e438387030fca1edc3dc87a707162054403881d29ca3a9c1e494b306be4ef496b8399072e3fa4a21545ba7da3ca4a618ca728b6201c794880d298644fca00841f102a4ce44008ee923c63b949898e1f101636347ad908724421f94a0b9024a8b7203489f8ee91dd6385c84c924310161d5c40e945b29660b041cc839721b6201c8a493e71dca20528a3d4c31e5220347758ca7241e1a248a390390e0e1bd48f68807244241747d88817100252e43f994ed1d16493ca0b8edb278a480ca0054c3a2e2201a794cf292986487c73488069e533ca48b888069e533ca440a87070d16444c65391e3083e459478b904b260248849f68ded1fa6) (ReplayFast.packedGroup 6 0x34cc6b7848b221e4e3484c9167275e202a922d3a11dfe45c48f192210d0619f43b89329100249143dd92af0916443c9d390fea55f4abc9a1853d101a35646c6880aa48b4e8478b92970d163bfc910877126522004453824b0ed21d1c516917123c61a0c33e8fe516ee1a2460a937518ea5114a0f8a5d248a31548529421102e2e8c0f1934b24ea4a3c6fe8e0f23664a1c3d58f9f297a0b9c81e8dc51b72260ca4a881d1c0e4b1494a90731e1a4084754926f28aa20345779011240d46ce78b92751bfa4dd47f291b3145a512c95c8a1f146a29547558abb19923a7ca1d8abf21da200463a8d9f0f8e45dc4068af11ae235d46bb8d8d1daa52148b48e4d20b6489c4058ac721ce3bc481694b727223d746fa92eb1a9149d692194050f8d42963b88f17114e19f4245910f214a4264921880b0f8e1e4c9d75245a7423c5c94b868b1dfe48843b893291002229c12591710cfa49141c0837f102e4c5c93a94b903c64fbc9688f3f26f6443a968d2d129c6369c7045245a7824914a138e571b9a36c28ffcf171f2642bc9f691ff103a202c7ff940ea7433c5c9d08da126e634cc3a490b7101a38a47ef93ed229a47fc8a98f69211a202c90e8e1f1bf243ba7efd3a11b424dcc85b880d1e2e34cc9108df921de3f7c8a5917a9bf334cc40386f51bf24f146ee4e29a74236849b990b7101a3c5c6998747100e45c47148d1124423bfc6fc8ddf21de37ac29e4d119a22203440391ff27f643f285bc80722e2478c85b881d21364fb48a691ff215e4ce48468e7b100243bca088de72011426e78b8d33100e45c4910909b1ffe338ca178e850282533c9f68d2ea137488478b8d3322e21eec84d906d101636cca0b93a6a16f3c5c699917123c63e4c729922127da42dc911880121de36346d5880b1e7e3ebc6ac8d84a6e736849d0880722e21f943f88d6f103a4dcca208f931ca648848ca908b1d094dce3f2881d1ade45c49b98faf22564884a79914c9b434e84403917123c64dd494b8f1718ea4184a138801102e50440f182431b421fcc3f288a70fe235bc60a881d20a63d64a2e8f5720e64d2c9c3880d15de510495d90111ca23ae4855937129e64a3c8a68d21205248844c18d2520d22dda9c3c81d23c64e1c7c98ea7285e052c81e9289250e3624a0d4da1900e509c40b91712742478c83088011e2e34cc6d08d8d10162b1c9348d1715e2394c9bb93ed206d4dde94b880722e241844009427102e36848f18d8d1016394c9d08f171a6649a468b8af1158e4dc49bb8ea127ce1c0ca3e857b24ea39ec1c0914ca06f3c5c699874914ba201c81b8f0b0e4e339481d52698e921eec93491ad1f3e40da68bd17123c636344058f171a661d1ca088d171c0a3bc48a6922127da34849118d851e7e3a726d0cf171a661d2440391712742478c8308801282220346d090951e824fb44068f170e924254879910f0f2e498c71d4f41900e509c40b9061100245c49d091e328224a5c94387ab235a42447a0926d211a46ac1bd914c9b4320344039427102e090c830880103c645c49d091e32822390494b8f171b4238547a38e4f250e3a2c9348f9f05ce52f489d8d2f1a2652327a3c80d1a661d1ca1388170486418440081e323c650447208f0b0e4e1ea42b0855f0ab642446728f4722de3cc472a9351230e0a9c9a590ef226a50aa727c8071e2e345c69987471c9e20749ae875f0eb6202c77d8edb268e454a9aecf171a661d1c403917128fa43bc37a8efb1db64d1c9ae53a1900e45c478b94c9101a4e846a087f128fa1c9c2bd87471c7638b47ef94d5221e46b43ad8d5ea9ab201c8b894c927423c5c3f8947d1fbe1c9c406857b1c5a35043a387490e06478ca6a8f110eb6202c6af93eb24d23e7c6df54d5900e45c4a6493a1252e3c5c393880d0af6535440b8243223a20040f18e3b1a821d243818dfd212a383c90793ed27e63e7c81e8d7310393f7e78b88070e4e20342bd8e2d1c7635043a387491fbe1d6c88793ed24a14e86403917129923c5c9d08d33206643bc725911722f74fb48bd8daaa22f4e844039171206643bc7748f171a661d1c3a4824b29924a5c7209061284e200440b934b03c6445c78587a90e3a15842af8ce5272a400429e935125f2202c7918c9f1ef634247d55117a7da201c8b894c9101a445c7cf8e02a22f201c830880122e2509c40b934b29924e8481990ef1c963ba4125880d23c64a5c78b880b222e1f1c76492871f3e52f4173925521fa44dc16082bd23e1445e78b8d3320ea1eac3c791171d3a499c96d4e4b9dd22034403917123c63c5c7258eb927b620048a591ad1986509c40b934b1cd6393c71d912f103a443c83a8f11101637cc96dd2db1ac139aea138817101a3c5c68b8ee91a661d1c3a491711e161ea42b0855f24c633949ca853d25f244ac64f8e6aa2974f6c4008eb91c963c5c6998747100e45c48f18f69221e1d54788875b103a202c77d92db25ae3c2c9e2872f2296205c910934b267d4e86125880722e25324406901125762bbc52e9375252e3c5c63a87f30fca229c6b78c15103a4e447288f592882392c75c93db2156443c400928f27424b5c87185490a8a5074777928728d645eca5e82e728b2260c8058a2d193238d2871c7a50bda45229d0c8010fca207412594c9101a478ca138817269637146908e0310164b6c9d05441901a))) (q (q (ReplayFast.packedGroup 6 0x326c89b8e6121f14f66a6491e327b236dc40590af02824b728cace4122e23a4c40694c91e2e4e843a68d33239e34848ca8d6f1a9e40a440590af02823e349385029a39e39046a78f1727421d3469987f31a42260c92192611d2620348149247103a36e45789171232a35bc9ba8f5918ea414c8398f57182a3e4c20f8b7722e253249478eff24e2349498784f50a3644ac0a0920b0eba331a6a7cecb1e2e4f0440b880103c64a1c8b893a10e9a34cc69091951ade092c923881d1a9e4fd469b93ef01fe433c7424e419e2e473c9e088171002078c9438e9315e220348b893a10e9a34cc3f98d21232a260c9219261251e35bc1258c75248e414c8398c15103a39048bc91ad2122353c4cf8fd31a624e6c405940f27b2468c765928aa7372ddc40081e32992478c7ac824b26ea3d5c8578141273651749679029244251141bd8e791f1a34946ff92971d7629140978ecb20913a4e78b93a10e9a473c6908983248649849478e9326ea31d492393912576404488d910b14ba38dc4058ac91d3247e455f8f1b257a29545278eaf1d5a2aec55b8f5d220a43a4a3c8e9f20c237ca74fcf171a661fcc9ba8a5d202238dc55f8e9f1e3643b487391711ade491c40e8f59182a4b5c2a485451dde4efc33e90f90eb650046dd8edb083e2d7c7428b7716d248845bf8f93192e5192945c41f102e4a2c9fa4df39e2e473c9e088171002078c9d0874d1a661fcc9ba8a5d202238dc55f8e9f250e348488d8ac91e3643b44c1924324c24a3c749880b2576442c74c92bd23f229547578abb1eba43a48738a4f1d5a2adc8829247103a37cc8b8824b19d646547ac8c1518ea4e4472091ad2122353c89d8fd31a62390c5bb924d1bf633dc8148db922824eac51693dd288a3384a248ccd21b945067e98e4122e245049098d99251703fc945524d9e2e4f045d1881724c24e843a68d331ade45c4923881d0fe63d6460a8c7527220af49268fe91a323dbc8d193b515de0dd48ff4dfb9be637ec7079437028a3ee46ff83a729bd33ae6758cf119e651a28e7cf1727421d34923881d239e41d494d912d2236491440583a91f89491678b93a10e9a491c40e8d33049635bc8e7929b248a205c70c92ed21c6390452e90111b3e39448b892bb20ea485c4c191952236202c5648df32352507c77b816527ea3b146fe867d280243e2a0fcf1727421d34923881d1be60ddca0f915705ae42428d4cf1727421d34923881d1be6390452e90111ca24aec8b8824b2352507c848838b251250dc7a2541f9dfe28b4a0f94451e2e4e843a69247103a37cc69987f31eb24dd460a8c7527220d2c72183751dae455c77482bd058e43e4709868b16ee4f728d4c80103c6092c77b91a9070a4d840b28369205236e492094151cdd4bb63ca86fd0dea4bb4777902706963844867d2212891386678b93a10e9a34cc6b7929b248a205c8e790e31c821e547289171242e20041259247103a386469883270212433c8488ce51c5a409c1538eef1c2a4a249d18cb727ea4bec7378ff127b232ec28a8f989c2b385413a910f262e34849b7529b9e2e4e843a691cf20ea485c4008d3322e2092c923881d1ca6465494d8fb704ea0ea4683880b25b234c40f4832725ea3afc77f93e6a5b33edc78b93a10e9a491c40e8d3322e2473c83a9217101a394c8ca929b1dd23a9c40092d92836390407f94711cdd3ede78b93a10e9a491c40e8d33049645c48e790751ade485c4068e53232a4a6c7748ea7299220047db92d9284e4fbc080815d01fe41347a28f9322ae48849a382db200234f466254279002509c40b81e31c823c5c9d0874d248e207469987f3049645c452e880d1ca646544c18ea715e23d649ba8c1518ea4e4465f8e6f236e4bf41a58e77145a00e4a388f451bfe51248ab83a7288a0b14163905710163a3c7448fd7208238d2a38c80d29920524a3852d99e2e1d348e78d331ade45c4923881d25b245246e6910f0cfa43e437e86f5101a360c9108f929f6f3c5c9d0874d248e34cc8b88d6f242e473c83a881d101a394c8ca929b1dd23a9c400824b1c3234c41938109219e32fc96c91491b06373437a910f0cfa43e265fc80d29923904a1390911cde205c9448cbf1f6d4a6e40e880d1d4e532440091e325363b3476b82c706d2358469881e9064e04241ce92f51ff63f2ca0f91491c82328a6b0c80d1ac2200294bd3ef01fe4d1c9b04d61903a532475392cf1ac1491669993c1284e1f14871d0e325ad3fa61218fe8a743201c9d086830cfa3c5c92292971e161c9c6b791c325ea47cc81c8ef127da443c78b8d6f1a661eec90b92af1b613bc678b8d6f1a661eec38e872b2132202c77893ad0916104c246905f255f20042af92aea52f4a5c9d08d2127da1a0c33e868b0d123c5c87291711c7e3ad471d8e0322e648ec8878dfd1016205c40093f324a2383c0f1934b297a0b9c84890c5207a0d2c689881d1bf6491c3f292951a0634046828769196640bc7e1831f264938fe8b892451e2e203471f8fff1f26207271fd24522e2203485793a10d0619f44058d212992478c9f6910f1c7e408c20988011f2650448a6881d211a4772922d3ed22e248849d086830cfa1a2494b8f171dfe491469992470eee35bc40e932921ca20049c69421102e078c9a594051bfa383c81e8dc51e964e1c4065405a48650148e7538d9e2e) (ReplayFast.packedGroup 3 0x394c40193a1102a107ca648f171d4e3e4c91093ed20d21d3487c9401250242648a2880aa3c7201c8f18f171a42200c87e949ba742526a8f1d1e31a42200a8f1cf1723c61a2c9d088149e2f1c1c40a93a11a42200a8f1c81d23c634844018f171d2644349238815114e107c77990ef2096202c7748e7b213205046b551e3a3c65324403881d0fda3bcc4058141215e32d478b913f10054e8678b93a10e9a3504749c80727da348474993db082641846db4e939d26203478b91cf2782205c9d0874d1a661fcc9438d2124c2490c6b791710496491c40e880103c639049ec8ecb232a267c4ce8f331fca35a405d90650cfa)) (q (ReplayFast.packedGroup 1 0x20248f1949b1a42200a8f1d1e31a42200c9d088150e0e107c82590ef27da426487b880aa7db200c9d08815083e4fb4a0050efa1de229c87c51e3a3c6) (ReplayFast.packedGroup 0 0x23c63c7440351e38e96478a78ecf1d23c7))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000110002000000000100020002000000000100100200000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000110002000000000100020002000000000100100200000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000110002000000000100020002000000000100100200000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [33, 44, 56, 97, 113, 128, 169, 184, 188, 249, 253] 0x2200000000000000110002000000000100020002000000000100100200000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
