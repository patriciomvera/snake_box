import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe3fa)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x10317b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b3364)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10a177) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeedd63aa)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x124818)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x720dc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10960b414)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2ec4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x113e2026a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11a804)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc33837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x1da1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x19e27c4788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x102169) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfadee25c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x13225c4a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c828)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c434831) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba15426845)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcbd9031e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf83ee)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf21d439855) (leaf 0x14585a))) (.fork (.fork (leaf 0x109147) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13683c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe95cb252)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e003fe)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x1d21e434865) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf8dea25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x143856))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21a433865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x1021e43a869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf0dda256)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x108a0f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd8daa248)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x16224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d418)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf63ea)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe3dc037e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x114e2226a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10ea1b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xed5d3254)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc658523e)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfbdf03de)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21a433849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf4de2258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1181ef)) (.fork (leaf 0xee1d439853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x10d613266)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x101153) (leaf 0x101dfc260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762744c)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x129822)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd0d9a244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff3fc)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21a432849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1021f43d83d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8d6a236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc78881)) (.fork (leaf 0x1021e43b869) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c416)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfe5f525e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xe35bf37c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11462126a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb4d62234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e861) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef3dc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84286))) (.fork (.fork (leaf 0x103145) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf3de0258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xe21b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121892)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x116e2626c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1a433827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb2d5e2ba)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1942682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd259d338)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x19e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12e82c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c440871)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x1021e434839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf1ddc256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1021c437851) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a228448889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x104147) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11562326a)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4346)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x11518f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x20220430841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13e2744d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1358ba)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf5de4258)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61d439833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15687c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe75c7250)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c678cb)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe7dc838e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1422741081d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1035ff260)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d21c434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x104a07) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61d439853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116a2b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb8569236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b875) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14224447889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xde1ac2582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x18622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f8ae)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1a433827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb4561234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfe1dc39867) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a824)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d239c54869)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee19c1b827)) (.fork (leaf 0x19e27c4780f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f871) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39863) (leaf 0x145683504))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11161b268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021c428831) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16626c49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10c611266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121812)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10c147) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1368bc)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb255d2b8)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c336)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x131832)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21a432849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d85f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf95eb25a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x1021e434859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf15db256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021c437869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xff5f725e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101147) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x114e22442)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xeddd4254)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x11218f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x20220438841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfc5f13e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x146685508))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12789e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239471865)) (.fork (leaf 0xf21a433829) (leaf 0x13b846))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf55e3258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1aa2744a815) (leaf 0x185703604))) (.fork (.fork (leaf 0x10815f) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xce595242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623c45883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x108153) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb155b2b4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1298a2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x15a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e00260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21a432829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61dc39833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb956b236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd85a9248)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x18624c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe3dc024e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114621440)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb5563234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33837) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d18f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506))) (.fork (.fork (leaf 0x107145) (leaf 0xe0dba372)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x5602c)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf45e1258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xf61dc3a873) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcd593242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11762726c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb355f2bc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1b42682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e27c4888f) (leaf 0x151872))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12e8ac)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x10d197) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110e1a268)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x1021e42c839) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf25dd256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1ed)) (.fork (leaf 0x1021c434851) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133836)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x19224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xffdf825e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21d439865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x107147) (leaf 0x128820)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x115623444)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee5d53a8)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x11718f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10960b264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11361f26a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x102a03) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12d82a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14685c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c728e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d867b08a789f3f3d8453b4f639ec629aa7abcf6314d13db652d8f6d1eae29327cecf6d14913e6e498863a9f3324c42e64f97926216527cac92d0b113e4e49782e89f2324bc1734f8f925e0b927c6c92b05a13e2e49780929f130b3439d89409f0f250c480874f10f53e1618684709f071ccc445875e9f0303c449a4f7f983a3cdc60f4f7d834624e27bdc07b00e13de60c286649eef0cec70483429eeb2a045418ec38b76022449f4f53960a3cd45834f4d96462c947a7c9390292052c49d863912853d76589898b16293d6659f8b411eab05e449c4f5196623cf45994f5f8bca02f449e4f7195e22bbc561898315893dae56c80dd15b53dce7b98aeb15b22b6c7b28f731ed23d6c5758f6b15362aac55d8f731eb63d9c5758f6b15da2b445698ac3158a2adc5548f7115313d964c08aae9ed72b6c56c8a9112f22a4a7b9cf731ed63d6c5568f69153e3d945478f6114fe3d7c7a88f551eb23d747a78f4d1bb637645074f4d9e9a28727a7cf4f14553d767ae8a349eb33d645214f559eaa294a7a8cf5114c53d7e7af8a709ed73d6c7b48f671ec23d8c55f8ac1155e2aac54d8a9d15222a4c5458a7914d63dac7ab8f53149629345238a3b1d8628e27b5ca5b14aa295c0738f6a9ee73d6c7b48f6715aa2b5c5618ac51ede2aec5558a9d1ee32a24540897315053dbe5628ac312fe2aba7b6cf6d146e3cc451c4f6d9ea628ea7b5c60112693d6e5508f3b15453da67b38f6515193d9e7b38f691eb63d5c7a98a5d14be295c5258a4d148e28ec7608a389ed33d8c5364f679ec229ea7b2cf651ec63d7c5374f659ec229f27b1ca651e72299a7b0ca731e6629d27afcf511eb629827a8cf551ea229427aacf591eaa29027accf5d1eb228ca7aecf5d1ebe37646eb8a0c9ebf3d3450d4f5d9e9e28a27adcf511eae293a7a8cf551ea228fa7aacf591eaa28c27accf591eb6375c6ea8a0a9eb73d3450c4f599e9e289a7abcf511ea628f27a8cf551ea228ba7aacf551eae37546e98a089eaf3d3450b4f559e9e28927a9cf51145a3d4c7aa8dd11b9e28127aacf4d14253d4e7a78a209ea33d447a98dd31ba2281a7a9cf4d14293d465118f4f925e287a7a6c92b14213d2e00489d300153d2600489d100153d1e00489cf00153d1600489cd00153d0e00489c100153d0600489af00153cfe0028963000d3cf60028961000d3cee002895f000d3ce6002895d000d3cde000895b00053cd6000895900053cce000895700053cc6000895500053cbe498892d129d3cb6497892b12993cae496893112953ca6495892f12913c9e005892900113c96005892700113c8e005892500113c86490800a9e3f24740054f1d917e002a78dc8bd00153c6645d800a9e2f20940054f158eba001a789c75b000d3c463ac80069e1f1d5c0034f0d8eaa001a785c72500053c2639180029e0f1c840014f058e3e000a781c71b00153c0632680069dff192c0034efd8c92001a77dc647000d3be632280069def190c0034ef58c82001a779c63f000d3bc630c80029ddf185c0014eed8c2a000a775c61300053ba630880029dcf183c0014ee58bae001a771c5d5000d3b862e980069dbf17440034edd8b66000a76dc5b100053b662d780029daf16b40034ed58b56001a769c5a9000d3b462d380069d9f16940034ecd8b46001a765c5a1000d3b262bf80029d8f15f40014ec58af6000a761c57900053b062bb80029d7f001c2ba80049d7b001c2b980049d77001c2b880049d73001c2b780049d6f001c2b680049d6b001c2b580049d67000c2b480009d63000c2b380009d5f000c2b280009d5b000c2b180009d57000c2b080009d53000c2af80009d4f00242ae800a9d4b00242ad800a9d4700242ac800a9d4300242ab800a9d3f00242aa800a9d3b00242a9800a9d37153c0044e998a9a002274bc54b00113a562a480089d2715140044e918a5e0022747c52d00113a3629580089d1714a40044e898a4e0022743c52500113a1629180089d0712cc0044e818962002273fc4af001139f625680089cf712ac0044e79878e002273bc3c5001139d61e180089ce70f040044e71877e0022737c307000939b618280049cd70c0c0024e6986020012733c2ff0009399617e80049cc70bec0024e6185f2001272fc2f70009397617a80049cb70ad40004e598566000272bc2b10001395615780009ca70ab40004e5185560002727c2a90001393615380009c970a940004e4985420022723c29f001139160af80049c8705740024e4182b6001271fc159000938f60ab80049c7705540024e3982a6001271bc151000938d60a780049c6705340024e31823e0002717c11d000138b608d80009c57029c0024e29814a0012713c0a30009389605080049c47027c0024e21813a001270fc09b0009387604c80049c37025c0024e1980de000270bc06d0001385603580009c2701a40004e1180ce0002707c0630009383603080049c17017c0024e0980ba0012703c05b0009381602c80049c07015c0024e0180aa00126ffc053000937f601580009bf700a40004df9804e00026fbc025000137d60028023000d37ce0028021000d37c6002801f000d37be002801d000d37b6002801b000d37ae0028019000d37a600080170005379e00080150005379600080130005378e000801100053786000800f0005377e000800d0005) (ReplayFast.packedGroup 6 0x44ac4a08d71115235ca8aec9371ae212446b9512b9ae2437c6b95061a0c236748918d9aa0c325048308d9d2256366a830d061128d3e866de8f491b7d3d666e28f4b1b8d3ea67d38abd1f5245447b48a9a9f4f3e9c7ac8f751f413d668a88a989eeb2a047ba8933010e2a0a8adcb3f22b62cfc7ac893d0caa2d028adc937168205c44a2515998761d4461e5157845624ea8aac9410796405a8a9cbc504ae2f1a8a8ca9120562a4a8a7caef15e218343058f2ea29b321c64d8c9d191a323c64089bd18f1452e49c81a31c6a069a8a4cf2f228f3cec79651459aa2110c6a951439e9e40ac359822aa283354421b8d52a27f1f1c49f513d9282216c4fa885ca27744e43699046a2731b5436c8ff0a26f0dc41b38f2ca26b24ec09f90f0a26723244a35131846a24ea897ce1b1c3a086a896ce2b1c4a086a7c2c94509323e12895c4fd2253448c4a0512789ce251a892c65f126d3d567aa86551279448e4728501128d44860e881d31e51446e1a18f771282101c1ff8e6d2235447e01c80d0a23b238441488d0a23738fc796511991c2250272fce5f1e59445e23b848112a144563a787d4a22725d410f5111847604b4110510f81a6036437c803d126d44367ee8f2d00720362885c503047e0872884c5fd0506034a883c051127144164a0847d07aa0ffa881c42d085e3cb2880c0b3016a3ca287fc3ed07d63ca287ec93f0e6e200c47090f4a1f724fc3e289f50f8d43e64a18e371c8a108287bcfcf067943d63e0893ea1e7215c4a04f158faa3c543e650f1847608ca877c22b046238dc876c23d1e5943ae37c86fd12660eb4874c085019d439e6a8888f1aa543963f987f51e5d438e10d896f043d438628482cf10a6100286fc47f128943764a2846f137611a286dc941085e04bc20250d9884a264420f50d79022206c4a950d581ee3cbc79f8fdca1a724ec26f84cf045543465e28247178d433e65987b119694336338866d12a5432e337867512a5432648089051286405449d50c78ece3caa830cd9b1b3a4184474893ea18b1fc43f58f2ea1872dec5c850c1978a09045e350a9928618dc85450bf8e561f1a85ec0f5126942ee4a283df0932426a85cc7c9127d42de1e99038a16b25141ef90b38936426a858c7d513b21f4a857c265127942b62248950a15724e48248991200542a64a189031fe6429e43f89f91105429649a829101ed3bfe49d89371de63bfc35e50a38ca24286311861aa13f251423389c508d542761e58940a137119c4a25099928624047f9887ea12f36147a28d869e2b3b8478a50959aa2354c44888931e5d411637c893d05164112849c93521230a5407b508f81ee24d2846c93512ee03c2815d02b0b9224d2845ccaf1989422668b8f431a3141f66d3907ca10f24d414880f0a10b26fc27450838d7e24ea840c4a905dd41fe2f1893ca0b7416c6d8507da0b636ba834d069127d41ee444888712a541e61e6906aa0ef13ac4d284e0a0eb22044a15073927a099c4d190349df70b3c39c89409df324dc32f8ef90cb941c683889369dff3bfc77d865a9de73bcc49b505f9202417a838cf011dfa196a837c6291e5d41b63a087d2a0d7251c28b9038a0d30e344da838ea0cf24e42519002a0c73d1483150659aa210c46a9506388ea10a424984b4a0c3366c2848d9ca0bf1d3c3e6505d8fda254a82dcdab1e8e36b282ad05512693bce7798ef50cb5416634c86971e55415e7f988c8a0ab276c30150539dca3cba828c6950d263caa827c7632065413640987d2a09724f40f49034a09306b449c50478f361e744a94f919f221d4c4a15045927a1c0c805504391ee23fc4a95041880626d42025039928e075481c4f159e2a3cba81fcbc504862f1a81ec147093606ba81dc73711c2215a7e9cfd3127d40e627d84e8a06f250c7f98f86a06b098c49e503390261ff2818c68f128d40be7a38530a05b04dc3178940a05702442e5893aa05324f4148826ca04f09b449e502587a60f647c38946a04713944a350219e8e0e84298501f8bc624ca7c5c93b0b963e2a80ec3cb08d9406e187830b1e5140667978ff10e821e5280bc94107fe101c71f842d1e59405649c814709363df27f1c3131fc53c3e3e68f0f0fa1404e0a3841aa023251c343900f91ce232a806c93b027608d2805c1cf04d940263a587cca00f1f4c4fd87d0a00b24043e65003834e24e2800c8df1156247a7ffcf4b116623f44914ffd8da23fc27fdc79313f21e527fcc8e711d60e227fbc8cd128d3fd6499808504ea034a7f9c835106e3caa7f8c79f0f323cba7f7c901128d3fb61ef851709c13fae407881512a53fa628c891312753f963ed8fe49fcf20143ff89529fa73f4c3e28fe58fbe3cba7f1c3111e513f8649d85171fbf023c1154fdd81f203ec7964fdb93561a7a7ecc735111621627ebc93b046a264c1184fd5811e241449d4fd3927e1f0478887c49fa30dd41b98f289f9f0d641af8f2c9f9b37346ee4f7f9efe30a27e5cf7f184d3f267bf8c249f8f3dfc6114fc59efe30827a8cf5116793f0e7a88b3a9f833d4459c4fbf9ea22cda7decf5116693d367a68b2e9f773d345964fb99e9a2caa7dbcf4d16513ed67a68b269ea73d4c5884fb39ea62c3a7d8cf5316193ebe7a98b0a9f5b3d4c5844fab9ee62c027d4cf5b15553e9e7ad8aa89f4b3d6c5534fa39eb62a927d0cf671511)) (q (ReplayFast.packedGroup 6 0x30627e4cfc91f82465c6044fc1a2c6305a7e3cfc71f82465c6034fc1a2c630527dfcfbf1f823ec458d8fb89f7f456c5a35151a2a23efc7db8faf163145468ad8b449f473e8c8a88f751f3e3d5c7ce9164a547161c01f8932a5430f944a183d9105e250294fcd7b231635f294ecd0119fe4a7467f83af1a014a76404893e9cbf3cdc1a18f771cbe0ada86ac5c7126a40ac2e090d4a53713ec28588cea533145c28c9115128543be877893aa52f3cd40ba814102414a5679b876b0e921c9a949cf3300f201c2948c8e3128223ac4739185080d444679980ab011e01c28bbc8e322ed444e11d812d2226444288cc2bd127e3e2415f91190f85428679a90a0a23b44744a350f1927604ec878528f9e6e0afc1e782b6a51b3cd40b9814302414a2e4808943120a241c809893aa04b0f2c81252899eb61c52943c93d04ea402a7c1cf3f1f054a164a388e31062232a7f6cfed128d45d68ba8944a50724d47058e0101ed4a064f187fca4ff24f4857899904d149f649b818b130e0632846d08d217941068208940a4f73cec054527989d2251a93bc4e1128d49d62758946a4e7106c4a152718d7a24ea937c6b9127549b635d893aa4d71adc49d4f419e821c72934c665126d499e1c4893ea4cb3cdc393526390b22502930c87d1285497e4428942a4bb21fc4a1525b9e8e245a92ccf3f0ebd495e43d8942a4ab220c4a152539e92151a928c0d31265493e3e3893ea49b1f0c49f4fff90363ffa7ccd02b1f313e6e7a78f9aa4973cdc15b52498f8a24fa923cf43104d49161ff8940a4873cd40905241870e24fa91fc38b127d48f61c6893ea4770e4449f52399e860f2291bc38f127d48d679e864ea4673ccc0385231819a24ca917c0d7126548b60678932a4570344499522981aa24ca913cf31005948960d48938a4473cfc1845221880e250290fc3fd128148762018940a43710044a05219880a250290bc41d128548562128942a427108c4a152118842250a907cf3d02c148367a284b4a417069449c5209831624da903cf3900c948160c38936a407063c49b520188de25128ffc469128947f62368944a3f711ac4a251f99e6a186a8fbc22f127547d6118893aa3e708b449d51f19e820a8a8f7c233127547b62388944a3d7216c4a051e990ba25028f3c661126d479632d8936a3c7198c49b51e18cba24da8efc85f128147767a4891ea3b723344a351d99e96248a8ebc8c9128d4756376893ca3a721544a051d191a2251a8e7c8cf128d47364658946a39703bc49a51c981da24d28e3c4e3128d470e134893ca38b09ac49e51698c0624d27b2cf4b0aa146a6219843912a13ec67d891a915f22bec5788aef1ee23d948d48af91ee22bbc5788afb0c0a24d456d8adf159245a47af8aae9ecb24cc080893515b22b7c56491691ec317cc55751a9a3523d8456d8ad91eca3d8456c91c52352470c8b48acb15623e8c8a88f751f3e3d5c8b28f9d148a25a452351c59ec22b648d48933158a2b248e191689ecb2b0c5648f6522d1470e0588aaea383073c146826ea37f33748628cdea37b062449b51bb862a0c5c79451b9928e240c3479132a36f19cc7f251b58e9e40128d9c93902ea05047be51b1927204ec0d89048a07740ec4a051af87ae3ca281ecf4b0a721542701ce0f1c0640f28d6c0f3126945968b28a589ec33d845715061a0c236828d5d0611b3d46a67b08ae49eeb3dd45425151a2a22a528d3c03b1c1e0cf28d2c21d131a08828d1c1311c8a087a8d0cc8d06c2323a8cfcbc50d922f1a8ceccdd0fc2337a8cdc33b1cca0cf28cccf3f1e59465e6018f5b180146565e98bd5178a2f1c5dc89ad1761464e64687a1191d464635a893aa31f24cc067897b019946364048803061a0cea8c5c8b5093a250a8c4c1470845461e1a18967067d38be7178e2d1ef94616164893ea30724ec1199157084638748815107a20e164c49a5181928a0f8c8bfc49b22e945f60d58938a2f73d6c3858939126a129c0278f7ca2f3050c49c51779282239c475893f05920ffa8bac46f1372119a8b9c9410592141c1ff51718fba1f644a9516f92820b142168402a2db16e42de916b9266035c4b380d29edb24ec11c82329f5724f40b6827304d53dbe251816908e53d6e7ad8f6f053624e27b7c70f12693d6e49e828f052624ec38989349ed324f413b82651ecf07c40f78f28a0ef41dc4a34f7382da42ba7d3d02d21c53ea61ce87e1127d3d4e4a083d308f60ffa7a6c41f128540b609a902d126d3d464a184230836398c3a88f929ebb24ec31a86c30d71459e8b38f5d1ea23d347d98b211ea63ea47d38f731ece3da47ad8b0115de2c0c5578f6f1f562abc5788aef15022a0c05f85fb12653eae5448a9d1f562abc5788aef15222a4c06d85ff12693eae5558a9915522af45688f6b15cd3e9e7d38ab71f563dc45664fa99f563dc47d48ad115d23dcc5814f5da2b62d2a8b3cb5f16ba459c5a68f5d169d459e7d98b1d1f763f0c7b1d15b16913ece7d98f631ec22ba48b38fa915a53d8e57f8f6115c62b6456d8afd15e226145774f61a2ce2b3c5668f6f22d33e9455951679f4a3e9c55c4fa59f4a459c8b48f611ec645947b651699eea2a1a8b3d151152d45968b2893514aa164c52b516594aa441c52b5163981e3d04608516198923cfc625515f98ae1dbc62c512b9a1a2064685515da2ba) (q (ReplayFast.packedGroup 6 0x33a29dcc07324654ede6748cf6a76b171479553b398564dec61653b182ee40d29d7c2e124953c4e3a087d51e261e5a9d6d3ad1fca1f42825c28d209539ee73d8950a75b27642e093909da7478476991e2a75734e49d4cd491ab54e9e7d48f2ca74b4bcc95c905b257a3f0c83e8fb0a74746a479653a18852254276bced11dae45a29cfc6c51e5d4e765d18bb8a73719cc8f25345a68a25129ccc94509364e1a9cbce6f21b14e562db87caa7271b142e0926ca7233f9479787410fa94e3e4a2816d128a11f486e538d928e07749c5c4ff238d4e2623e8f6ea70b4e144a25387928a05dc84d538582ee128c84d51298a1644a29c1cf4f24ad4e063d387a512a54dfe4a08483126e18b445491e8a6fb462c8fd537b9f120b2c49f5379a316128c3c753778e624a529bac483007a0cea9b9d1f7131e47d29b8c63524e142ce0b490b2a6df046408b8950a6db24dc241813326da05bc8de536d926e120c09982bf26d246f29b5d34512714da60b58f28a6cf1ca439e9264a14f429c4a15365851609ba9b1d0b512714d8632986511e554d7e1e883cf1e514d76093935b8286490a9acc12702c6490a9abc65121414d56415882d1e554d4e3969264a6a3420c4f4926ca68f20ac9a35123a24613e48e74e0b9c0e382c914534f9e52448494b534d91162234797534ba5420f2c1ef894111c64732761cec312654d2649b81b5007649f29a3c72f25294d168ff899b23d946be1ea91aea1d324cc13e90e8a6870a1c14b8950a6830af4925533f928e13fc0f19126a67b24fc27f807d24cd4cee0f681eb1e514ce6499827d00f248b299bc2c124954cd615f8f2902520f740f593338282490a998c3e907ce3ca2997c937091a04cc902899523794cb60d881b51e594cae0429266a6530a2c13b816504dd436686c8942a247448c2848940a64f24dc13e812723794c96019817b244d4c8e41888331e554c86418931f8e8e499298ec809075e24fa800c8091006201c4998483007a0cf27a4c80b1e921c04800531b926648bc4b8922aa63311ec18691fca62f02049284f9d9aaa3e7298acd331a893dd66938d031ee94c4e6708cf2a62332e4669530f99723332986cc93194d4c2e8af8c7ca61331a463e516198d2320a8b1d16322c14c1e5e58be0a54f2f2c5f352afa54a2ed27e2cb9f17693f065cf8bba9f5b3eb45c8515ba2b62db27e3cb5316d94ace8ad8b66a56f2d4c5b352b5a56a4adc67152b5a5624ad466752b1a5624acc65d52b1a32e4ac46545197a2b2465c64a5159a2be456463f515fa2be3f1c7e08fc51865457e8af8c6a9f8f4ab47e392af17f14ab695592ad17c54aae95492ab17994aa695292a9176d4a9695292a717414a967d692a517253eb67da8fad16f93ed68ad8fb516d13dee7998de51fa23dea8adcfbd22b62d5280dcde11bbe3cc4025901b00594c1641083b8a2930dc43d187a906ce4522854ceaf1d5642a2851cf3510661a5c85153038e32167a980c8230b394bfe48a863ca5fb246c2cc52fb923219e297cc919115d4bde14e8094a5eb0ef4178506189520b5a7d0c54305d9457629f84509f4b14fc1694fb39f663e928a8cfb315be45448ae8af69f7b3ecc7de8fa115c1425e84b9060a5774aec83052bfa12e4afa979d2bb257d4bc66a78d60a5df35346b052ed9a9e357a975cd4d1abd4ba66968d3ea5cf34b469e52e599f63d5a971ccdb19dd4b8666c8ceea5bf336c67652dd99b233b296dccaf198d4b666588cc4a5af322464f52d59916327a969cc8b19414b467d78c749eff2fb47bf52cf97de3dfa966cbc317ad4b2e5e08bd6a5932f0c5ec52c797322eaa8b3d16717114b168b38b869f4b2b7c7de4fb39f663e9455a4fb395622b2a7e6cdb51f993ec66d98fcc9f7736d46dc4fc39b6636e2961d2c316e13d8e9618b6ea2cf4b0c8b38b729f7f3efc5ab52c3a5863d8c7e18fbb1f623ecc58f52c39f7e2d6a960cfbf16b13f366db8fcca0b736a482d50619b32418295fcd9720c146ae6ca91aaa57b364c8d550979ade425a95dcd6d212d45966b59164a57335a48b24f9d9ace3e72895cd651f393d5e6848f569f3f341c7cf50899a0a42248958d10a113422468e52b799964ad665b92b3994a4ac6648919798f645668af8c669f5f30e47d74fb7986e3eda7dccc351f7145866188fc0a2bf3f148af9161185e456461f5161a2c231328afd15f18b53dfe5ff8f7e9f972ff47e54fc997f63f228b1cbf71f8d3f169578fc522c62fd48cb8c04a2c7458c60952af97be4ab65e492ab97664aa65ce92a7971e4a965bc8fad96ca3ed68ad8b509f7b2bd48a8515ba2ba456c7de8fb5162e2bcc7d6515ba2b62d0a8aecadd1f432ac45634fa3948e3e8a7acca451f453f367e68f591f42370a7accf591b953f367e6915d1f4237028aecf591b91425e84b8d8322ba35e284bd0971b1945968b28d8122ba35da8b2d0971b153e767ce8d7f22ba35d27ced0971b113d5e7ab912b1a293d5e8448d209f3f3e7c8958d129f3f422468f4f759eea44ac6874f75a112346a7d7cfaf1eea45646234f75a2c231527d7d15f18c53ede7db8faf22b231127d7d16118a53ede8af8c609f733ee47db915918853ede8b08c509f73457c62f4fc19f823ee48ac8c409f7345846274fc1a2be31727bfcf7f1f82465c6064fc1a2c6306a7e5cfcb1f82465c6054fc1a2c6) (ReplayFast.packedGroup 6 0x49ca6cc27d0431535e1d69374a9ab04ac92254d3a6f6446ca68d37b0e5e499aa67c76726a553364998039075a48a2a65c74d24e54f3e7338e6f2441528e1d694a2a98f24e40ba91fca85f3d548fe4e47a96614ec2998537097e134c26c84d708b2391c9218483126e24f409185e30bf217bc2fb85f5126a50bc49e85ef126a178c49985f901fa09ec8b5542f9e6a24cc816812b128222a4a1783ad298e499c1cd832f279d53061d692669c8f38b472394c108f62502723c21b04323a447239117073252d449c8143128644564099114a9931d2c3a69214a98f24cc23b9117075a526c1ca9229298b00e47964e0b8bc617e470554c38bc617e4924922ea98338b4471893d0d0a52d446988291286050c49c54bf808652f614a8f7ca97717bc49a54b5920a2404a5a54b9905252de48088d2a493178c2f79249126552d64a19487127552ce29d94b3010a24caa59c5e3127952c60918139248552be05885f3126952b648088d2a95731e464b8c992326319498454a9928e4f448e754a79206475aa52cb7516ee072c0e68f2c9ff3238c7fc82c91281528e164847b067552868de8e3b2411527e10c8e3d043952761618342a93703f407f8950a93339bc7965497926e11ec4a0862d1152478299fc94108f645ca82bc9471206415aa4ac947292a0fb499f90fea92b251c27f927924ea07847e8533f9fa24cfaa49c20f04124912a48cfb31f7a507c56c548f867226e41a04f7589fe499a9fed31d10421ff294fcd5b25724af2a18cf3d1e5d4e8e4a19273242a38d49d14efb9df650c493253a5a74a4a7c9fe53a592824a7c6a592f128a64e929e9d29f27a54b9694f93a4a5774a7c95d529da53a4b927accf59253a3dd27ced29f1f3944ae94f912aa1134a7484452c19f464b028b1d3b322c5457e7d193b32856457c6414fb9a7663ee2955cfa328564aac5f34fb7a7663eda968d3b325a13d8e7d18f629f7f3e8c7df515ba8563e8c8ad52c39f464b0a958d42b27663e8c9588ccca2b33e8c9d9942b22b14c2ea158fa327664c2a957cfa328564aba954cfa328564aa28cbd42b1f464ecc8cb8ca6a56750ac7d192b2a55b3e8ca1592aca91b50ac7d192ab17c13eb67d1942b1f593ed67d1942b1f693ef67d1942b1f793ece7d1942b1f654a967d1942b254a2eea963d2c5258d4bce94f92f2a12f4a7c84b52bfa53e4afa8b2d29f22c94ae694f92b8a5d33d6497452e79eb24b9a7cfd29d1f3d3d5e94e8cfd1ead522e7ac8d28a9133d646954efb9f123bec49f5487828a490aa42c93d051a4a1aa41c2c7243552064a1947f828e47baa3ec17f03023ca2a3dd1fd133a47b2a3cd0c117a551de36d86d71e5d51d645a909aa8e748a44b29250a7bb1d249ee54718936050c7be546f920650164709404a8db24dc93489e5224951ae905899b20914cbe49b803d04fa4cba8a4cc8d2292323aa34c945094605ec84d5467806648b2a0cc807283151965e28255178d518e17187d4a8c30d7c01c8340a8bf24fc0428507248151764a3868f120a475aa2dc5c10f9d516649e827524fd515e578860515dd50be991942f1e55515649e817705164712a29cd5b1aba439c6a18d46a8a33544a118d52a89f24f414680af23855136a158fa316c63eb2a25c93d04ee05b48135449a88a0cf2a23c27d245951161ad835d12a1510e499922b12de48a2a20c945090605a48fe50e9926600f41d690e8a87f24e4145943d828e45f29f0c50727c150ee1459026a8732dd49f6866f126d50de94f8d4b27f64bc495f92b9286b416c95e907d285150ce93589ed232141ee4a190a70e9e41ec4599256a8631d843b28f2aa2cf223c2208942a84f1be40428932a85f2504470872f21e54b167d192c5285e2d84a16942722cd50be7b19166a85b4fb45a64f59928a348c9508d249f472c4c8168b14a53f4a7c4a2542ba8563e8c9518f58a85724dc7ac80411f4550a66dd8fcca84f3efc9615425893249caa11c89f113a3cbaa10c3a707622542a0fcaf102022bbaa0ec5e90bda3caa9c9d39312753c36025941a9e233c4478687d4a83700c491354198b7243d2a0bc49b08e5505649e8177052241caa09d0df1281504616f924aa81f00d4913540d9cde0e8c7965055926a171c82a540b928a05b4a04c47d23fd501e1488934a80b20a48ed4ee188ea25429d8c93d05164ec2789c7cd1e261f547708f2ea80739cc9d05401920a4ffe2e387cca7fb352c97893a527f7356c6ae90651a82351a9f0c08527c14fe66a38d56a7ef2dd40e38b76a7eb2f143668bc6a2a32d8c95b4f718a0a494a7d9cfb31ee245429f9cc6d19014fc65ba866b16ed4fbe6a8889f1aa538169288e0524594fb65ba81b916ed3d364a18f4d136e484a9f5c9370c4e19ac8f153e99a6a351a9f3d02b25254f967e18fb0a7c72e6c5d153e182660862924c0fb12693b8e5e286cf178d439666e90e519bd3b967728ee324914f7e09992189def49b477b9190a7bb1cac93253db83ca079c79453d983b2076c79453d7811a49ea9eac04324154f4e4a18d4320ca4bac6a48d5b27494f46480851d12854f3e7ee9228a74310ac9d053cd8faa3b843e653cb8c624f2630e91f8a77b1b049de537192761b0c9b853c795e22bbc08781151e594f168fc8f2aa77f4efc49a53c3838a48329e0cf55126d4efe14891c8a77b1b1c4a953bb99aa)))) (q (q (ReplayFast.packedGroup 6 0x5042abbc941091210a49105575920a1f42ab9c62523f155c64a1888b0e8a49728eec8f323b955be90d9221205a437c8f0556d91ce19fca72556ba45225f4918556987b60f747944f5f817202ec79454afa95e3d7c4995567926a46b44b590bcaacb4a74973541b815a059ca0d5563a1ce250aab0d5472a922542aa5d54b233a24faaafc935235a25b48474e1b9c36387410e555d926601fc8b5555b8ed61db4aa75303a60622e2844cce52917522c67a9088a6e737cc6f5893b21da02349b95559912e354a865cb7521962ddaaabcb7503922dda843c935009e421aaaad3731275554e7128e2b043938867108e27043955466f98deb12760a3487751b796ea2ddc9f891b6aa9f1a343458f2a9e033c04797554d9be637c46f590ed27ad552e66e83a319bd514e6f98df115e22bbc9e381031266515c49a5429928234bc69a8d4b25e24bcc82d942920fa4af4a2992b8a76f33549db8f9eaa9332341b78c8e9d333a6474b91acaa8f323c1b58c8caa8b32344de8c8ea6274c4c7ac5543a7e24522aa0c90d1285431e3b490c6aa7f510449c5501927205dca80553d927a27748ea553b8202182c4995539928610bc09f8f4ca8e751cc4995537a742043408991029cd739ac79655358432388c10f553399ba503466f553192762ebc8cf952f97722f3aa48c933158a5242a96d2b9275752249d5529f9a924a7aa95c9df206554a601b81b50321549e4ef87fca833239ca0c503f920a24ea868d0d1207e25429ebcfdd27ad43b611d90eca9f75114a7d5525926600f413e9230aa4724cc0578ff4a2f749cc7319212a2f345e48bd552186e60af41859410aa2b06046ef831300665452a8fc033067554764a08507058e4552a8dc0fd01fe46a47ee4ee188f23b828cacbd5232a2ebc5dc5519a38a25f481a551792024472a8acf292202489a9fad3f51dc63cbaa89c43d12a154460938190aa1f2f741308bdaa15b35446a99145215951de5e29477178d414e49b827724113bde77b926d20a61f3aa5bcff3296d54363f0902ea1ef11ec87b4e099c123834918550b815602b479454c78862112c4a18f2d1122531aa84c3a912a139ee4738e7aa34f466c8d38f2caa0f33a46ad8cf71a923e7ca82d4891a71540e49b816b1c8d54062518f7ca9ff1bdc45191dca9fb021487e54fb88ee445ca4d83a9076a48e2a7cc9b1247953de2519318a9eb250c24d9272a9e7250c24d9212a9e310fc4478942a9df17dc2fa8f2aa9db24fc16394d2a39747244bd91caa9d740ac3e6535b82ea4d6a71bd31d100648f2a74c5f7127952cea59853b29d214ec49e85f71c6d53a649e85f70bea4c8c09589409c6f38dc0ba89389c6f52cc29d84d309b238dc2fa893c9c6f3fcc71b89429f13204c3e654b389ae52cc29d893d1e6a17dc2fa8f2b097e3e249ee54e78d1e539648288d2a7bb1dac3a392649f1317dc79a85f51e56178c499937b29a61cbc4a0812b1f11534e49f923b12e248fa73dc93f075a021491e5263a4c62502782c04521193a464a088e11052498a761c0871d85391e49b84831c8d4f3ea118f391e5939d634288e711a552fea5f8938a4c7498c4f291dea96b1a3c48188d29c6f45e49214e47807a46f287bc30d21ed52cea59893f1e6a14ec49e84bf0bee17d47958e471fe638da7c4cf891ea538c6091823b21c538de9a3929512823e240958f52a49f011485e4e479c8e14eca5984d3099213644a1893d0bee3cd42fa8f2b127e493c99188e11c6e38b4718814512761a3ca5a88d2a49f250c92781431271493e4a0812b248605d449c4e37927e1cbc3f094cb1c6e1fe493250bf828649ca77dc0392885391e29d893d0bc624cca5985330a6e12fc26984d908c2117c2298e47010e3bec2fb8f350bea3cac49f872f11c21f849264efb92823bec2f18933010e17dc79a85f51e5624fc7f990bf0fc224fa85fd0bf249e4c743fc911b1f121d2c9324efb928604ac77d4e47927a17dc79a85f51e5624fc72388030fc239d471b93ce9c8f24f42f189331c8e39d2927c941249e4dec0959244a17f24fc40190be9df7490c2069218a98f3ce47974e37927e1cbc47090b89ceb17dc79a85f51e5617bc49a85e3126617e449f87e11cea3cd4795893f1c6e239ca638941024a3bec9214e759e5a3f7401c916b245239d4748931d0bee17d4795893f11ce42e478290329d2309ec74888e1298d3a464a0812b043648647488e7aa98f24fc39790b90ff24c82723ce671cd6461aa59cf350a7624f42998537097e134c26b94b31c8e531c230845f0bc617dc2fa89331e56534c49e85f70bea17bc9ee8934a9a70eb4a6994e30ed64c82a71c9410592446aa6fc74b24c93bee71c9218a7bb3cd479587671272125424d89430e923fcca7093dd1df6488493392451cde3a3473a8e2d1c7e254479681c11272010c1449048a95b238c46954c79c8e52cc29d84bf09a6132426c84d7298e1194a5654c18bc617e492494cca95b531c3b78f35127a52b4716812b29822502a56c93d248652d4a56868f12764a5c49c54ad8ede3d3c79a893d0bee17d479589390286250c7f9874b295a4994a6f925ca9c320c4a6754c18bc617dc2fa89331e564c8ca6592650e624c8c932872f2981532e3a594caa3ef24ec8f7897723ed537e4228941059e4912a6ec939244a25ac8be4e378246490c71b821aa9b7) (q (ReplayFast.packedGroup 6 0x13ec9ef56619ec224d456d941f1f69597e24291faacbb499479554af82564a5aa48d0ed22613ef67b08fbd29213d865578f61295e24d2b0dcba51772586ab2dd5ad190954b6abf952ca7bf250423e93deacb31a043418f2aa8af3f3c12594449f7b3ef47d9945715b5595e8d7947aacab24fc40190b8aca7120c8fd565182ee4d9292ad07513f64952b27cee123d93dce49e8273127a07747b95419a6f60b24a0c516f92820b148b7898d244159364a08f2d058e405a89bcc8d226e323ab25cfc9179e2f92a18cc8d2862323ab24c6cb2469591e7208f2c9f97522c69a500b927a09cc8054e279c4e3cb2a0cd419127d48ee9338e2524753f26aec8fc89eff57649668bbf1efe2f4c9688be925ae3f2c84595ad25ba3214ab28c9b25d632b4ae192e4a2c757648b15645abb23f2a967d5d9259d590eaec8f7ea2b357648ac530babb24c2a8cbd5d9232d5906482867f23ad58fe89491d0ac7b11ec4a2563ba35e11ec23956399a82250c7d78d49274a4bc469a92e51a62439c6ad5637927a14ec9d85635928a0f7c8fe5633928a0f2c23e91fcac6308a41138f7cac5f051c213562d8c6e3d3ca7a8938a75709cc9b2509f8946427a96ccc6d190e45349698cad25b2330496e8cd52aca33a4975957f27564b92807d00f128d58ae4a08131085e48629f1cbd3232a467c9f14e859d0e3a1490c56298a0e0862b13d4f122ce3cb2950d2a112895896242847b2279588e4a2848302da47fa9d8c93d28aa25f49d8562196ea19cc5bb561f8e821f6c858561d991a1ea4647561ba1822f3ab0ccd2f1a69585e242847b23a54f3e8b393ce9e033b4c78091e29dbf1f7c76f87d2ac2b13dc92956139286495c4ff9260ac23200c3b187fcac1f35042078d42a98f35446a98893298d583647094b8ac1749a44ea91e29cb3396449c5609881a47dab03c6f10df6254ab02d31d10064dd2b01cf3f1e5d4f3ea7893ceac033884aae55ff9286509424c95fd9c72485278ac0c701920cea7e9c5b71fa557d64a08f5308f657ee71f92209cb74164a5c554d80fe5532a12d4251285428641990a0aaa30234aa84e59928a133c26b8373127e395472c8e5b1e6e57ec26b8e5b1cb2133c26f8373127e395479b95f4abf757ec49d84d7268a251478a84d7268a2514414847b12813c5678a88e108f6250278acf15296a24f2afdc94329ea4e648598f4f127a24dcafd90a329dd57ee26b8945268a11ec4a04f15920a25149cc93872316204c3a791b51f0e497c2e286370c6a3c54795876d0b1a4de2afcc943028e53d2afad345128a569c9d894ef0bea17dc82c847b0906250449b88e1214652dcafa55f7847e08e44a855f59e9e53d2af9c08d2abd57c67a793c4abdf56948ea55ed927608ec09f91f6abd71a1c3448f2aabd324cc13a95e4abcf0edca2255e5926603e4aae550987665422af1d5df23f1578631b91f8abbb57744a155df9e9e18dc49c8943094e49caaeec4a72025576e49c828b02ee4052aeccbf32b4a2fc2961d2c316c62daaa63cd51298e354a9e2d3232789575e8e995d593fe43caae9d12911c248f2777c6070c123cba76ecedd1dde3caaa43c1d107c6521aae8ce5d1cc248daae7ce6f1cd248da71bc803263a38dc7339266ab9b0b6c92550139286145c809538b928e3f449c54f0d82de3c32ae5c933075a00f48c74f7baa163dea85bd0b7128d57262f385eb1e55571e0db81b312a1571679690ed0106386e71095531c3649eaae1ccc11ab633546a48ce92afe5412ae0cb4f1f8e24dc5bf8b8127da2d8495b55bf9a8221e46a1504ba09624f2adec72b24c94d960e79364ab77522cadcd19d19c956de49e8275220242ba82ec7e520b942764a188e1213956d60428218ab673f9479787450fa956c65e28251178d4ba64709488a59323bc92d52cda59a4b245e28bc7177a2ec44d68bae9f7309d40ee826ea913251c8e689f323a150ee49e817728754a36095928ca893445ca24556faade25028c1d18312854a7694e94889eaf3d5ca4452e79eae4b9a7e4cfc91f713d8e7b18b82a5874b0c5c25489a9124ba27d7d4891a753ede7db93b31f5e31daad7cfb718e556b67db8c709f3f33e47cf4f79a5463de2ad5d4af0bba24d2ad4c9130a3a24eaad3d4af0be624d2ad2c27f126e0a0c3818932ab4752bc2f88934a823379ca0853d79be64f5aad0c93301f6542c914559f928e077ca5354f7a9ee2512acec93f0a0e4caa73dd1291cf552a628b94a8a92f120ca4b5513928e1a149425481920a24ec48093d129013c360568f0ca8e305d4a385405a80a251aa37d46f128d4dde4159376a6c73d549b150b3a16625129bfc47b26fd4dae9b58944a6bb058c9ae5319a6322512992c313264946264a1851723113f667ec89409ef7377c7bd541b8092506aa90c3e72a4150c63d191370f5250c28a0cd511aa64504a8954c7889a531aa8cd51912794d6e1f1935aa8d751ac49c547ba8f62512acdc6810c4219448fc4f8da6f63e32a1cd43916ed3f1e9608fc6a62f4c5c49951ad926a02348d65433a86624eaaccc90123a1565e47391ceab2b24148e7559387c256461f18f28ab1f1a148e6558d928e14ec8e3558ba1fe492aac4c8e1128d561e3a78942ab0b0f7c4a15583928a3f8cac0c47b23fd55fe67b8f9eaafb3cac78387d4aaf7123c9295579926600cc9145411a662) (ReplayFast.packedGroup 6 0x4c1a92cc7450e6a496294fc28923e141f683e8d43253d5706ae096b8aef73264b5e57799eb64752b5fd5052d7d5dde07f8941079a4f4c80b5775aec62f3abb9cadb1f655dc61b48f2caedf2bc40828aeeaedb3f3c8c3576b928248844c4921aaed31ffc40887fca94b5294baa5767852209babb2c0811e595be657781072df15d8e8cf8bb0aeab5d548b151479aa2354c84a844d0896451abb0cf3f1ddd5d7e8a7930aaebb250c445874324bd4cce0b19332aeb70a548e45759a2c6434498356ffaafe522c7ab8faf25d65bfab7ecd49286e4bc469a8d3121ce5bf2babcfaf1a913e5e8838f96aeab5c6c98356ed8cfa5bb2a55cc8d191e58747ac5731969e24dc49c8b6327da5cc2aa2d6bd2a8a52aaba9cc812e795d46578811915dd402e146900aae9f5a9c8608bceae9b0444a9b574ba936510a7b6c93b050e3db2ba4cbe92c895d1e6a896271aa5583e6a1960f082e4872b33c1332ccd39ae7078e6aae8b2dfcb5c574386b25272ba0c41508164872b9fd57f19ca5414a459428ae7b325cb5e573b80fe3f3ab9cc58f0f215cde1a68353230d5cd60428392ae670d8cafb5731a56e430ab97c1e103c63ca2b96c28723e15cae41087fcae5356b47e4968ea90b24f40579484ae4f32ccb475725934247cab79d6f31aa558e6abf8ce52c715c8e31a888d0c5648d63619234aa0f326c96e96b72aca33049758cd52a0d5c8610d898704395c7e0ee8bdaae3b430c5d25639a91658e2b8dd0c31f895c6689591aba35641f2986d30928624c32b8bcc6f19015c566689713992e5af465e5711ad163cfc9fa56a7974a5a9aa83d50725c95c3e79f914eae1b54146c896feae173f245d28be52d4f2ebca988bb92d4d5c266689088ae0f2f947e4570580ea48cab81d0ed04455c06abf92eb2a0a5bfe6a496fd9ab65bee95c9434a01f251caf5900eadf304244a85569928213ec099848d2ad24912956d2ad22c55bde4a0848d232d5bd6975950527534ea497256f38896113479656f19aa25aa46a956ef83f607fc92256ed8c6e55cab75c049015a4c9289dc2891f014cce0f59332a27344e489d52fda5fa162ab74cf3729dd406e019901aac2b0a041d99614a38302bc13a91c0a9ab250427d94d4a6174c2c8d0930ca32f465c4a056e78a1e5b962799278adc74c2498656e1a8562502b6fc933230e45ac7368fdca397472c49a558f928e239cac756dda25249d29f2ccc9233a4f92b6dc08d1e59567e0ee81cf2b3e24eab6cc12b24855b5e6469381191d5b56145893aa43b48744a056d3a0561f32b68c7a9230d516e3ef945aad9f23e44a9504b8bc6176c8258934ad9b452464b531f8e5e4c7a9f2d2dd27ca559497556cb927a073ca2a53e598f231bc8a68c812d6e52ac66093e4ad9308e489856c79d6e3aecb60567d92821cd4b3e5487824e521ab62c72f26415b0e9e8851723a15a2e5e2968b178d5b064a1934d24be429c3a186351e5d4f9666a96bd19d232f49f252b5824e490a7d1cf3b1e5d50ae09992d8a7674c2c9864f598f463cbaaecc74f103e171c48687cca7cb3344abf8ce52a0a522c6a48d351ab6351c95f8d5720b645949f292bda57a41f2b44c49f288958664a384ef0a1e49e29e9c4ef09ea254296cd12911c24912b47cca32d1e4b62b1cd68f2c714e96b478faf274a4f4cb0c4f6199463d84b4495d91eb24ecca158fa3256a33ca7bfcca32d1e3dfaa14d68f285150deb479436a89b5a247b0944cad7f5a3c9e952e5ad1e4b92986cca32619457eb448f612bb2457a955cf612d124aaa96dcca325b5422e651908aa2b73d848ad52b199463d84b4495d925614c2e7b0968926154abe7b09689255d4aa67b0968925514ace7b092b2a55b3d84b4492aca91b3d84b44948c9f5b3d84b448fac9f6b3d847da4fb39ec23eca861d68921854a96b448f6125494b1eb4492c6a58b5a249628b991759416eb47905aa0fb5a3c83e56bd994632aab5dd689172d5ae6b448b94ad6f328c656528fa51e3ca2b5ac81f2d6716443c74ffd8e9e497a89dd13b1ffa411a93ac94724ea269c8e356b1921e1f329cfc6c3273d5abe0949242a32f04cc27d9244a2b35a246518f6122b24c34b489196a86b5a3c95f9434ad5b43045d756ab9c82087ab54d6271e76508aaddd68f1a5e4c44675957f2a0a56eca1456a797a22e6c7e256a591c2021449f56a3ad123d8495990c3285a3eb2b50c24d12a14a9e9538fc8ad3f40b49ad569d928e238cac7569b827a109ab4cc12b2c515a5e73796959c8a3cb2b49ce291c1a39aab2ac7372ca95a46aa28c78ad1f5a3c4a18da3121e3692b47cda32b523692b46cbbf23295a2e12a82511e594cce0949332ad132e2cb428b8cad0f25142419344a8f324ec5d88bbd28f15a160ef893d0d22075c49d5683991a0d84647521da442263490e4fcb99ca3f2aa96cce92a595a06a828d48acff1dac3b68f2aacdb3af475c934d1122250423d966cacef59dc19d551f875a547ab3ec9411116477ab38c3ad2ce159ee4a082c91ea54da60b79368acf34c1c8b150f79e5a00e487b567592820b24b3a5677a546010449b567589f24882b39c2c9068559c601c8344acdf4c3c989566d89f20b241e99220a43f0b2490f566b978a09145e35669973643045d1952eaccf13ec10f5665926602041d69472acc70a340b68277015e14ec13753df87a6))) (q (ReplayFast.packedGroup 6 0x4b44b2295ad190a4b4c845979912861d3c8ce89fd21ce0f4c6978d4107da4a8476185b70b6a59fc92a8f590f521e442c78ecd126a2b6c57896eb255e43fc95381ed2e4e4442bccd0fb0fbe5e643d487910b1e3b3449a8adb15e2598c9578bdb254e59e49f2579992864d3492f8fe92f31414e2f18f68af33075493e8199033647bcbcc820d237947167b489452fca271cbef918b12765b1e4a197e32f8e3ba4b764f69927a2514bf2845d126e5f3449c8f6912665b1c14591c4ad8f24ec4e3918b2d8d3da649e845d07da0fac49b8483007a44047b49053033a5452b63c9430bbe5f1c31b967eafcb5f3449b876f2d0e24e2bf1c76b29dd5f7ebef97e32fca5f9c4a157e5928a5f941e983ed07d64a84bf1876f1ac6462cbe696c712763b5c63c8fb717b624e424a84a119e22ec449d893727da2d3c7df8b6316d65d14b34970718ca4b0c5cd8ba7177a43045e997492b5a4b1496692d1190a4b4c0ea89430e9e46746c890e709064eac65994d72f222b0c19d8fbd006a4adca4a94a51fd2223492f53ab969e3efc9618ba717622ef449d90c117a65d24ad692c5259a4b446978d4119925a3aa52d0c11b2234bc5cd96b92cd25c1c636914d19025adc66492dd2aca5bd4abf8ce919aa55bcb9e977b191a323ca55930906ce3ceca524fb7926e24e47db93aa9daf25142518938ad8f5f8c4a1874f1b222514bf2845d07a60fb41f592a12fbe358c49b8c6523165f3448696c71272128c63c8ed72ece2f6c6788b4f1f7e4b0c5cd8ba716c62dac49b893927da5d145d18bbf232a5d24ad692c5259a4b4464292d3128624343a7919d1a5e3324a2d95d929562b6c64d8fb32d6e5cc496e97c52aca5c1cb7a8c6d2afe3204674973d2f855d9e0ee82732ecd3b5e49a881f0b8e1c2c3eb8fe51dae5ce2bb3cf5f2ecd5f9e3b6876b1f915f96be689370ede5a1c49c57e3928a126c49c57e191c25392befc76f128a24dcbe6893d1ee6588c1f583ed220224ccad58f729d2b33a4672957f1d295f76a989706afb7572449a57d993ee516abebc9c9238d39e673c8950afab09dc0b29766afa73ecc95b57d199365aeabcdccc9261d51de27f808504394dbe578936f15dd506ea0d8f28adcb1434b72561dae7a5decb0e930928ee59e2be7cf9f1ead3a56a4593a4af9b24dc4a2845b08a6465cbe688132c215f0eab78cd4af9b5f344a197c3176224ec4a2853b17b624f46b18cf10a66114c22f8e95169e3efc96192c5126e3194be79375230e535c1d48e7d196643449658fbb0bc65cdc9a38ac518f217bc2fb8fbd126a2b6cb30893916c65cc47e3941f2d724fb4b0d92af175251e4b8396792e9256bc636930922c232148a6977b25a65adcb5d8cbd19ae4b8c4a18d41233a33a4abf929d265e5e6abe7c9450a7624f42f18932af9b251424d8938af9720a4a5a57c3928a24dc22d84532f86465abe4c8132c215f0ebe18943128a14ec49e918b268e53bc31b97c7928624343a79612af8b2e6c5d18fc12e9d5f0e4a2849b12715f0666b8ce8af7f1d4486c57bd91f6496abddcb9b255259e4b56948caf7307b4b50577781f203f407d9776af6f02348e557b58fbe1f4ab99d5f706d25ccaa2bd45704925112b50c93b052a3f828a9cbc5178e454cb5055c3ab864ae2bd9d2f125e6416c7e692bd2572356cbd8cd51279e354ab9fccbd2e7d5bee7d794291a9241946ad92f12df54b6eba79706ae4f3f44b934fb79ebe440449a85db12653dee6f28de71ef556f63b395bca51b0f440ec928caa2b378c6f09514a59f4b3c7db5643ac863eda968d2cf25a13eeeb2192d0a0b7416c7dd4fc3a0b63f0ab5bd6b725b555beb5b8cc2ad775adc6604f639ec65aea961d2c32d7559165f59644ad732e04b5c57a9af5224eaa7dc48129f55daebb5956eaf0f5e1c4a3510fab4a443abd7c5ef12795b9eb738946a097569c825566383d2598aa08cde328214ba69748946a7af37c49eb551d9be637bca8e57ad8bb224f2999c3dd26655bb641696ecac1f583c6a0501b815a406a9efd3df12813de68168f78a8e351c449c4edd8d1620b431b93569f1f1d447c74f938ea23e4abbad7752d4d5a5e7159696ac37586cb534ec99d923b728b1cc6f260f4c1c8b1552d99aa54b2bd5c445088e3f72b1cccbd19ae33a49889638a27724d4a4d913b12a15ea65d894792c365ca65f48be52c8a5ca2782c93501f63c12bd3c1e300f20862bd2c07922215d865788aef2ec24f1a92ac943111a18cc92a57a389f6471abd0cce919923352bcdc9411a5e439ca8292eb1a925e6abcfc2d924955af67ee8f80ad9b5b34b5e570581165c12bc5d78b29154eae0b293aaa91b52348b1573f99d23344b9f579d888e111479656f3ade63542b93ccc92e4d5c06ab28ce92e015e6e8738fc91ab63644b7d57999276075410391eeaf2f2f6cb8357959fd25b4abc9d1571c3a47babc8c3ab09fe0e0c1d295f72e415e3e410908c9eb33d6492c578d979e4a9abbad7752c355cceb9990ecaf173394bc4ccc919a149667f2934d24b23cba7e4d0592c19570eb5b95c2a5574aac7e4578789f23f4493a55c5a69a497a889d11309fe5712bc2c5df0bc23caabc1cec71e555e062e087d6a38b24f413981dd23895bd66a08943128234bc87396f4a7534bac9d4577fa1863f02bbeccd119d258e287dc809075a43ea983d2af2182) (q (ReplayFast.packedGroup 6 0x603640987fcb017143c286893b3006250ac04c7511c961f34794902b300f078c949574b92660c941ae974ab00b24cc19784772e95600e76e97ccadbb17bc49a8933094625047388edf20ee4dec8f6832b065e510c07f80fd2cfe188cbdf89431dba4d5449d96dd21e55efe289850d222d3ec62fb85f51f61512648687d69c3701fc70d56699ac6426cb4781692cd25c1a8f8c27b23e155b62e187ccae735ce47965669acd22d348a8565382d2594ac00c93b0a2e43ee0a39156ac5f145cb17547f9276145ca3f53a39cd2397421357f5974654bea9797069edf120c7b7561589025852748c32f288545467e391512d7147c60dd91f09dbf3b7c72885ef1d220f7c4a183d312825f2c49d8935009e13741f684db2a165e9499290fe9d23178c4994edf9dbe0c342f789351d225fd437385f52b4e178c3298f55009e128c84d942f0a6e14cc26493a3052a24ec4d997f912813b7e2f18932ad7b24d48a596bca74724d48a590672c4e0ed4195832f1366510c4a080fd01f603e47ee960d1cba4e8ab13c9351cea5af2748c53b09460c349c357c38a7602bcbe157f589465fd42f195a70bee17d41868e912ff225044d991ecac77250409890e31c8a4862748c30d126617bc49a937b094624ec14a95f31d22204cb1d894111c2589c9bd8ff3252a396ab13d323231257749318e690ea2589c9e78fdd00723b7c3ef90fb288558ee49a8295009e4c9418684a3058a58ec7ee808f2abd42860ba81e102865b6277bc9351fba3cb4ab38f3920563bdc3ed87ce9f4f1d443e64e759cba39941ab55f3926a03e4af94e9192760754b75937b047643c4a40900d0a2e12ec04789432c763a444a089ff11c239d47d390f31ce322a48f657f58bde24d426b84c909b2178cad385f70bea24ccbfa97c92dd639c43478f371c960afca7789412c5a4282738d7f9128226cc1628e712e0a3ca40ba94f69ce3569c2f18933126a5bac34784d9097e132426b85330a6e52cc7948079252639c47ad80df300139c6ad385e3126624d4b758f29252640ac03c85f70bea5fe44a08905009e39c4ad385e3126624d4b758f29252640ac2fb85f52ff2013c7f9956d1c2251247c08821236939c64a197fb1fba43dc7c0916b102639c413d97bf0f9960068ea97ffab4a45aabdfd3a12f7d512613d8941061a03fc7ee80c9018e04c4a24844724315feebfd8942affb3f74b158942aff704f42178f4caff31a3c99197e0afef08ecb9c57f58bc624cc2fb84d90992135c2f7893512764dccbd294b32dd65fc47948f37057e3f244a057f39fca4f2631993c8afe35774bd28e4b1e513846499950b1e524a4c708949f1fba45aabf7cf5521355fb625194692fd2426abf5c9411d763afc3148f0123a558ee15f963b2fd305d479457398262438abe1c17705223ee2a05c3d323d946f634286f32405512e8e78a03239946b649a80f92359480e4f091d4a8df2f3cb22579d95e22bbc082979ca2a7551c8a956f9842a07f481157ad9f663ef456d97ad15895e76a29979d2df141d692f89e920e93dce7b98944a5fb4bf47cb54059d6e18acb115351a6a224eabb3d5531e593dce7b989451276251c49c849b1286240cbb3868f126e50144a0847d28dd462e8c58944aecf24e4bb3849b128959864998ac52cc15d9e4a28f732ecd447664d96b6aecf24ec4a18947120624dc49c893d02ca2514bb3845308b65b848e8911d239e20d44a0968520a2480c2f0819b126602dca255767928a250c49d976723793a566688e949bef59e48cf97ba9f575eec9578faaa0e7464c6324faba33e59e28dec945126e250423e8939127a059413992030266066c8de8fab20e6076c0ec8df7235e3f8ca055203926e11f449b827324055d9e7b9894711c220a4a4454a5926e09f472352038266480a872ceb521c95cfe69796bb19aa4b84ab2973eaf23171c3e856e191c25b829d5c5e1264550ae4a3932325d151be4a3868f28de250448191b9239e4a84a1555b7a7b256da7e6d32329114fd69fa8f392d15416e82d8fccae535a9cb944fb78fa227dc3e74ed7a20e4de2a8acff329693dce49b8f7312820f4c23e9196a7cb17d4a5b4f59ad0a1a1493b5799a2a659e2b63cd9124ea13ecb7a56f9adf22bc2bb1d2a72ec64aaa73ed645259d3e7e6728f9eae6f20f492f57d5815e5f52a6bd5af1909414e0f69110a38b0c7c18e918ea72b1f7c9ca508393b2420a7b9d7c91ee53ec69aa94cf1e555f2e47097caa90f05aca4355eb8bee396abf2c5f70bea4c8c98f8f2aaf9b17dc2fa94ef26aa1cbca6f4f73926e3dcc4a28483007a5f34bf295eb1f62118c9938fe3007a204c3fe931d2b464ce27d8c9371ee65f944a2960510261ff2befd5a70bde579449a55eb8bc65f32b11c67b273e1a7a7b4c61f23f13dce49985e32f9b24dc4a2893d02da120cbe68f731ed200f4993910101663f8c1f596229ed324dcbe689451ee656ac4994ffd928624047fe57e5afca3da44a289c7254257acbef4fc39f863ec2af5c94311ea24043b5876d2bd6234a7b4cf691b222514bf297df0ede358c49b848318ca5f348e2905312662b149ba94d7230e33c4b9b8c7913fa2d3c7de8fc71cfa32cc1d483b3126e00f44e3894321ce0f4c6978d4108ba4a84241918b1f7e4b0c962874f2d8e2ec449c8b632e624fb4250974521a22ea4a3c961b2596) (ReplayFast.packedGroup 6 0x5414abf8ce919aa5aec8a68c6d2e0e586cbe28bb12dda53bac02ce4f12823ca479a934729dd418609d8236a7475b74bd484d5098a14cc4e585ef126a24ccbe18bdb2dd6507c562837f1966250456d8edf1b22128c6b19441169a51349d190611e66385c70a8355300a39a4b17921512763b74b3f97ccb00b0d54697893519e246746648adb1f664b049618933283e2b148ad97f117522e945df9195258a4b34be18bdb2e924b3c8d0880318ca56b496a908b25ba559498e83b71282013cc1087f9300657fcae18fdd1e765314a2153a395b63ecc96092c3126a24cca0f8ac522b65fc45d48b4d289a2e945df9195258a4b34ba492cf09aa33c48d0919d19920dfc6598e4f1a5e5cac2fa97c90f0659fc6328f352b5a3ca496a8e1521164b74ab297b32f92319467883b710424674664894121623b743ef95c2a0c3393c1bb8f2906f6050c83093a31f195ea62f7893519e22b6c7d992c125864b14499941f158a456cbf88ba9259a5f0c5ed919d19925b741bf8cb31a5e250476f8d9109465ea42f78935076e5b7476f83df1c9e5fb470b83df126658547c297ed065660140f196e4af53250c6a090e72f924d1c6328d632ca63eec5a6944d2f523b74a7756e587be5b92aa7c43b2275608649a893b2aaa424c07d90ecaf6724ec14a9800ae7f07849ae56dd861a5b72906c1bd24195fc68a88e2fa85a5d12c14d5a729de3b74c0c56dd8bc65b748ce8cc90a762f6c67889cb0bde2b6c49a804f1dbe128c4998ac52dd660a449d81d5052a5e94be48c651c5e24ec8608fb325824b0c9628bb125963eec14a81d5283e468469789411b2237a415e97f11966439c6b19441169a4544a268ba928f2586cba497072b5a31b496a914d21165aec96e973f19aa5594b9e8ce922c255fcb3c95051f8a4bb45cd92f320b64af495c8d5b1a92350428b947f0422408a717d34f1c5e3ca2bdbc935068e5edc7e754b181c23f74c038f2902ea0784a58581b8a1a04f421d8426b05325042fa98291dba59fcc015829adba17d4ad385ef126a24ccb75941f158a46848ce8cc90a762f6c6788533139614dc697894115b63ecc96092c3258a013c76f8d910946250c6a198290ff65f24b3f878318ca3cd46b1944121622d343ef9151289a2ea45d292cd177e46547dd97492b5a4b54c0d8385057a3ca40f192932f2a408ac0dccb321164b74ab295c31cea60641ab8e4b1e52606c0f197052e0e31b48a696bb19aa33a4abf95051a925ecaae1cd43128634bc4a08355076a57748a096a725d65c1c9798c6d20b64534ae192bca2834504499582992865b742fa85f72b4e17bc49a89332dd6507c56291a1233a332429d8bdb19e214cc4e585371a5e250456d8fb325824b0c962804f1dbe364425197c910265da463287fd100a4c74c1496dd10261ff498e88052f923194bb489430bea17dcad385ef126a24ccb75941f158a46848ce8cc90a762f6c6788533139614dc697894115b63ecc96092c3258a3b7c6c884a306aa0ed41a595dd20022ebc5a69151289a2ea45d296a7259a2ef48ca97071f765d2463695ad229a4b54b5b92dd2aca6084a77954f26c23cd431198251cd20ae490a92111e52131c7f4850d1e9e01e494998052056038419e87d12322442495187dd0e0a1c34c1391e0b04b5b7476f8d910a6e14cc67888130ffa17bc49a83b52f92319429d8bdb13960d54aee8baf15b63ecc96092c3069640045a6915117522ef45628933283e51345d291952e9256b4b53970718da4534697919d19924b149668fbb23424b54b5b92dd2aca6084a778f350bea4d8498e89432b4e5bac4a0804f304a204c3fe9001263a5f246a189430bea24cc8ce8cc919e214cc29b8d2f12823cdc15e94ef26c232cc31196bb19aa33a4abf95051a924bc48e988a9067a358c01c9822a3a7204c3fe931d2b4e2504c0e8ded1be25d1c6ad981f28696096c128f291152078c03c970525260cf407580e1254600e48848f2d302251b2c12c35512663cd432886231e5260740f1807925263cf4aff80e11fd24424c1258299cea60641ab90010ea2392c5a690b122a251343ef87dd0fc21eb45d48ba530364b345df91952e0e3eecba48c6d2b5a453496a96b725ba5594c14982129de553c9b08f3523a660b4c0451d39c96250c49996eb12824dec79a86510c466024794981d23a63fa40f19705027a4f3ca79582d9142242c4a9960730571c148ea582981fe48e2c13c8a112a560864098d43128624cc8ce8cc91a5e25043a390b11ac61f7c86796bb19aa33a4abf95051a924bc4979905b257a4ae46ad91419aa2354c8a09821279d609676993acb0474bcc82d92bd2572356c8a09747304309ecbef581f9ac64ae2c0ec9331fba510c951803923c23cb403f910eb0375a9cbe281d52f4a145cb7c934eb033250c4998533139614dc19083252e96510c2868fdd027a10eca795817910e1bc436e86df26ae21a443187d523b245c2c0ac13d2421604e09e94f2b02304f4c07c1bf28d55e66aa49798b01b3b7479556dd8bc617bc49a96dd1ca20fb41ef894312665baca8590ff03c65e94949893b20562434409874f0f995b762f1830d2db949ae935926f13e224eaaacd5591aa15b7676f90771fd2128c4a089330bde24d402795a70bee17d4b0a96eb2dba603498e87f73016426c8f6817506466014c048e9b06ad))))) (q (q (q (ReplayFast.packedGroup 6 0x42768e6890121395ff64a895f704f60872b95ce3f042d5af64a1814724216066c0c96dd128e24ec482868f239e23844a082bf0bde24d48eb92a109465af405597e926315af6b5e96dd128e24ec482868f239e23844a082bf13660b142f789352252475c95084a32e5625044d982c5128e1a3c2f195a70bee17d4b9490572ff95caea7b947b02ea542c4108947120a1a3c8e788e1128244a48eb92a12e56201c98e87ad0faa55d481590f72c561d3c4a150f7926a3f7487b955f2bde5792b95c9351042251c482868f239e23844a0912923ae4a84b9585e30bee17d482b94f712865fa4b1580791fba45ac3c195a50f9a60248ea56bdadba251c49d89050d1e473c470894113665af42f78935009e44a48eb92a1094639d441a883729dd39d64a1962b1cea0a44b134e75928226cc1628935009e128c73a962b2a7a47547ee95a52dca55741ab87511ded60662f18932b01340ac7ad955eabdf3d6caf756bdadba251c49d89050d1e473c470894123ae4a8425189b323d94726bbc91c89ceb39d47ad96272d7a1164b1555d5abaa585ab4dc17723a955064a08e7111ea18b4aeb4edf8d0a5832a58c29520294fe64a18d4320ca4fe2bf4c17b2fd15b7618696dc9f1b38e472194dcadbb178cb6e83d30bde24d449982bf1f1a542c0ba94f69f1b17bc49a8f8d29625f2463296dd057e24ccb75972f07a60b2465982c52342507c562853b17b633c42998537233a332427d804f15b63b7c6c8954129625b7415f85ef126a24ccb75972f09460f4c4d982c51f1a14cc29b804f098a3fa4b4d8de52f4a5c14949902b301260647e7974b02623a1449d8fe92dba0b142f78935301660a43fd9008b0130d5c4099808aa83408caa08e153042472485e8295051203fc07d8fdd215a5a2c79e97fb121a5bfcb6e82c50bde24d4499804f217a3f7409880ff239214cc29b83d30946483409e9319032a483c12797a92e96418ab7fcd4110264eb4b1094f71f664b0496192c522b65fc45d492cd1f762ebc5de93e32e9256b496a908b25ba05a45a68d6316c6513495796a7254e37dc6369161229a5cf4b5d96feaa830afc49a89332dd65cbc1e98f292d3652bc850954112753e467a78f7cadff32f466a8cd119d23394b7f574b86425d2ab4dc2bf126a24ccb75972f058a0f4c02784a31e5205d4a5796d902565a6c72584fb07a624d402784a321425b647c88f4f02720bccb138fdd25ee3d6cab3902b1f1650cc897569b82720d5c7ee96e4a9635b7415f85ef126a24cc1e994b12a1605d4a7b54b1adba0f4ca5894f6aab747e49ab902d24314836214842b2f5152c67c6853b17b617bc56d8fb325824b0c9628ac5126a24cca0f915b2fe22ea496696dd07a613ec29b8533057e5bacb9784a3136650bca5897c918ca3eec76f9023059232cc16291a119e24674664804f1b2205a40ba8b4d1e52358ca268f331c2a2e94c108bbf232a5d24ad692d521164b749068935076a41f45ed8adb1f664b049618ba9174a2efc8ca97492b5a20848ce8cc9009e0d543c1967f0f0e556cb4d95df12863504be3890d1a621f34ab292eb25e6416c95e92b91ab63524a82957f19d23354b5d914d18da5c1cb53954f2f8948362f796dd1f1a14dc2998933126a0ed41e98edf094626cca1794b109f60afcb75972f204605d47948e1520fa467466482c9196614ec5ed8adb1f664b0496192c5158a507c8ad97f117524b34be48c651f7646840b48b4d289a2e945df91952e9256b496a908b25ba013c16298211ac620846788d9106aa5a6c4a18d41121a1d3cc0187cd1a62559497592f320b64af495c8d5b1a925414abf8ce919aa5aec8a68c6d2e0e5a9cbe286a52a9f1abcc0ac6f323a941f66a88d53228a1124bd454379f5e50dc9768d3525e634c482d980320f952c615f89330a6614dc1e984c7098a3fa4a58950b02ea53daa58c3d3296205d4a7b54b187a60afc49982c52dd652c4b9483b51042128c794980900f25c14949916b205609ec3e6874f0f06250c9fe93a1302a43dab72c321064a510ab94c32d0666510a7d2c253049e3cb2b4dc9352d360a240cf8fa4ad37423c07e8fdd2a6e5a6a7d2d3a1084d3e36b6e83d3094626cc8f657a9926a526c4a882892abd5b7618685e3233a5b741bf8e4f1a5e25042f78935009e3b7c25189332f5239d47c682d51f4a3e841bc9729098a13541bb8e171c2a6084b7284a30bde24d402797a91cea24ccb6e837f1c9e3e347d283791dbe2504697919d05aa3e84b9483771c2e385485e8fdd01fe131426a98210a66272c29b813d2a9e53cc76e934729dd5b964a18f9106ae4d1cc14554f886a553ab94c4a3126a013c73a8adb1f664b0496192c51266507c562915b2fe22ea496697c317b65bac6648cb31c9e3644b9489332c2a24d402784a306ee078c70b8e152dca472c85e8299051203fc7ee913b288a445c9065729928635047c890e706ae0c9c1918d632ca631948f68b4d1f7643fca268e1519e22e948e58bbf232a0a54b94520d886a4832bd4c5ef15b63ecc96092c3258a24d4499941f158a456cbf88ba9259a5f0c5ed96eb2342467466496dd06fe32cc69789411dbe36442518cf12f52272c9d189431a82439c6b19441169a51345d28bbf232a5d2496798051e665f249a38c6526c256b496a908b25ba559497592f320b64af495c8d5b1a92) (ReplayFast.packedGroup 6 0x3eec98e94610fee17d44a085f72ff236444a18cf12b460f7cb75919d1992188c34590152e0e358cae18f3521621d44af184c7098a3fa4a0887d127ce3ca2b7fd31f29dd45062f196f11d6a4502ae1c7df0fc2433cae14f078bde24d4b17980510063194be18bdb15b63ecc96092c3283e178c562915b2fe22ea4b6e9605169a51345d28bbf232a5d24ad692c5259a3eec98e94610fee17d44a085f72ff2250c67883df1a865bac8ce8cc91a5e128c73897ef1e0e5bfc6b1909b02ea5c9cb8397c50cf639d2783c4a312860f7cbf789411ce217bc49a962f300a5b7498e96050fee1fe4b758f070bc6568c4a189410c461a2c9e7913d26ae42c47a78751242210fc220981c9e0f4c7ca7757279b225c9cb80941119663c2eb97938aac5f250c1ef96eb094624ec0ea9013052a051cb5082dd05be51fc9a790ed0406082401c94c2b00b204c2f789350bea25042fb97f91b22250c2f18cf115b63ecc96092c3258a507c562915b2fe22ea496683df2f862f6cb75919d19925b7425187fd300a14dc299962f0ca254fc9b0942f1ac62d8c8638b4d1e6e3c2c3978f07090a5a8c632972f21622e947dd87df0fc246dc5df9195254a5d24ba79707247232cc3dc97952d3e43cab17d8050a6614dc2f789350bea25042fb97f91b22250c2f18cf115b63ecc96092c3258a507c562915b2fe22ea496683df2f862f6cb75919d19925b74251962f0fbe1f84aac8f350d165e546598d6328822d34a268ba5177e4654ba492cf202a5c1c91c97c918c955662fa967ead1f0a647b252399a8634bc4a095ad2e02570c79c9450a02b250c02796a71cea0a5480a55c3a3424b542f18d43128634bc4a08c6d229a5adc96e95652e025d1c8a095c301f20d6c1d49238af2b13fc0429794ac5f1e0c85858058bde24d42fa89410bee5fe46c889430bc633c456d8fb325824b0c962941f158a456cbf88ba9259a0f7c6a197c317b65bac8ce8cc91a5e5b7425196151ce25fbc7b78b4d289a2e945df91952e924b3cc0287df0fb61f743ec87e12c5e3cd4311868b279e358c84d8e752e0e56bc3b18c652d1e178c6a189431a5e25041d683a919665c046a9955922823c047a59606ad1f5184b7f968f2e4e5cd2b17c5f52cfd60163c190b0ae6b5cd465956ff8bc65d1cb7f95a52fbd39d64a183df2d4e5f1473a86f32d355e561d68fd107254f3e3ed87df0bea25042fb97f90bc6568c4a18f350c461a2c89e93571e023d3c31895a50de63f94bef8f39279e4844909875105ba0b7c796972f1e5201e4bca84b9293d4e8e7f4850d0fa240acbd454e19212581aaa7c941128e2384a8b84a32a9e1d44a7094eeaa9f565449d8943128e57e494596c3239e1a6499156d3b002219c43596d2abbf05a499681aeacd3430496092c317362e9c5de8bd32e9256b46c892c5259a3eec2519469213659a40ba938b196544be9f896211e5d3e2e4099006a5ef1bcc31691e2a4b32504314888d22795e064868fe52f024962831d02b046d483e2db869ea8af3e94a2b565591da1f74b2a51b3852a46ca73ac6b12bba1abc73a520d866a0cdc8c7573589fe5cd2b7fcd532de220e47695795a0ee5e54c0350bdae5e5e8aa2dc90d28b560a62ec8ac4a0df18dcacd567d92824d348f4967d20dd3a16a22911706855b7618696dca997251c342926391ce512a70dd0ed1c363cb2ae4c9012265544e0e894aea13b01fc93d58199e524484a574fcd928e23847e6503b9282229c311883320755b76b6e894726f6128cc0c8f550ca6427449a804f2b22544c95095c928ba44cc4a0893b20b20f2c14a89431efa1d2ca6f8f4f0f0e495aa89d09d126a013cc0c8f552dba128ca1795c913662502ac8c90521920a5449d55c9928e2384a8b89432b2a52c449d5595928e1a3caca509da13a1b9cc0c509db03219447aa96dd128e4274a7b95c912814276950909d226539464a1814729e557264a388e1239a20c4ae44e758ea21f32c0cd8190bc624caa9ec1bf1e59589e73496269fbf0a547ef5819b0325b744a3953d1202545cacb8941058a0afc73a92a107ae0fc41f991332d0a5fdc87190ed008e17bc49a96eb2a163f747288f289ceb5b74a9e98192a2e250415f89b3058a251c4809597094639d4a5785ef126a013c14a96eb2a163ca4047909301f63f7487697f7201a1a3c94d4e51811e424a73ac1d31ce956ce9f896212b6554f6c0c96dd128e250c0a385ef126a0a54b75953d254239441e5959128ba250404788e122425b0c8ab553db03217bc49a96dd128e250c25190f72a7a1a14473959729524a2c725951312825fec7ee8935009e128cad39093011e5fa498c553d8946606487b85ef126a5bac14a804f2dba251c4a181472a7a0afc89094af2a163ca404790931fba08ecbfb9481226244a434791ceaa7b128c9bd96dd303217bc87b8947126a5bac4a088e12a7a50aaa89c9472b1e544c41994eea857251c4a088e1126a0a540278943028e569c2fb85f52be650ac9919263239a5b0c82c8f4d3042532c40993cf20565ed2ba5c5f7264556467289590ad930a1cb644ef7821a044c796553d928e5a1489091cf1c964a2ab13ce5d242d565e4a386852b2d39d6bf491fcae2b522cb8a8ce4b0131d4494555efae0e5c06636914d190e5aec9698cd52d6e4b8cb80563382d258caa8bd517128d43de7348e5d2d79)) (q (ReplayFast.packedGroup 6 0x25447c0908f07f204c41a38fcf1c3e022c81796552fd150460ea84d52e5e24ec79b941129de3b744a156bdaa9e116429985372c3613ecb6e95a50df224ccb5e97c92e77461ca2b90e3234a04c4b9d56bd82f65b740ea84d52e5e24ec79b941112863b74a77554fac360f4c251847b23d9489e05692269e8b5fdc23d918706be0d6470d580f8276603aa15c93512760a54ad185e329de24cc79b8f07230e57ccbf4835b1f9e023c09d91570a1e5ea2b0dc5e32c3553864a391cd23a25a14a404f8b9c0e06bab0dc9330bde24d4b7589412c36251c47095172b2a250c49d8147052a3e2c95083e307c24744b619121248e3ca27c5c9412c36251c47095951276545c4a18147126617bc49a96eb2dba128c7c594e11282251c47095951276545c6f785f7285617d43978f44a9c353844a3903b0bee553aa70d4e1047208f411f823b21da3f3c8bd82dd230e146cb5e969729f553864a0894711c2565449d8295290247448e78ef1106253ba923cfd522ad3d1699190592399585e13d89509f17251cb429121239e0b7c9455541a1164b72c02c68f2c19586eb0d85e312653c1e23b835d230d58562999614a3e324ec14a81d523e1586eb0d85ef126a3c1c49d8295300a013c4a096dd0946568c3fd87f92a8214dc4e585331f1640ac8e59093263e585c1da80fd02025ea488b94451e8a50bc3a791870faa51044538fb10ee21dcc48488f90c46491cb0391e09f1760142f789351e0e24ecb75804f09463e2cb0b808f29c217bc49a8f071276585c04795410a66272c29b98050bea25042fb9355052a568caf9961b0ff60754b75804f2dba128c79a8f29302e0d741ad8fcf2da624ec0ea8fcf068e595487856d3a1e2143c89d58178ca22504a209817090a229c8c354e1a9de3cdc8d98f28acab13149255617aa8214cc4e58537300a17bc49a85f5128217dc9aa961b0ff6568c783893b052a013cb6e84a32396424c98f83b501fa511488b874f230e50bc4538fb12882605aaa0d8050bde24d42fa89410bee4d54b0d87f90ff6568c783893b052a0754b75804f2dba128cb0a95412056472c84983b5076e03f4080931f2f52511488b96171e8a1d3c8c390ff114e3ec43b887731ef6594c3288623302e491c8f0965529c21f52aa0c4a30bde24d4b7598051e0e586c3fd95410bea25042fb935512760a540ea83df028e5a84b698e71227a40b431196e9269d55066a085f5128217dc9aa95a312760a540ea8bb12f862f6c56d8fb3009e5b747c587e12a8243fc04797a52396424c26583b7249203f487791f506b208fc3a794fb230e229c7d896530ca2605aaa0ccf10bea25042fb93550ff6439c8ce8cc91a5e128cbf78e711ede605ca7790c70e5e1d2c6329541200a59a298fc93b03aa143c98f5617a22e47b2c0bd2591fca1f643ee89410c4644f476988870df65384c0b561b9e0e24ec86085ef15b63ecc96092c3258a2ec49658935052a2504c0290e72f862f6ca0f96eb233a3324b6e95a30bc617dcbe695f3158a3acc79a862322b63f24bf88d91175251e4ba492cf2c3624ec14a81d52dba145cc0095ed2056204c3fe8fcf200e5b4c40191870f561eb4b0b561b9a82586c2998cf127fa40ac7c587e12f2a32ccb0288130ff9586e4a085ef126a6014be686230ca217d42fb93551e0e24ecb7584a32c2a4ff4815808f1f1643fc3ef87db0fba1f647388f6f227a221c78086fb0de2581c7f58909302d47c61ae835f06b23f3c87690f10a1e1454a22949b23e1581669788032c0a31945a695ad289a586c6b195eea7fb568c49a893b052a075402796dd2396424c41093fd076a0edc07e87fd10063a14c05931f847e47d2b7fc7fb30053c1e4a098051dba17d4b3f9802aa1b0d741ad94572f5213cca86545786b20d7ca2b580592860f7c2f78adb1f664b0496192c5126a5f0c5ed941f19922504b6e85e30bee17d4562915b2fe22ea49668cf12c5e5fe4c028d9110064c743fb960518ca51845a68fbb289a2e945df91952e9256b478385370a665bfc6b1931f26c22d8c78490b1236e570c95292daa63f17bc49a85f70bea2504b7f8d631e0e14cc29b962f300a200c63297c317b62b6c7d992c12586507c2f18ac522b65fc45d496dd2c0a2d34a268ba5177e4654ba495ad258a4b347dd931d28c21fdcbfc8d91128633c41ef8cc9263e17bc49a85f70bea25046b18f070a6614dcb17980510063194be18bdb15b63ecc96092c3283e178c562915b2fe22ea4b6e9605169a51345d28bbf232a5d24ad692c5259a3eec98e94610fee5fe46c8894319e20f7c8ce8cc91e6a188c34590152e0e570c858875118ca24d4be18bdb15b63ecc96092c3283e178c562915b2fe22ea45a6944d174a2efc8ca97492b5a4b149668fbb28c236444a0894319e2568c1ef8d432dd6013c6648d2f094657fc6c895a3199234bc4a0835d06b645049d19701196613fca908fd12e5e408aaffc357230e523c1da848508ee4a8c8a093a323c25c0490a95ff1966546c042910ea63f53bc78490b12b865c1cbe2867b2029570e4018c65233a570ab7fc5ef126a58bcc0287f90bea2504b7f931f26c15bfe2f789352c5e60143fc89412dfe3c1c29985370bde24d4b17980510063194be18bdb15b63ecc96092c3283e178c562915b2fe22ea4b6e9605169a51345d28bbf232a5d24ad692c5259a) (q (ReplayFast.packedGroup 6 0x5c82a23c5e32b4e511c4995721a9863cb2800c941090624f44038809200224cc192827d2e4201fcb558f2d1c1a569c91556abad5604b4230821f047643e4be5893aae4324cc13e949f2e4254947048e26adc3436449c57bd939614ec49e97bd1e6e120cb7095eb13965bdabdec9431bd2379c7f189cb127258be24d9440a82309f48768e1b025a438a882c9410266441291fc9390946013c8d94f7187623dc2a7cc93f29f248fabdbc93f1c5653e4bdb57f1a58224e45b18b6b2fe142e65d19479177e4f8abdbce2b1c4648fab9cc1bf1271478e1648392a85714ec8e756af82865ababbac943027a53747219210a54b3ef49608b6b2e8a2e9495297752f893d666ad9435a57250d2a64c93922fa45ec996550d892a47eabb1d2a92ec550deba4964517b64704b53548d97625232badc935011e5d6a8edd2a107a6476a747c07929b141f60248f28af5324d456d941f256560668d79818a8af25141e5849b24014d4e3a49352a29b0f7ca7a553d9bbe3f4403e9232af23205cbc853f796ea2ddc49c93f72a79529e4a3868f294d579e71d94dc9e0f1a3c8eb576d928e24048eb55bdad0a5162b58c74f2d613dc62458f70ab1f230446190a6a71b251c29d938ca89f24f413a81cf289d586e499808504fa572ab6ec7fd254f1daca7752ab958a24cc49a8adb283e5eeab55c12d2d560642b7dcd432df6250abe2cfbd25822dacba292b721865f145cd92a925565ab4953573b861a5cecb6e961b2542563ab0dd73b2dba532cb0d51d1a20646e616e9214ac37586c2f18932ac37568c4a196dd2e76251cb0d84a3237224ec0a3959727a24a2cbfd917b05be17bc49a804f1fba424c04797e92b2146e6b9d89472dba239caca4e39afd238e2843c131085e486ab6ec5ef126a5cec4a3961b2dba568c2f185f50bee24cc84392a1079627144a191b912760a54af995c912025a1482c91d10e9644a4ade97f72ed9421e2f189330bee17d4ad185ef126a5cec4a3961b2dba11ec84382952be65f248c3835f06b23f3c876813125b253847f993231e0e250a843c4a32c3611eca1785e3126617dc2fa95a30bde24d4b9d89472dba24ec3478fcd20ae48744a1842d085610bc7ee97c9230e3f3caf2908704f60a04af351f1928e23848f84f07a2064872917c079245d3d16bfb8e1aa9b304cca6c51f1a6464732ae4c9471fe65722b9dd73b0bc624cab9dd61b2e760f4c2519318a32b04ac794573b8bde24d4b9d91950cf624ec14a868123e25f24b6e961b08f6461c1ac835f2d0a568ca7795f31e6e3cb4bf4813b1c2a08ec89851958bde24d4b6e97c92c3611ec8c3973b2d0a13ec8ca82951e8a5fdc7e795f30182030c19d519582ea05ec8f8919d19923f4465997c918ca05dc5ed8169169a3efc96192c50bde2b6c7d9915117524b347dd91a117362e8c5df91952e9256b496a908b25ba5b74b0d847b230e0d641af968b2c2a24d4a0f8cf106b63c1cb9d83d3094624ec5d7868f0d162ee46c88bcf2e0e31b48a696bb19aa33a4abf8f572b46178ca778ac51e6e5134bf48fc51c2a59e48b0973d197a3344672948b28ae14dc26297a920fa358c74794372a1a53243fd90b0a8af586c23d83d3094647b28f8d7c92dba586c23d973b2d0a0f4c2f791f10cf61a04a2b84f51eb250aaa2bd1f10cf624ec340868508f65a141e99023238e1454299942a9eb319ec49d85370a2a3d628f8c935009e11ec8c3817502f65a141e984fb2c2a47c4b0a84fb06b20d7cb4283d30d1e1a2c8e394ef0a6e3cdca2b91e32e7147c649d91f1052a5fdc8e497b724955ceeb9d85e31265477649a8fdd1e5a022caaf55fbabf649128c6c0fd01fe3f7409892452436111c770573bae76586c1e984a3263147268e48f289c73390c71c81aea13b0e6c1c94e8f888e3a3c74684451fba4274796573bac3613ec2f789352e760f4cb6e8f550bc64634be4847b2bea48748c38e6d1f9e3f74ad19086a31b5b74b0d97c908f60d2c8c352a39fe65782843c9352bca569484351e382ea05ecbf491c9ae5e542cb8253bfa77e4722b5ed3eb20055de63139622a10f24d402790872ef23e02aa7d8072fd15ceeb9d961b07a63d54a7b573bae76586c1e994f6ae775cec29d954f0bc624cc37985f523aa53a490195a30a6614dc47a862d2c360f4cb6e817b02d21164b5e883d107e20ec99193551da647848f192a3231a4774be48f07230e0cec1ad83ad21723f9427d94110cd258ba9cad26f1e1e4e7ab5ed7c92dba5cec22c853b2a9e178c499918706b63c1c0b4817b0de6480c49a91d51eb653a4ad185330a6e23d4b0d83d309f65af4a089395114a2284421884f2c5e5ef42fa870d0e0a3b74c0196ff121a45c4abe57bd927657cc8f8562f82ea05ec49a89432c5e1c3438291712f7a24d40278fd12f2a408c744959b27455ef685c924d1fce1a6cbde559b904244ea9cac8f50c5a1bcc76991e123c64a8c8c6833b075a4e54397873529de566c77a8fd31e5d4e5647a8861272a42e43ed8f00ae77586c1e984a308f647b2aa7d61b07a6128caa79318ad7b238446984c9126a013c1e984a308b2178c49994e72c1a4a2cbe4893b2ff6461c14a97b69f233d6c7c8554faa9e14cc29d85370bde24d4027961b09f60f4cb6e817b08b25af4ad191d51eb6178c49994112f923c1c8c3973b28ae0d6c13d8f1521c6) (ReplayFast.packedGroup 6 0x3a8e49982bd0586542c7968fdd299957c67f18933075a542c7949579006603fc7ee911705860d1271ecea712660eb425f95252cf6506c49b84d70992136429d893d139652b487180851c7a234c47092672f6e0af4a5989392dd63ca42fb88131e663dec81587cd0ea21d3c3a394f526c257c271ec933010a135c25f853b127a1a6434b868f2cfe24ec11d823d29665f9471e54ad8d0a52b271ec933075a499c15e8e3c9d4f14ec2f1893ca0c308ec8304ea5927624e47528ea71d460a2489d946b10423d3c9ca50f390261f4271ed053247a499c7948e671e5a00bcad0503b852a57caac3c49b2b0d5b864a082c92be95496a92941b126e135c25f84c909b214ec4e596e1207638cc71e91f70262250449e8e3f127253cc76e868f29ca38ec09190f3127a17dc4098131128238cc71e91f71c7e3ccc03e893929e63b74b6e90f91e564c74a6850f39e520124bf492252316126ca6488451ff940eeb70903b2a4a506c49b84d7097e136429d893d21e624cc04294d9102617dc1d692671cce38b43478905276a542cbde8f331ef64ee48158f2d0fa21f3479c8747218a3cac9b093ca9c5b24cc7ee83ad010a135c26484d9127638b4bd2950b1e5248a40178f2d26e624e29dac9050a7624f42fb88131e6a52cc1d190b10fa21d1c9da57bd92663f741d6950b2af23ca2716c4c909b252cc7168e2b23ed53668798933010a40ec26b84bf29f143ce29d85e31279394e7198e3b28d55b8629d893d0bde24d2ae6c817201140ee81d95cca78b14ec49e868f1276135c26484d92f4a3ca4a598e2d047a47da81dc53b127a40ec2fb9058ab9b573481dc7470ed649943dd9032ab9b506c49b853b127a178cad385ef0bea53bc9b091f91e9e3cd449a89332a4a135c26484d90a76272cae680852f4a3decabb893b205658b43a8903aab9b3ca4ae695a5040647548fb89392bc25fa4024894309363e42ae6c933010a24d4995c933075a00cc8c75525a83624dc26b84bf09b214ec49e89cb1bce3cdc6f49525057a4cacae6932b283624dca928f37097e132426c853b127a272c2fb85e32b4e17bc2fa94ef20b224cc49a936123aa56943799427293e4f141fc88e111a624044a196e105b63f748b553c5a93e3cdc82c936123f23d3c15e8939278a18dc49d829522861d3c480903aa78b4f14a7a83f51ca65f24b6f55cd92822384ae68f370a7624f434b94eeab9b234c2f195a70bde17d4499893526c24754ad286f3284e24047f1916b293e250cae68fdca077234c3dc87cea78b48842299212a6573d6ca0d89372a4a0af46f48f371bce135c25f84c909b214ec49e85330a6e272c2f1893326564f144e585370a6614ec49e84d9099212fc26b95252656178c4998f5b057a37a479b8de70bde53bc37086e3126a47e44698f4f0d5624ec8ab808d2f92240449c94f3075a3f8c23d83f922354f164a085f70bde17d4a7786e10dc624d49e2903b11a63d3c355915723ee24ec1d68fe32056023471e924b1cbe1d44242904d0f6a43ca995c5e3057a23844a095a70bde04c418889331bd2378c925932b1cc25e52995c935126602144a08fdd2f920eb423d916b2f2a59d4a71834304f63a341cb8e7f12a1549615e84d7097e14eca9283ad2655549649e85e31265506ea0d9525128212fc26c853b127a5364a0d952527be272c4a0847d232e39a4bde84bf09b214ec71385e31279389e499963b00fe3cb403c93692a4a250429d893d1c4e04cc23e827d2a5224e2713c5e312655366a6c85e31265549629d893d0bc65492704c23b047a5ccc1b2836d1e5954964999525283612fc26c94b300fe536aa92c4d912665494b0d893f2f7a135c29d893d1c1224cca9296eb127138267948f332f4a24ec2fb97f8aa4b14ec49e85ef126956d613e95b4ad5f24e49968f2d027a537286dc147052a08daa64c5f70bea43e67f992951e55506ea0d853b127a5ef426b84bf099213644e585f70bde24d42f195a70bea43e28c2c08128e543e6499893902d224f43428483007a5bac87c9001296e25044739184a1f3250cb0d893f21f224e44a1849b02d21a1476f93232fc2564449d896b028e600404694c8a1f3250487c90db058a5abc79493b91e5a4cb40219207063258ba87cc94121b60b147ee4e0d811a455ab90c4a3061a51029dcc08b27713b7e471932311a55dde49d8fe18bee5fe27eacfd51ef54f9629d893d0bea3cd4b3f9032aaef3f54919541b8a7624f4a0d9577127217dc473868513964f94b178942aaef14ec49e941b0bc6239c49c8685097e136429b89cb0ede115c2f789350bee40cc2fa95a7101252dc4a195772ff25f9449d8f35052a051c7f08fe2aaef24cc0b489412aee5ddcb57947300f23f8aa0dd41b0ede54ac49984bf09ae24fc1d6808524cd506e49f89390a7624f434297bd09ae12fc4e5941b13963b7aa0dc9432002250423e92450252178c49983ad0bde499c49a807b28355aaea598f289dbf24e424d9440a003238ca5c4e4d8e1a3ffabdec53b127a5ef449f8e4d010a178c4994e4daf7a24fc26b84bf0a76393415e893e9c9b499c49e83ad0bc624cabdec4bf09b214ec4e597bd26f6392c72682bd05720afc4a088e120025ef415f89411c9a14ec49e89cb1dbe250cb178938a003400487a8ec3127a5aac01e85e312655aae241893d0bc624cc13e96ab2fbe)))) (q (q (ReplayFast.packedGroup 6 0x14ec49e85330a6e272c3a78747128643649b095372ffe4752752c0fb22d557d649e868f0bea17bcad385f71d86178c49995f50ea21d3c48297f9128653d486c8941085a3d3c09e91031fba3ce401c80432452423c1d4902b274249bc0e08ea5272957d62fa95a70bee178c49996eb251e17d42f795a70bee3b0cb758813120a5fe43ea87cd12821edc81595152466250c79482db302603ec021908ea51f5fe44a0890510263b0c3ea87cd0f6e1ebc8159515206648cc4a1876f251d43ce7948fe321e558b629d893d1c1a1a3c2fa8f531d86272ca0d89370bc624ccb7584d70992414c7948fe31e6e58b49b0924b0ea214ec49e8e0d0d1e17d4ad385f71ea63b0ca92893f1396178c25f97c910262414bfc87cd128257d4357847b23aa4884ad296de9c1b14ec49e8f531d86549449f89cb283624dc2f189332dd6135c25f84c909b214cc29b893b20a638347948f372eee463449d893d126e178c49990532dd653bc79a8f2926e65f24bf05373926624ec8298fe32dd63ca449e85ef2b4e250423d82bf2442492cafa87511cc63f748b5893b052a4dcc1018f2d1faa010cbc797b6a31b38b4be497e09c1b24ec14a84c909b252cc0a08e0c9ea755dc29d893d2a4a24fc4e5941b126e178c49984d7097e132426c85330a6e3d4c79b83112eee4634a92893f21fa14eca0d89371ea624f44e585e31266132426c85330a6e5f828c6c9411c5a11ec15f81312442492c3a88e63231a569c2f785f526c25ccc79b94ef0bea569c2fb8941057e492c3a88131205a4f9495189432f92250415f92212496398c7968933230e39fc72f83a91c1e524c9108941126625bc13d961712a211248545493a2d6524c94f93a0ae6724ec9b982951e5a010c84688212c225edc8c38fd51cfe5cca9f2c93300fe5f7c101927b2056204c48287ccaeef1a5ca7757e191c20c4479b85f70bea53bc99190a30c46234c7a78901128653cca7a875105b6392cbf0893b26e63f54af6829522863cb4704904d1e72461c3ef94232c493d4ea92893f1ea614ec49e85e312665bac26b84d92eee3ca479a93e50ff25f92bbbcf332f4a5dda7a9c53b127a272c2f189332dd6135c25f84d90a6614dc4a0847b1ea6250429d893d1396178c49996eb09ae4f14949853b127a178c49993c526f65bac26b91c91e6a5322949c943214247227a9d5f51ea604ac794950b277201e4949902b1026585c8da8942ac2f48844a08933202e546c21584290072510c8b583a92c2d4f169bd894108f614ec49e9525127e272ca0d89370bc624ccb7593c52aee135c25f84c909b214cc29b94b31e5244fc92690f51e662504162937b0bc624cc4618e7b252a58ec9b08f2d29de3ce4bf950f59e665e9449d85f72a29493692688c1222944fe49e85e31266542c4a082c526f6604c01c80fb227e24f449f85e312662504162981301f600e479c89432dd63ca4799950b26f611ec87a88c31cf64f7470893612f4a510c13d94ef12760ea49d08fe50c62556a87ac93301f6542c87a931d288544fe89f931d288555de29d893d0bc624ccb7595771c4a52ccc0495771d86549449f911f0fc2446288fc9cb09ae0c44abb8e250a7624f4a92893f283624dc2f18933097e132426c85330a6e25bc88f83a9018a38a44a08e2d2bea11ec10492211d1a5f248c38e7f1cd64a7c4a8511faaee14ec49e9525127e272ca0d89370bc624cc4b784d70622492c7308e25097e132426c85372b4e38a44a095f5231a447c796580980f23ca2714cf3729de379cb758e29214624ec7a7829522ae204cc044e299bd2204c7144e2d92820afc7a953c58a7624f44e585e31266135c26c868f278a24ecbd2934eaaef14ec49e9525127e178c49996eb09ae132426c85f72b4e55dc716868f20b24dcc79b96aa9c5b136426b9525127e272ca0d89370a7624f4ad395770bc624ccb7584bf099214dc71688c311c2239c4a0912d1282569cabb85f512665bac79b8de906220afc9b094ef24963d4c730902d231a47e48b58f4f040647dcaf0894310265362896cf29296604ac8964e2d89b2135ca92893f1396506c49b853b127a569cabb85f50bee178c49996eb099214cc29b8e2d127a17d42f795a70bee24ccb7580f9277238ac70f916b2ace55544108e732a2a3a0487c8f289c5b52cca5b894310265366794980921f25ecac04d02b236a1f844a187d1209a126cc0450f3ac5a492aabbd2332aee40ac3f090f2a1f338a4b16cf37057e392ca7789412c5a20cc9ab4e819286126c0ba814329e653747468e811c922542714cf291fc6492c3a887e12161549626b84bf0a7624f42998537139654942fb85e32b4e17d47f989332646250c1d6808512825b84a6082c908f6478c910964d1c520e5c98b827b27414e5613d824d043944ee3a894f4a03f020480f55f19026417ac09c9431e5a440cc0957b7a9d6423a753cce729155496a92853b127a12fca0d89371d4e40b4b3d862309ae178c2fa94ef126659fc1d694d12641549629d893d010a178c4994ea78a7624f475385ef126938f62f7893c9d4f3a9c49984d91c7a0214a92890512723f5649d82952901549671e88c7097e5494b3d84d71faa08f4bdb97e112753f5626c8ea7126638f47ea84d70a7624f42998537139652cc7f18905127608e411d823f1c1257c46f182bd24965e5473094c121d9) (q (ReplayFast.packedGroup 6 0x3d666a492ed1eb14f9e1618340a03b11ec80e4fe993d6479278cc78f1e321e52af1d31d2db952c649c817b009252c2887c943092610a494f57018a7617bc49e5141825637a4b9784fb2a69487e90f8936a81f05bc189940ea817251423d940aad3b251c414969cabab504caea5385928a46ec9c252358c4e48d2affc5c10fbe1f5a80ac9452376426a930c74f24c157362e3890d2b99605633d98149f474fc47d193f6a0eb41d44a157abaf56526a73cce7f1cf1494e13c9252a5b73cac3a3965cab8746fc79c93a6ac8f591c09e8f2ca94b24dc0b494a4b0173f943a08e0cac0b58144a34e85ab52241484255ef9fe65db2b02d32311c64732919c077011648ca9fed12909f25652b34d5a92245401623e9456a1df06d402180fb006e380c90356e9892a12844a85257a1f248048c59256ada7120c01e919ab02f43b486d5655858e4e8e7d49240adff5cec7b78936ab3752043e652e5aab64522afaccbd19ae4b8cab292eb2bea4b92b92d72522ad57aeb4295eaaafb1db47988ead1d5617842fb941d1d8a24d4abe893d128a14ec4ce89332b4e204c480959b2dfe475c9d183111de94e8e4a28829128211ec950874f274620a44a092a129ee24e29d1d3a328f555f64a2957d127140be480959913de475a7e9d73d2c3a1e8c6464ef5927a09d49ec9026a747462c3c7559b852224e2abeceab1d5a507449a85f72b4e5052b7fd68504ea55d2c01d48b2f375e6c67355eb89ba475aabad5a70dd2409aa27c93d289e2674a4257d98b821f7c48297d92ae95f5e4a397d7224d389e7a7814723214f2e7f197feaf7b24dc9b091e0a76b56a448690b7127551a64a2831728d143e64a2849b07be4802740c9452ca65366b9d8936a25b0a5402781aea7a3145c9e8518592663f748c28f2ca87b24e424d943ca7c309f49f056ab82d2505a87ec50721f938a6499950b2bc9421e4a0962b1366421abd1d7a3128d56a6ad4890f12853b8e8608ee312754a6e27d929b128d59de1869676abe340acaf84f639ec62dd49618fbf169e2d344cf8b76a54b250c49d89110a3d437e4a090df11593e56499803f1f295b1eb638946a7a34f444a35763aec65f127d6cfad25494a8e75592a2aeeb5dd449c54b39f5a52ca85ed0bd128d5646ac88938afd75fac49b57edafda2512a02cebf280958beb178944a96352c449c503ba07624d28a6d14d128554f60f1953ca6a720ac9a954df9056537ab19c49b2c6546f68de893ca10f421c4a051b3a36624e2b64d6c91275603ec078938a95f0f5ca5751198bc624f2850c3e92141594eb2989449edf0c347b757df8bc65f7a88fd18b116d42164a3908524ed49c64688946a0a70dd482953b981564ee27b8c2851ee15c86b908944a10724ec8419270aa270f5ca895203a40624f2bd2c1d32f493c3618b8f0ca74f4e9c66e5599ab32251ac04c94712022322712cdef1bd64fdaaadcdf51be24fda90fc03d264d45de89488e722ee24fc4e1921ead7f250469896be9c230a54a5d4ffb926603e40399472a08f411c86b8ffaa7bb2504099848d22e55fce4a2909b132e47b294ad295128d3dde23d8f76ac7711eca3d5295a0a2415aba6d74d127d39ee41495989e0f3c1c4a353ff921a4ffa87acf3d237d4f469e894a9249b28048eb54a7ae5e4484a535647a2fa5f84b23544ba896251a89fc9010fa94a4e3b7963d26894f163b79686a20b250428389410582441294fc943242a264c90857839dd25e0a892c67322495d867158e1f23e55ce69bd9266a74f337caa593a6a1872b144998ad9126a430ca268b7516ee4fc4b9c9760ac2f05a449b5493927e0b24ace573392820204881921cae9b0af49335537aa6e5d340859102aba303e498b55cfab9e574490850fd8106086a7b6c93b03aa3db2bc7ce2b1c3e08dabf0d17d1c023df29b9cf4f1ef95176a2e8946a1d3569c2f190e8a923524449d518d928e5176aca8a0128b95dde47091cca72b25140ba83ed22e95ffe4a2847b07a64d12ac5d58b1e51414e03d9052a1b34a848ba54a7a94e24ea752c81312021d3c9e6567388f659ca9a8c93b277a19ec9a8528f99ae4b8cab292eb25e6416c95e92b92beb356c6a495052afe58b6bc48ceaa82722a4a0953e5a252238c93a55fdabfa49caabbd08f1f0240ac41089050f993d863f387ef12a5537e39694dea3733f74a8d91b8a83714ec49e941b0bde24d2958d2b126263d84a92d19d196947464a191d11e5938ce49d90ed1e5a438c71991f6a837506c49c57e5acfe5f927a9c9411e5a0b1480b4f9da62a3e72879c933007203ec91554b3a54a5c1a706c8132161506e29d893d1396506c49b85e312665bac26b84c909b2569c706868f29664ee487987511ea543ce7a9874f128653d40a190f29ea73d4c29d893d2a4a24fc2f195a7126652cc07c84d909ae4ee470685f50bee55dcb7584bf10265fe485887af2dba3cd479493e51c5952ce29d893d1c1a1a3c2fa95a70bee3d4c7619525127e272ca0d89370bc624ccb7584d7097e132426c85330a6e52ccb1695f51eb64a3c3a88813120a5fe485887cd12821edc3d7902b2a2a5b7491989430ca23ca416d91d530265694752528f939614ec29b853309b2132425f84d72a4a24fc7a98e0d296658b4afa82891eb624f434785f52b4e17dc76185e312665bacbfc8941251e24cca0d89370992) (ReplayFast.packedGroup 6 0x44a4b528841075a24e4c5083df09b6133487f90a9247a01247d49820b14312147f19344afcf5f9ca7792a729923ec4b6e893f1e6e4ddcc50989f263a0214920951f127653047d483a31e5238c479657b792825edcb0686990d2e5f92bdbc94110521d3c4a2941b300e240449f97b7010a17bc2fa85f71d4a204c88a8f89126a52b41d6902b09fe530486994ef254e5324c26937729a2490426d84cf09be3ea43f783a30fce38cc79694b51c9a3cf4a4f88db10a23cbcad290cd21d23b4c8f28f6f1daa3b2c3ca5475a8ea5fa449c57e7afce5f32869cf3521463b747a7893b12720a54b7590d3306360c479457b7af6e24faa6dc08509fe536abdbd0e9126d3e067c088212f6d536e0f094daa91b0f74a6a5851a25261426fbcdf72919601e4099807127e240479985f7300a1ff488a98a90f5652dc34b94c8aeb724d4027975ab00b17bcc039805314e24e449a8de71bbe24fcb9780792222136cbf392931281601640998051e6617dc7f99807127e24eca5a8901315344543d687fcb00b601c49f893b300a2504c53876f2ffe24e2c03c8130e9e377c6f28fd11202568c3e6902b300d3a3e6f38ddf2e5e3a3ac53d41b128961beada827d025a3cb47ee986eb14b3f9c7f587fca333514cbb79199229d628e72290e2b143499442594b4ab734c44adc4f9d9f3a46aac4fc4ff09f624fc3978940b13b3f9c3fe589ba836532ac4cd73b127d625e1d19240a34b37cc6f5827521da01fc0e791a4b12b24e40e393d592720a549ea5243824604e41f69242b12700fc01e91e09c47388c4a358918b8e205c3e6579b996a4c44bcd588f927a02bca0a583fb07e1e3ac46d2a122e9622e7aa91faa9e335446a9889d29e23e8c49b9889a7da24e2aa2d5452e7958a60429628a06b569c2f19034b10f13fc984d12728360f7c276577bae7a5decb489308aaf70ecc142957a9ecb0edc2528f64b0e361c449f5885acf25c4671296212e21524e49f83ad2925620e49f98712e5d620649c804f094e52f2aeec94305be57728bed73b12714ea64a081e32e5e0afcab45773aee645429d2cd4319aa4b8c67595652afe4e94a82948b275233949f791be9daf38ec82051e7a18a3ce4a064fe99fd2479abebc8e32fad43e64a2816921f1412649c90491dae45f2a33c933010a0eb413a9466ad5f05a46fa8df11bda126cb5752b587da4ad2c3fc5e3127961f6482987ba0a2475a81fd03f226561e682990feb0ef128cb9d93951fa224fac3ac9371d5a3aa445385812f7961cead48901210954ee5788aef28a654eca184fcf92820b2423d83cb2bf6405c7e79670a46f1b34120893aa757177c9d555019272013ca80503d851a12641db851b20795b1e6b18945128e07546c88fed2dea0f4cb634e2387be60da8fac2c51e593d66a828f589c5748ec71584b723e938ae7158e23246d61c61d69830b0df00dc06c5247ab522414923586d82ca40a2c35d0b92e9161a6a098f84af2f0a541489796a24f449c4e59022b0cf2514c2189cb2e414136815904cadab1a5c82896d51279619695095a9099a49c2c20d841126d597eb2f8944b0c71d2cb2e50f5a1ea4e9ab85c939128646248098e632fc13e263a78f88ae6320a4a5655c192860b74216929ea67b24fc1ba933cae7f0fa4b9f52d589f60f3493c52d3a5a64b54b488c84b0b7616c56d8fb32b825cc4b85585bb0b62b147de95c12e625c2ac2dc5d930b561864a284a320294ade7de92b6a80b1bd42dc88f52809617e4a2848323f952f649c81472979541ead692d7190a422ca83585d92821ccc44591deb0b7077449e585996d65d12c2bd74903ba2f6a8efd1df12815e5ea989796ae1707740ea8bdb2e1561567d98fbd15b6176c562524b8622492a9e0d18b278158fe042821d28ee58fac29c8292ed9547e189951ea9fb1c349de4e658bea17dc95392daad275a4c7ee8e6524813b0e76194fcb0a3240446955d7abae2502c27cfb31f7a2b6c2ed8ac4b03b4584c0e584d8e7e1ca4b2e584b977a2f4ab0ec8951132254aba9cc7923265d4ac0ed81d2c3961264a381e9306d3e8eb108fa2b08f0af49ba50c3a56e430ac21d8431289611689496a524cd610e251830d2ca5497e950918b082e497ab23d2a11e9e106492e4e1d8ed64162c00cf2f26aa55c2bf0c93b028e5f84a3f98011c3a591ac20c03b036a4822aa8d551127560e6c1c8938afdf5fbc49b583f9da21e5ac1ec5c7102e3c3ac1dc939009e24e40a19839894e3df2b5ad18b0936128c4a1882d10261d3cab693552cfe5ad2c1bc9470a2e42129acc14126b160d615d979e9ed318cc7b45833837219ac49b50c79e56431ca6f53e786b24f9ac18c93f010a13fcba6582f928e1a5cbb6582da20e462c7be51eba3163df28efd1df13ce47aa73ad2a1128e5db473a5373a6e655ca806c23b2019608e8c59200a3a7514c9f8970f27ed4bc623d9416b04f11ec2518472b04b3fcc81757ef8b0a4782ac0d58112893dbe186893909463dbcbf78936ae6b1d3c48488b324bd3d2e664919d19a233a4672957f29163d5cb7d551baa3610d421d949aaab33aa4755967f10261e3a7d2cfa52ab23e9412496e8aab35ba41258f2ca7835fcc9e0909aad3f05dc2f1893ca47318b4bde574fa83643e2c0ed6912e794f3ebb689429ceb4d2c4a15727ac5e250a7e9d73d1fa6323a84fc30d213d))) (q (ReplayFast.packedGroup 6 0x5136a268fc09f8b51347e24fc7a89a2e927decfbd1f8d4b067de92c09f673ecc7e34fcf861a3f3ac26d84d1e555c2eb85893aafc35f8449c55d5abaa2502b4dc17d2d3561f6c3e8946b04b60944a355efabde251ac13c30d304d4bc61e592f0acab595449f5815b02a24f29e5d3cb12894b6eb3f92daa2ef45dc4a04fad9f5a5d8a88cd1191279490e0ba92429caf395c725841124414ad60b592b4b0db61b449e4e7b9cf6251abf8c5e31279614ec298946a5ab4b544a35777aeee251a806d00d12755d3eba78944b08b2384c22509fa13e2512ae8d5d1126553fe47894feb0173afcc055575ad0a55d2ab5d56b12655abeb578938a24f449c4a34f69905a3da2b9ad73512854d660e89358aadb205cab655eba54257aa8a0cde122814d4e3b09352ac6758cc4a25851a0563e228a8c5ef22a261442f18ac51f7a4b0496197b7128e24d4bf88ba927925fb4b318944a7935edc4a3893930a2454449a85e3158a3ef496092c32fe24f2414880af02ca09dc967985704de14ec4a250c38efe1df48f051518bc62b147de8b4d16c64b049619151279224dcc2889392f6e251c861985112725edc4a397c31289430e8618efd174a39f4a98894504ea14ecad19650b0a3178c56285ef2d472f6c7de92c125865fc49e496432e925a8c77e54df8ece537a88ccbdb16c63d8c7de97f12792590cba48efd0bde5a8ac14d82915b55ede4a289392f6e446449e817730a261541e589432712240c2e38f88a71344645ee8b631ec64e24b2197492b1e613cbf85855a2322f745b18f6330aa250488c894512725edc95088e324fe19fc4828ff6b0ab4e24b2197492b1e613cbf8527f927a506c1f683eb09ba440413a927ea2335edc4a2868522320f4c1ef89412002250a88cd7b70d0a39d44a257b7af6e24d45b18f632fce24e44a2911930aa5fc49e4950f128231942f18ac52d463bf4967974917b605dca1b941b04ba3b0c2f1969d241a47144a1849b28f55ede2f79118a47324dc3799238a2334464c2797f0a233251449c893d02ee2f745b18f6327922ea4b2197492fda0a2cad39286aa1f25145b18f631272543c4cd984f2fe24f245d4911912722514a87849b128617dc2fa97b71fe640ba88cc93d17ba590cba497ed0516569c943550faa1e4464bf88fb31c7a2b6a88cd50f127a2f6c5b18f632792590cba48efd22322b142f796a396c624e449a8adb283e5a8aa87c94508f62d8c7b189392fce31940bb947b22ea0c4c188831d063e613cbf893c92a1e2d8c7b1984f2fe22ea449c81772fda0a2c9ed94af04ea6064880902700f2178c916550fa59e39f4ba48bdd2a1e5a9c12e8939063e0c741888313303201e42f1922cad4f5a9c2f7893515b6507cb5185e31589430e5628fbd218561465ee893d16c63d8c49a8adb30a23eccb2197f12e922ea4a4297eca5a317043e8586ba59a61aab93d2a11fe65c9a7c3d7492c8561aec359642ab1f2ea4a3c57e7afce2d8c7b157e7a58a5f9cac78f8725a25aac5cd97ad1f0e3eec5ee8945127217bc49a93bf26ca5654057894704ea44a447188e7128224fc23d82c9075a02148709291248257ec73797df22195aae5d796ab27c5563e9c48fbb25a22f7499b958f17515f9e5d392cd1f764b4485c8bdd2fce17bc56d57e79f665fc2a56cfb32581563ebf88fb315b63ef42ec8ac4ad576154bf8536582ee09d429d95a326c93bf65d48ba52d193e1e9e493bfb0aa5fc2bd6cbdb1f764f24bd697f0a84f2b6c7d997f0a66f24ec5d890c130955fb649d8baf233e612a951c67b1d5e194431092a2a8eb0b148c35389976224ec96290c125954f269628ba9259943869628ba9259a4b4485c947917361a3c73a53e397522ef49f154b5926a2b6ca0f915aaad3250499a95689c673f7406c5851815e61441469286ae633d8c5cd92c5174e4b32c28cbaf12764b1496592cd233e2e6c5d34fe99fd224da89fc74f227d585eb9d9616ab8f571c9044fa5991a323caa383671f4937deb9e977b2292556c98352a9a55237dab5fcc79190255129dbcd3125be55949db96beac17582c49b559da316126c81b54c9af6e178c499553d9bca54f2c03c1d52fed5ede48097b7300e204c88a94c92dba4c74ace95a32f6e178c48091150bde601ca6488132dba4c743d5893f128a6144b9880851c6556763d5937b2b3938ce3d5893f09f24dec1e9965524820e8cb7089351e5a3f74a66585189be133cbdb8901222a601ca6488132dba1eac49f84f9263a4dec2f789350bea17dc7f985e3128a0f4cad1808528be59541d198511bda04c471990e3296a391487058519e5a3f74a6654b79fba3e02c03c9452f6e601c48095a30bde24e41e9941b252640cc79a8813222a3e2481583d328364a4c98e86971d563abca5b87ad1fc61a5c7558eaf296e20dcc2883d30e9e506c9e49389127e0f4ca0d94751cb20b04ace53899e264e2449b86512fda24d4027893f1cb20b0499b926706aa509c9df53c1a7125362789d83f1e254f2641b869707a6506c31993c902fa4f0485a8f86a79318cc41b83d328364f248fc89371dfa11f4b55958eaf6f2504414874f128a601c48095a32f6e12142f78813222a3e24a56902b2fce20a448084850e9e506cb4284dd03aa52e449d884b109a5324af08637127205f492b57e7afce24d42fb941b1d663cd47e48e5b127e) (q (ReplayFast.packedGroup 6 0x563ac2ad43730aa5d24a83525fa4be47ea740ce81128961367d98fbd15b2414c5615647acfe24343a7918b22ea4a84b23984d305a3ab414897daaf071e143b597832f8d59b67638943121a59b486c8937090643344a093552eba55c43c28ee9309943364a1890d0e9e204c1e990cd2526608c78950d99d8e250c486874f1026194486c967f1e263c448c5988d25b561e6b759878a4c30a2cad1826eaf0f0f4cbc352f58d0a4002b67d71d2b1d632695298c89e433c84b6752a5977262ba7c7cf8f254a4bd429050038b8249aa9dbd597196a422c6c79597276e42ae65a97d0a3cb5cf4ab75071926e189c779907123ca60cc85590031286462c93051d1aa164772b9cd1df22525ce2bfdd7fb23a16376c578fc71771636e49f83ad00f66302c5ad4d7316963669f8914eb1af24ec5d890c11966319466494af2c963354636977d31ab32047e958d398da41d2a57c93b18ca596ca5798af18d962c6b8e98b0b1a35c74bbf58cf8d521aac3e65787a6665e1aae2c943279a5712c66cba32711632e7678ecb23c93a062518e80b19332d46368c8120ea57d4aa28df727e24c1a83ad531295d4dfe4a295932c5d57d665a95f4a40f071c90353e5928a4f949bf9344afdf5fbc49b50d9928a1e343c584a321b241d27e9cc6515b624d45a689372e7a3f4c6468c8f2a764abc1b387a31f45631e35686a92c2563166328adb1f66631449a56a798da55fca9896a6b18b52bcbe88c6d2a763f1cbee517f928a0f7c8bf57ef8c5a5fbaa04c94507a65022b1ac49b2c69630ea388fe2a93b0d8ca4e512b9fc65a1a8d5d1ab1ac644aa9bed37d139647f2ab9c82d2ae5630649f82c909f2499a907c935011a03e48474ee5927e3b949075327926e24cc99393391e5162fe98e87fcb17b5e3caa65481927643b4a4052e59f8a59e463296e325ca4562c5dc50723c543ee49d829521f562e64a091032d715f3e664919d19a233a467297ceaefb24fc659919d197a5df27f2cfe5209962de0bd8938aeab24ec5d890c12ea948369068d349e8b13ec7a258b5a3425f42c59d0c12fe962c65dc98afa182592a7acccd525be33a4ab2957f1eb162b65cd91c4ab7356e4a4558ab8a2614344a853cfa5420f2c9e758a7ac5659327bac0851ee93f7e7ef893a9ceb0f4c73a58a9a8a64fdac02d7ed173642e273ecc6d1cf9533e795874b299d3b5613e813308fa54a60b49528a19b0f4cc134e4da0a63ca2869c939127652c4b5957e5903e5002a2bc48528ad5836815953cb0434adcb8d967918f25b8ca9d9158a82f05dca0b50a99bc24cec94b58a1903e4ffabcdcc6f22c14bc6189817b25e1465e23e9196ab7356e4bcd4e5b9286485c4e492109f93051c0a1893b1fa2463292bc50d09e64c22c45c945285e272cc45572b9c8a5caabebd1292fad470e49e9027133a470aaf0c0c9018e0d12a5cc93f00f64902990c72d26415b6e49d96db29214f8e0be8938a1c3507c8ad94292e9251bcc2b8bdb17725f545a68fc6a69324dc0b4848326914efe88e93db2d6d4d7e4a08f2926be04ac8b957adafa65c6ab55cb4d1f8952167d1971aad4f33a466a94afafa25aec9edd691190137fe7e296789c0f381c6ff920a9c7b43b4a48902b2b35576e65987bd1969424649a808f009e3f740559090a8eb0d64a3a563b87961264186963aa45f24cc13a922e9c0324e40bb943f1c02576a936d26d1f2249aabf7c937114e5fbab7dcf5529795ae64a083cb24393ef67de96b916c64adab16cd2f19aa4b8cab289411a863344b16928f2afe35446a993ef2df6459e8b3920ca05f32cc49f8cbd19ae4b8c7a555f790263c4a892c58322493d0e7a195f6b0f7240cc3d51c5aefe592cb838f31a182613a906d48b2b863392bf9c939009e0a448a55429ae8a50b47d956fd9f5e5bf4a144ed9ae3650b47e2542587c20b7ca1257b58b7e5ed2859c945268a42cc9cc8485247224f293fc86f10e649fcb4e8ed8ad6724ec99d97b2aab321bc439927f2d3a3b62762c94509364e5276cced926aa3b14aac569dad3a0c344a2569dad3a24fcb59894509324a84bf98937241a5acc95093991271483649e973b12715a76b4e920caa0324e41489500a41b20a4b598947254249fc906893b0b8a4d54798938b128a12649ca8938ad3b49fc906893b1052251c2e293551e625484b97520dad6625144148947241a0754711520da5425acc49f89450932483484d8939128a585cb4e520d861a2512b59c82b105a20a44a389450a7653bc49e54d9928a5c84a6c4ea99d5259fcb59569d927a251418693989d873f447fb52f7a5ee24daa1bd76328f161264a3853b3091543e69795649fef145c0ea9886a4ff21c47c4584f975e5c6ac1fc76f061a204cc1f5649911a199cb24521b8936577a90cd2191366486aa4cd6752bf65262ac7c93b176243049c4cbb928dd54be63297d12d764524640955b2cd631b4b8e952e9f673eccb5c8b632fa562267e3971d31122d32c35d2c730d53e1e7e09763259a5fb47c358559f825d8c96694791f0d4dce4169372a37346e44a1515ba95a456ab5dcc9d2d7555be64e956ead6f3274b5b52d3993655baad7d5af25a554c6ad78c86ab5b56b49694e7dab5a321ab22cbd12c895c1e5e897069dfb2ef45ea4f639ec62e9a9e4cf6317514b167b192c4a5874b0c5d35763a5862ea27e0d2c32589) (ReplayFast.packedGroup 6 0x48e497a8d912642630c740919d19922b1449992c1296a2b6ca1498a5127624d414a894518f2439c6b18c65220e120c0b4932921f22f6c6a0984307a60fac1f698791a5e542c659920f236244dc6789854b0876294409893b128a5a1c9e287fd263a563c1888933007a24d47f1950b2671629691c98c3268e629449b8edd29dd3a064a2830d1d016296c619239314a2514c21848302d224343a788132bfe4d3492f876f2d824a84c1197c70c6a3c4ab60c74f121a57fc9a696c1214e1e0431a9780a37b19ec379862d23aa1a8434f52399ac62514c61932118ca2b1496089431a8645fc762849b07be585c9f1816902f605dc63c8937169a2f6c7de98a51276145c0a39239202646248bd8cb30ea246f43a8894507be24ec0a38ec522fe5eccb50902b1fca5fa47f188130f9a227c72a93e5118a3fb28dec93513ae46f46c88fed24f233c466497b51caa0fdc745919d28a2508c7948f931a5e385417598552aaa4574aa48e45089d62964a2932122fe05a449b862d0de6630c0bb93e307be126c47a867b0bde475497e870d0e0a478445088a51ce21dbcc05881322e262949cf962311f616dc9c8925b1e4e58727c2d71d16c64acac61d8c31d9e3b2c7c2893f126647fc4a2858f126a61e49b5894530f205a42419687304660fa9b5c9370de618b4c65946d090a4f8c9b59823307d53ae4a28ecb1d9e610c251830d126e1bcc31698cb28da4f8cb2f51ff928a24ecc618ecf1d963e1449f893323fe630c49f858f2c3624d28ffc9370de618b4c65946d090a4f8c2c789352dd647fc87f8f7b121a204c3a794eaa3ff47fcc11983f8e9e60fac61cf85128a24fc49992f510261d3cc618e230bde24d4b75829520a661e4c398f5d06e63f44bf48f35028260b4ae2882b29dd3d764998935127e2514c3c84ff24e963265a68fbd126e31947e398c8b1873e143a78945126624fc1d6893b0cf624342f789352dd6630c1f690ff1fa201ec7bd902b1eba1f3c86284ff2479630e499932131863e1449b893b1dba17bc49a89452dd624fc9d2893b121a19ec3a7881325ea25148e3837506e63f44bf48f8923024e542e2918b2cfe3c4cc6397daa38f13fc8e353a5928a24dc31686f309460c347b78e7125fa4782c61c93f0bde586c49a525fa4be4d127c2c943128a45fc9f18169126e1bcc7ca8945128645fc762893f247232d4499932122a231944a2894322fe05dc5ed8ac5258205a45a68fbd2ec624fc2f78935283e2b6c7e3968d2e9256b484589370de605ec7628fd127c60f7c6b183ad220e24ec5d797dd0cf63a1463698d32d3602145b18f5b318234bc97e94971f0a4d1463c98c319023ccc6788fd3199232f466893a51dbe36427cacecf1d9651b291cc5ef126a05a449b817b07be126c990893320a63ca47f18f371ce217d497e92389dbf17dc76f52fd9d824bf47ca5321928a5f2499089330bde24d4b9a893f20a63c448838ed12dd643fa768c933126a0a5482989370de6250c97a874f10261d8c45398731da241c41b997e90ffa591c8ba507189fe49d2b23d18b2c8e3c4c3ba90709da348fc97a84a31da205ec9c54ed1a47e414c80a5321ae6a24fc78889431266441c3b188130e9e4c84768858f2c8e24d482991b32d6a0fac87f950b26495ad60b49174a64324ccb9a893f220e4c841f583ed0bde24d4829950b264a43fa994d5a326514c8678889431ac61d3c8c992f51b2205a49f6973519e232d449f8ac525823f04499910730e64214287851519924c844a1874f10265ad40b49174a64324d4a5a82952faa5d145ed9763259a4c848c584a3092a584c63c914316c646c40da97a9274e5c74b4697492c864b5c84592dd26a662c4a6b97d119aa33a4abf8f572dea3dc4bc39409293637f47c0532182d245d29a9c9430e9e584c3598f88ae6b5cd48c5893b1e22250c9a997c70c6e53bab9ac93b1e22250cb9a893b233e2ebc65a8f11158a4b0449993ed26423b342c78af116c624d456d94b52f525f54ba2971d17b65d8cb4697dd1f0e4384ad7908b127633c44a190e71a822b1477493531b2261741e98d2f2d7e2d3c76e94eeb0bb05a48ba5735926e1bcc3168edd30ea24ec409874f26a6243479585c50f995afe6b193ed175e24ec65a8fab18de41d4afa98432d7d4c860b4893b0cf624fc7888943220e1d3c486926d269a4c8495083d32d82429cb9a878111623e4431a8f2f30ba3e0c45187e30fd2254c9a886ef0b8a59b2990c16922e949b649d867b0b821b149365001a9363e02b5ad18b2d6a5712ab8c90d0b8a3e22788c9451e2224ccab8893b1c461d8c34283df093624ec0a38517220e40cc2f79001264253bc98e89351ca245ecbd991f7052a02347228f2d243624dc04290a31c16450aab8c93f10265842788d7c91e213d0637787050d823d02788cee9128a24fc788917e9dd31d8c9908ee92ae13c461ef81751e21533e83794ce9e2305ec9c55683ad065cf2774c83329dd55c633d88e329c95d765628fbd1266507c7e397dd2f862f6abbcceb71d7e5de2bd6c937169a4fc4bd6581dacf26072866d77b197943665b59428afb724ec4869370a287441c7a7946aac8f462c2518796acdb250c4868945269a3cbc853966d0c6e591c8ea58b1976262c449d5007a00e4a648a155079f8e50b4b8e558f824e4a5ab67d4ad286e5b3c9f68b4d1f8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x507c2f78adb1f8e5a346a08d631b22439c63297e719e23b1c97a89470bc62b1483d941f0bde2b6cb758c652fce61e4be192f5128e1dbcbff93452baa32d4697876b169a3efc7de97631f8e5a346a08d6318f236448738c6519e22f6cba495ad21165f549b08b6331922ec448685c51f115f565a68fbf1f7a5d8c7e3968d17b65d2497a89470ede5ffc6978d630de631e46c890e719e247545b198c9176224343578f889d8f24fc659919d292a2ec45dc8ec72f862f6a990c93b121a3b74b3f85c50f9953ae9bc8b6329d62d3440992f524ea24fc65993470ffa4c8476e97d4a6434d1c8ce88f5052a4bd44a393950c5a1bcc4098d9121ce33c49908d2f1cea4f2c8ba8f3303da023c7aa93551e5647e47a7900722621ebc7ed54eb9276243476e94eb127e3194bf38b4d1f7a507c56d8fc71f7e5d8cb4693892b5a32d484593952dd6358c6788fd11d8234bcc6a8bdb02ee45d41f590ff1ece61447bd58d5996a31e46328b4d1f7e3ef4bb1968d2712596c5d797dd318a31b4c6a95f4a9d74d1cbeac5f51e554c867de941f1f8e2ec45dc8fbf2ec65a346b18c652fce3b1cbe18bda9d8f5d24c578cc91eb1525676e97e2a2af1dac95090ff1e6659fc9b091f90c6e3d3c8ab55d58c5a204c4a388f52baa1ed494c9494a2af0fac87f933b011e01e48ab84cb222149d6b758947272a3f44c3c84ff24e941ee2f789349e433c8483d538992762ebc8cf9388a4730b24a8f540f8092503a74ac475092a4802929c4790a0a0ec492957cf95b62d8cbe94f738bc63a02854c3ed215158e6bf4917eadeb5cbc9ad8f28adf3251c27d96f8ae3f2b14bd45723a68e3b74a775209926a507c56d97a91db15be64a390232df238b4b975485a90a59e2bacd5472a925d62c23d053075a3f8cc238f28b08343fc8ba53db96c652caa9dcadb126a5b04a9d973ca54b4b045b58e2f2566541c952553baa764c1ab24c6352c91580e9f896212c054b4e96993db2add391e578860d15dd3d66ad78ecb21163d62c21cbaf127631e4b60973d2a763eaabf5c94109f65fac7a94ecb98f2535cc2d56c198de3204aa2549789f6421abf5c94109f658aa9d9d073276560ae377982aa5fb3ad4b715237978e48dc5e24eb79bea37cc89b4eb59d6a3adca554ebf9d7a3afca5550b39bd637b489b4ecf9caa4a2a942c94711c61a148e69285106653ba9a5c943128e473c9a595a922f5616ebe8907331a53a06c52894711c61a148e69285106653bac2bc3111ce138be7178fbcb14b17bcc525603ac064fdac52d8a503aa615a895c9452dd644aac2bc94530ae24ccc5289352dd63a04c415857b0ae24ccc528935128a5bacc41c93f03c23f44c414ec1b1b64f2ac2bc93b0bea204cc2b86f3126a2514c5289332dd63b0449998a5126a24ecc2b985b128a5bac2fa88f5102618b4379917f1d8a0f7c24d93e32c3e3b3cb1181e32e5e16dc7f193cb1e6e3cbc8598e7125fa5faa760c9431dba4d1c79593611d821634a4b96c125424d14188972ea5fb1dec97e4ecf9d9e3b2cc21585b928a5bac4a281e103c644ae87f912ab0af615c49f89372c3624d2c2bd8a52f9207e463c8adb158a24cc96094b528525d8cbf6985730b6535c7e092cd259e56bc4a2893702d24fb45a7893b233e2ebc49a941f18ca00f42418e4722fe610463692092942250c64093bf03725c8c8a4973d2ade4e9c97a8b6325be3644b8f96e319e232fc66b8ce91ac62514abf8f572dea58e41e983fb196a3dcc8ba54ff901653fab8fd2af2e3e59e283accc920ea32f466a97cf1d29630e664962ca37f3aec75a91beb14b62942c798a51d9e3b2cc618933126a48e47639239158a4b0449994b515b650a4bb18935314a3b3c5bb8eb51d6e52acc61932122a23194bea8bdb128a358ca7596eb090631e487c92d716c65ea4b8e968d2e92596c88e983f314a1634c619239268e251424190f91d9e3b347a085f51e565bb431b890d10265f1cbc188b3116244543ee989cb07f24ecc588c6d19025cf4ab7983f20a632cc65e8cd719e24b8c66497cf25ea3644bbe583f928a05a424190ff2d0e608cc1f4ec7926e1bcc31698cb28da25142428ec71eaa1944b7593471e563ccc87f9345304660fa91cd8a51d963b3c4a19239308724dc379946d1eaa45fa91cc945090643e2c52c5ef314a24ecc61923926423a049a38c791ac62514499915118ca2b149609107126a2b6ca5a941f2dd60a54a148cc9233a4bd46c89843126e2d34379862d2cc25b3cad6965b30e60f7c1e983eb07da61e487f8d2f2a1632cc799920f21164d8496e92fd24d2603c89b97d119aa33a497396f519e255fac39d32118ca630c7408c79314a2b6c4998935283e2b1496094b52852610c5a696612d9e596c8a895ad17623f1c5dc89370c5a1bcc91c92f51b224674664893b1ac62514c39817527c6266c0bb8bdb315e31b49df8c8125ba2d8c97e8fd323c255bc7388cd51fc633a46789053011e55fcbd98f5731ad61ce499932122a23194c528adb126a507c56292c1296a50a4c218b4d2cc25b3cad68bb11f8e2ee449b862d0de648e497a8d9131863a048ce893b052a4d1c63c8d6322fe45d48c585f526c22d8c97e91e119e261cc5ed95a31f7161ce632965b0e9e33245d8893b315e31b49df8c8125ba3f4cab78cd519d255fc7ab98d72dea61cc4219736b087) (ReplayFast.packedGroup 6 0x40aca5a94a6b13f3ad487a54a7add63cdc794937b127e0eb4a53989f010a490cb7a924104260e8c1ce910ca96b24fc03d8f7b06ea12f49335723921a59fc2e28f88abaf47e489892f5128e3dccaeb89cb127e24ec70896eb20a64d3aaebc5ef12694d3e49d8517269e3fda8fcd13124fe4bd44a38f730a7653a4316874f268e17d4795936123f218ccaeb8c652fce4bd44a38f73139614ec898849b0bde24d4a0f8bdb2e462b6ca5685e3158a52d4717976328f25d243b7962f169a24ec5d88fc7177262bc83d92f5128e44c42f789352dd61bccb91893b1c22051c47a862d0e9e204c82696dd1e6a3b0a83dcc79196652bc83d919d2b5a596c63693bf25be3204b7586f311ea49fc6b1862d0e9e204c6c88cf10ca247e4319887710da56fc5b18df70ff2589465e8ee519ae52ac674957f253a3f643e6939120563e54b598791057e5b427eccfd92b763cbc98396e2a0f7467463295ad18f2596c63693bf25be32cc64085ef0ede5c8c49d8adb1762358c97a8d9121ce33c483d91f3254a50baaebc87710f257da983d621260d4a9623d8d2ea2634bd44a38f730a7653a45ed89cb1ac61d3c4098d9121ce3194bf38cf11a8244c42fa9355254a24fc65a83ad0bde24d456d941f2dd652b4aeb890d1dba2d8c795965d16d6549c79b9429158a5d8cbd495072d1a5d24ad6908b2db24a9497a89471ee614eca7485ef2bae3b7449a85f51e564ddc79b890d2dd624fc4e5905326763ca40a09063252d5b665d797dd18da634ca4a8cbd251e34bc424925d010a3d3cc60837509aa3f44bf496d8a92b31e46408ac5126a586c7e95063928e384449f83ad1eea08347c484c520c5575e95295d6aa5f24fc4e58f75098a4d3a952d2f5128e3dcc29d94e9226217d49aa8d4117b6358c31686f30e9e204c63c8d9118ca5f9c67888f5233a4d1cb9185e30bde1ff4795936112762ec4562893515b647e43198b631c224b04a5a97a9283e3d3c71796cf254a56b4b2d8c6d19024efc8268cb32a5e4b7c6648cd519d255fc94e96fd291633946688cbd1fa65cf40b49149036241228f9d19d19923d62826c93b10261ec43df904d25323f6c8f95131a2621dac3b78d4125ea251c7b9853b139618b440988f5292a24ec2f789352dd650d45a681692b1e611c95386510cb24d84af18f33266a4dd2953cc652fce2f6ca4a92f50bc62b14960876b0bde2b6ca5a94292ec651e4ba495ad1966422c63c965b126a507c379893b1762467447a8d630c5a364467894ef0ff220b48fc863316c63b94a5592a52fa231b496f8c812e7a32f466b8ce92afe4a74b7e948b19ca3324668543598f2319497a89471ee614ec5ed94950bc62b1496085ef15b652d4a14976328f25d24b2d97e72b5a24d4a0f893b176246746a08d911f8e2ee4c578c6d19024efca1a8cb3295e4b7c83d8651254d44c6aeb890d1dba59fc2e28f88abaf24fc97a89472bae24ec8298f731c225bac4e581d53062050494b820d23ee44c4ad49850b06324fc1d68fd13061575e2f78934a69f0dcc49d81d51fa24d3c0a0820d23dd4cd69bd93352bad563e0f5958ea0f732cc2f18ac50ed62f6c6b1862d18ca33c4a77882d23f218cc5b18df7197a335c674957f253a5bf4a458ce519923342a1acc652fce4bd44a38f730a762f6ca4a85e3158a4b042f78adb296a50a4bb194792e9256b463c965b127624d4a0f8bb11f8e2ee4c578c6d277e3204b758d630c5a0eb48298085286a19449535435a5ea251c49d8e110bc62b145d8919d0ed614ec5ed874f102636448738c6519e253bc79a882d23f218cc5b18fd11e523d3c6fb82bd2ade4b7c6648cd519d255fc94e92eb286a356c6a495051a5e13e41c987e1209a4a64b924f73a5ea3dcc83d96850d021a0c33d967f1276388cbe6893ea0f74bd44a38f7322fe3d540bd83df09363b1493f86f30e9e204cb4d907b2baa629483d95d525ea251c1ef8ec524fe18b43a788130ffa201c740878f10ca58949a283111fc64c8449d808f21a5629649f83ad1fa23b04c5287950f1e49d4459886512761c148ef83111e154b969f892e4a3bf18b4738989323d2477c47788f126f64e041a058a58bc66292aead2f5128e45fc0b48f5502f60f7c24d8ec50e9e204c3b792931ce25754379862d1da649fc3a7881311ea59f489e88672799575649f8ec31276243476e967f0b8a1f3283dc6f325ea251c8bf81771eaa480c49a4f738e9e204c97a89471ee641ec0b495d50d021a0c33d967f12764de48ba94eb30f25f3449f54eb8bde24d2aead07b2baa41ec0b48f730e9e204c97a894729d641ec01e81691ee61bcc3a7881325ea251c9a396530c5a4bd44a393c51e2e5bac14a91569e2f17bc49a5653a6f21e543c78f1920961ff49ca965322ea22cc98e8f17100a0c441898fe326763ccc994936123aa3c84a8593389e433d6c950881325ea251c49a87071e4245c480354eb927e53ac9bc917530f217bc49a55d59276178c990893f2c363b1e2f78934a6433b74a4a97cca9d74bd44a393c530f217bc49a507b9ee61d3c40992f5128e41ecb7594eb2d0a1a04341867b2cfe24ec9bc9395264253ac34086832cfe5f32990c93f30f24e2aa75c5f70bc617bc56d907b158a3dcc6a0874f10264bd46c8894721ce53ac3a7881326424bd44a3876f2ffe34bc5a68fbf0bc62b147de976320f6)) (q (ReplayFast.packedGroup 6 0x41d4697984325262b1440387fca9fb5fa40ba92f512860f7cac796eb093653f4ae792f51286126c1ef94fd22f63324ad48df31bde5d1c6fa93a72fd23ccc0ba958f2a16204c0bb8bdb2d3a2d347df893b0bde2b6c7d997632fda5d2449b8b632fa61bcc33d969b1eaa5bac6a18c652fce33c447a94052e9648446c8938b0ea232cc3e687d5237a46dc3d79130ab9f24fc1d68fd100f6573aa7ed7e91e6605d4ac7950b18ca5f9c0bb8bdb2d3a2d3449d85ef15b63ecc49b8b632fa61bcc33d969b1eaa4bd44a183df2dd6126c6a194fd1e662d347df8fb32ec65fb4ba4893b0cf62ebc49b894307be587c799881318f23194bf395ad0cf618b4379941f128633c43a884112d4224fc65988f5233a383c845869f19923834c6785b925ba46dc3d78ac51f561ff4a5996c11ac65f8c636907521463642b0fd273280a24fc7e897d72e964e2aa7ecd512422484c3a895a929fa33244098bdb169a3efcbb197ed2e9224ec33d893719e223d48ce87cd2e96587c3ea91bd1b224e2c7d187af196644c2a7ec93f1fa25f5cba5938aa2635c743fe97dd1ac64a4c89854058a2656a4409870d0e0a24dc31686f300f25854a8d94050ede1ff4403931d0ffe2014a219893114253f47f3917111364b22a02c8132c3e23d4ad489370c5a1bcc1ef8e7131263b4c9d69623280a45b4914827b07525efc8f64e0f8d421a8c3e656a18cf63f4484297d72e975d2ca72569da5ea250c24d83df0a2e051c8bd91892b1e5a7440992f5126e1bccb50867b1c1e5a6ab50d2f51286126c1ef90132b1e075428b81472d4247dcbf48e5504224c22b4ed53f03aa0a544a18517028e5e3caa6553fa97e3e347964e0f8d621abc4a183df0936404c3a887ccaf27119422c894309360f7c28b814722f6462480981d5052a145c0a3849b2d4247dcbc997e91c8a392c7968e0f230d4f5649f8cb3197a3d2a707ce0f27a9563e2f78934a5eb4bd44a3958f30ce563ca9f969d126e611c84d893b20de243497a89472e7624fc02796eb07be0c3425190bb1eaa4d8ca1785370a665c0423b95a30bc653bc3a5973905124ddca30835905ba44541ab8fa9076a46a49115461ae7624fc1d6830d28c253bc3a58537121a5484b7584a3102642c4b2f893f09e24024858902b074252d492094d31e52020426a8fc926b6579c796565facbe445ab9cd521075a013cc1c983b22963e047e48f2901f23f74a4d807b1d4613c484e50bbad3a24dc84d893b20de2434b9d893f075a18b4379804f061a128c97a894721765a7449b909b127641bc486867b25ea251cb9d893f2a420eb4379804f2dd60f7c18684a302ea17bcbf4969b1fa2542c03d98db1eb61c14b9c941330d2229445097430a6e14cca7794c10e9647747c0813d01fe03f4a8d920b037a3904a4d98ab1e8e13c4c0d90211fd6518ab9cc93b121a24dc31686f31da65ce4445886d1e024e7c80150bba17658d429d9701302a568ca098f5b312653bc8a593e70e9652dab2fc39929f5426e97a8947126e5cec49f952120a65fa4c4058478bde24d2a9fd58f25ea251cc3389372b1e54fcc23909b1dba243433d919f009e507cb9d893f196a2d347df8d41061a128c97a8d91128e439c63297e719e2358cb2f89cb0a765c04a7497cf23fa53dc5ed942715b62d8ca098d2f2ec63e4402796eb061a128c14a90532c6248fc79491cb1fa23cdc15e93af104247a47954f91975e49b4bf697492b5a422c7c885f526aa3cac2f186e3158a4dc4a8397dd18da634c9478cbd2e464d9cc0e92af1e5d3e4649b94e9121a18b43798ed3302a3d6c7c885f52d7a6002b2fc9372b1e426c486804f2dd65cec49f83ad0c5a1bcc18684a325ea251c8ba965f213e61dc950987921fe49b4799807b2e72222c7809361127e0eb49bb8f74a55f588495751e98b8a1f32b9cd73923d1426e97a8947126e5cec49f893b20a60a54c3c804f2dd60eb418684a3213648fc8a58fd11e520af4bcf94611e5a023491d84bd1c55611eac79847126e3b74a9f96eb2e7624fc97a894702ea3f441d694ef26ee3dd2c23d53f2dd6563c49b973b127e4bd44a381751fa23d541d6862d0de60c3449d987920a65fa415e9341308e24dcb9d893f075a0c3497a89471276414cbf482bd28c25bac0ba8fd130f25e7c14a8f55009e1bcc22c967728da603c49d893f075a3cb40ea808d1c55611e1868937094639c4c498349291d54fe2f789349ee71dbcb17558fab1e3dcc49b90e9127d563e9a394ef10263dcc49b958f09364bd44a383df007a3cd4a9f876f1fc61ff403c931d288d563e7b98937090600f40b4881325ea251cac785f50bc6611cbe696eb0c6e5f1c8c5937d0ede0c443fe95a3263a4c9aac7c93b2b1e32cc63297e71ee62d3c7df85e3158a3ef4bb19479126e4bd44a398472cc62f6cba495ad21162ec46a0919d27da31e46c88cf116c64adcc588c6d31a6320496f85ef2a7632f466b8ce92afe4a748fc948b1ac65bf28fccce519923342c23c5ef1269563e7b9893725ea251cac785ef1269563eb7598792b1e611a7b9c5f725ea251c7b991f90d021a0cbe6893f0cf624ecaeb9053052a5bac1d6965926ee54ba898cd2f1eb1575e2f78934af9b59fcbe651f9a3f24bd44a38f730a76575cb80881329d23b74898893f075a5c8c49a85f51e5649fc3a7965d26f6568c48690b10f9a) (q (ReplayFast.packedGroup 6 0x632c3ca511fa5ea24dc3b188130de618b486187fc9e373c6c88f5331928652c4998539b926e160c9cd4fab969a24dc75a96211f565b8a998d23f20a64cc2c1cc94528e260e48e590151e9e40ac7098e8528655106042918f03f24e2a7d5c935283e2b6c7d597c317b5563e9f88fa31d7a4062aeecfab2d814bd697a8944af7324ec0a397b8a663250c99895dd1e515a7609e81bf29b94bd694292f512865a741ef8f731026549c97a89432d3a563c24d83df28820c44b75973f2d3a4bd44a183df1ee6204c3fe931d2b4600f499c573fae7e3ca2b4ed2f512860f7cac796eb283e3194bf38cf1126e2d347df969d12762ebca7e986923425cec49f8cb5075a54848bf941b0a765c046c88bdb284e2b6c5b197632fda5d24ad6908b282619446b194f72eea379466497f12b4653bc5628fc72fba31b4c69962d197a5cf43a391611c1a3eacaad93f12c424314b7a808509fe084c92097df05864432bbac93f12865484794807b1e663f44a858cb518ca5f9c29d8bdb1f7e24eca1397632fda5d24ad6908b15b6506c6c883ad23422ebca0f8cf1102659fca938ac51f8e5f7463698d32eea5cf48b08fab2ab6620c99e97051d45504e24d83df126e0c34a0997010a765cec49f95212dd66054ad1917925ee3ca2c34d69d12762ebc5a68fbf25ea563cb75941f18ca5f9c63c9869283614ecb808bdb15b62d8c7d997632fda5d24ad6965b28a260c48ce85e3158a3f1cbee8c6d277e32047e9956f25be0c446f48d9112860f7c6b19340b06337a46f39830a8a331e463298690a762f6cb4e8b4d1f7e24ec49b970115b63eccbb197ed2e92596cbf395ad16c6506c6c8881329fa2ebc97a958f283e33c4a28919d0bea178c5628fc72fba31b49df8c811fa655bc96f953d0ca24d84b6e8d630e8e48cc817553d8bea19ec49b853b29d2506c6c8881312865bac24d98152b4660ac7ad870d2a7a3cd4a3897e32dba3cac88388050e8e3c648b88e0caa7b5cbc2f1881319e23ca403c8cc919aa54f46b193d4a8a331e463298690a762f6cb4e8b4d1f7e5c0456d8fb32ec65fb4ba4965b2fce56b45b1941b1b222ebcac7941f25ea250c678893f196a422ca288d630bc62b147e398c52fba31b4a4a8cbd2142630aa28d58f2dd63ca449f8c652fce61a429d8bdb2d3a2d347df970115b63eccbb197ed2e9256b465a908b18f2596c5b18baf283e4bd4678987f158a3f1cc6297dd18da52546b19450aeeb32f4664962ca827504c8fe52f78cf624dc37991d51eb64bda919c7b11c1954f64a183df09fe3f44a9e9233261240acad487cd0fa21d443f097751d465e52ba1d37b25b561a6a7e92f522fe250aa7ed69d127619ec5d78b4d1f7e24dc37992f512860f7cac796eb283e350c63297e719e23d540bb81750bde5a6c5ed8adb1eb62d8c7d997632fda5d24ad694fd061a5cec49f8cb5075a54847e8908b2fd2542cc6d807b1a5e4bdca0998692e86506c6b1969f1b22530456291dd1f8e37c4aad97dd2e8e3eac63698d3251e4584b4154fd98ca5f9c0bb8bdb2d3a2d347df893b0bde2b6c7d997632fda5d24ad68b6302ea2ebc97a894307be563cb75941f19e231e4b2d94fd28361194b4f8d631b222b147e397dd18da4efc6408fd32ade3d2cc2b919d25be4d02c2bc93f196a0eb47e88cbd199258b404298c09e9705dc5ed969d169a3efc49d85ef15b63eccbb197ed2e92319463c965b2b1e507ca7e969f158a3f1cbee8c6d190224dc5b18baf1fa655bcbf395ad277e506c6c88d632b46204c0ba96eb25ea250c67897e928a2467496f972f199233549ea8f4b1fa254f49198cbf310e40acad487d1236e1f7cc2b5683ad0632f297bc9372e7624fc1d6804f061a18b4379989325ee4f9cc0891dd1fba0d7c903534199e2332466a93d51fa24d0415e87512f2a1f8470658579f564c32a28d41b1b225bac49f8cb5075a3f4403d8cbd31823324b1654fd82ee2f6cb4e8b4d1f7e24ec2f78adb1f665d8cbf6974918ca31e4b2d97e72b5a24dc5b186f30cf605d47aa862d25ea250c1ef958f2dd6126c67894fd28a2615cc498ed31eb223d48ce85f52e9607e41008d911992602cb1185b90b6e2b14bae918f1e5e31b41d693f1277e320465992dd3086358c83a4f599bce60c2a28d4fd2b1e5bacb9754fd926e5a740ba92f512860f7cac796eb09363194bf394fd1bce615cc1889370de63d543168ed3102605dc5ed8b4d1f7e24ec2f78adb1f665d8cbf697492b5a2d8c33d817512860f7c47a919d0bea5d2c6c8938b1992602c6599623211616e42db92dd2eba51447978c6d27e2358c7ac54fd82ee2f6cb4e8b4d1f7e24ec2f78adb1f665d8cbf6974918ca31e4b2d97e72b5a2d8cbe981750cf64bd44a183df2b1e5bac6a18cf12fd23ccca7e813d03262dd4b8e97dd18da4efc6408f7b18ca5f9c0bb8bdb2d3a2d347df893b0bde2b6c7d997632fda5d24ad68c792cb624dc5b197d329fa064c5ba971d2fba31b49df81a125ea250c09e97e91e6605d4ac7950b10261bcc33d969b1eb6467c7e083df2dd633c447a919d2e96364466492dd1e1632cc93b84131aa2358c7ac52779b22350c4a18c6524ee4b5470a8d2f211e03e407d91372e8e358c7bf4f7b927e32d47bd8fd12d423b2c04597d731b6104c89b974b1a5e3544b9e8d911ac657d27acccc918f232046a18cf11eb2) (ReplayFast.packedGroup 6 0x636e4a2893f25ea25041d6817b02ea3f44c6d82c11ee9636e4a2817b127e05d47e892f51282636cbf457f18bde5fc2c50c74f314147460ba8df31be237ac49a91d12fd14dce8dd93fb2572602c9b9905a9daf4e5476053db97b64f6a824c13b2092390c76b57f1926a251c97a8941128a0f4c49f97f108f60b24b7594d51fa15fc697a94931281523ea1698589c0700e4701948ea9db24fc040978f24814106c05905aa27744ec8584e53926a5f74be18bdaae1b4b846689565259a5c328a5c94122063cb48a58e5308b241028adcfb3285a456ab86d2eb2afe5c327c0c93f0faa4f347c094df29da24fc04083a320d153b688387951fe23cf4796839d29d951a6bd298189edf35047f4d5052e19480e9dd9874aa5b54b495e4fc39a6225048dd93fb2572602c7e19373a12e603e977950520ca3502c1ad089257234d49fd52279a6a46ea797cc7925ae41ccad65125a24a3cbab2cc74728014b2e9708cd12aca4b2cc3ad2eb2afe4bccb40905b1ab64bb695c92bca62b4c546ac4faf9f5e4bb2a82d50525d946eea828d4aa59b335c67552e199aa4b82965ccd519d54b1e96392ca9f833f0496652c5a58a4b32998d2c725994bce6c792f2a57f363c95f52bd9b1e4af298dcd9125e55d4e6c892beb017364495e534ba8964d2ac31d8631e5558160e996049e173c2c4a3537da3164df2c3dd87b128d3e968598fa4ae0737ccb814e199c3224eac15c67b305540160b49004aef31bccbbc5635ac6a25128cbd19712814f3e1e993ce9eeb3dd449f5125a24a24da754ceab1d5145de4719176a4a714d49295725ae4a24eaa46d48d128159263149648a43348644a05425a84a250ab1dd63b1289490e0f09242a89b3f1ca2652b583c24ad275cceb9301562d6c5a8eca9f8f3ef47e356d59d663aacb6a4fa79f4e484ac6ecadb169a3ecc56298dca2c7458cba94e079c0e03eca5f825b2635581609784fb04fa01e411d8222ae0737ac13e813300fe5c0aa6fc93501f6010c7c0510d80f244328b9c94109f60b2404291732cea57ec8f182131cde5794886570383aa13ecb8157fb9286129cbfd5745808646b4881515ba2b65d12bf7d08b25bd624e0be845931260cea7b0cf611f6d38660478e191fad3e9ead48fa7253d43be0b4829521dd4a164a389052b2d4bd697a85ef12694bd697a92852f9224faab9c5ef2b4657ca942d2850bc6586a7b2c51305323d92942d2852ae624dc97a97ef29be581432894eeac0b24dc4a296052e7624fc998893b20a648fc8dd86f325ea18b4c3a97ef29be596470888a72c16478401f922721fe3f447949835301e53baab9c5ef1269603e027980f2b46128cab993731e9e05dcc4a9203207740ec7965331a5ea24dcbf78edd29be53babf7c937128a5814b9d893f2fde4cc42f78934afdf24dc97a862d2fde194445388132dba3fa497a89370de618b4c3a97ef0ca2204cb6e8801128a3dbc29d893b0cf651a4a7787472b465fc40be96051d8e013c4a184a3114e53fcb4e8f7d05124314251894302fa5a7429985370ca2013c1ef973b127e19cc91296eb061a050c914833731154316251894302fa5a74b9d893f0ca20eb42998537009e0f7cb75830d31160cc419b92291c1a050c91281c70cd64314a7d84f10a1a49048bd97649fd31dfc7f44f7d927624dc8338f7d273619d43358f4f21aa420ca19890b277951a637197ee9edf5fbc4a2960512860f7c7b757efa5ea2514b02893712763b1c37988a70c5a478401f92272b4617bcb0597ef009e250cb9d893f094651a429b85330a7660547ad981128e25482a34d605128a250c1ef946925ea24ec7748763102624dc37988a70c5a478401f85ef2fde3b1c027973b127e128cc5f944102ee0a449cc86e5307148a67e887630bea204c79598bf2dba3cdc794807b24523f748dc84b71c6d489e027817b062e489aa90c94307be0eb418695211e5201eca60922923ba03fc07e91b906b20b0cbdf8344b0730d44c1c54418cf65cec49f86f323aa51047ad81753075581697a89370de618b4c3a85f52c0a4bd42fa85e3128a24dc379862d30ea229c88f94df2cb24d84bde8e810a76480c49b86f30c5a4bd43b185f5223e537c9b0960b30ea59644a288a70bc64d54bde8f2b2ae6533c740853b23aa3c0c409874f31963da4a7f928911661de43cb52898e9e1d8c40992890e2e4c047cb87951e321e3c80c90472272218c43a905d259158164a386852c093a063a7876310263a043ca87750ff9447e2f792f5126e1bcc31688a710261d8c4a2894307be126c88f90130ea2632c0a3851722f646242fa8935052a4d3c0be86512df64d84a1e953f297e441c79b8f3b011a5aa4b6e87952032434c3ba866b1de648d29a7d11f1286251449a94b125ea5f2449f9053052a0f7c24d90130ea24d3c49b86f3114e18b48f0960b10261d8cc6589432f9224fc4a298750cf63ba4c2491d50e1a4c0c3ba87fca23f17bc49b92f5102618b4453911f0ca25b7478d92f5126e1bcc31688a710261d8c2fa911f26c21d1cc6589452f9224ec76398750ca21b8cb6e817d0cf6250c24d893f0cae5a748e58f251e46242c9c98eff20323cbc7cb8f3f0b2e166c7ee92fb25fe19dc7cd81c72106464479686c92056407c93d83a32161472e3b188130eee4c0a78dc77f1fd14c0e3ca87971f2e4c0c78d58cb8f3e)))) (q (q (ReplayFast.packedGroup 6 0x34c46b192a3128a24d497a8941127e45dcbf88b63175e5bac5ed97b718ca2b6ca56941f196a34c40b481752d3e2d345628fb31f8e5d8cb4693892fba56b4c698c6d2116525465e8ec12f1d4a8eba785e319e22b148ad97a92ec66224bf693892fba56b4c698c6d2116525465e8cc925955e3e6b1894320ca350c6648cf125953b0649f941b1fa23b028bbd7f10d0a24fc97a8941128a45dcbc792a3224a46cc49a8f3320a617dcc1251b3a36614ecbb68837106a53ba8d9d3cf126a013c25191b327094496a749068a5475fc497a89410d0a5e3c480893522ee013c4a284a312764a8c89281772b460a4493697f30dd652dc833853b2eda20d4a775067926a013c0bb829120ce1a149e786f3271e437424293eaa24b5fc4bc794e920d152de49a8f3f0e8a52da9f5d3eb224941a62fa9068af1f24d48bb894509464bd44a097f10d0a4f3c49f89432f1e38440a395a32df605dc929903d225a5fec78281c1250620841da902b27423e9ab7dc94525ea2504bf88685279e45dc251978f127e4c6497a89410de624d434293cf0946013c4a196fb1c22568caf995c1028e577ca7485f5312a5fa4848975b1bda452abfdd5f32b82250c49a804f2ff6440c79695a90a224a7c0de8751200162564a181471e6e0b7c795929f0c42440cc4a960aaeb71a1449a89430946568c97a8941279e5704708975b2122023c1db83b52a7210bcaaf8511253e03f41a7964eaf1f250c49a9177009e2514bf8868512762414bc795a3304e03e4852902b0dca389ca805827a2ee24ec4a292f5128224fc9fe8fcf12855e3ebf892f5128225148bb84a30d0a4f3cbc7982726325fc449d89050d0a2514a0d91cf23ae24d407c94e922ee1bccb4d91d12b4617d47ad8f372abe3cac8158eed0d3a49aac13d7f125ea25044a291770d0a4f3cc13978f2fe225148bb84a325ea250434293cf0de6474418a847b23d95e3e49d893f25ea25049fe894322ee3f3c4a251d1ad363d6c8e85177afe245dcabe978ea2ef25148bb81770de63b5c7088813126a1d8cad185e3127e0eb497a89411286381c6f58df11be63cec04080f9262e483c8c2956b04ba441c01f94570dd6478477c86211fe253bc3a387949c0f381c76b8943028e251424d92f5128224fc8bb925302ee5fc434286f31c22204c49a87632b46178c1d693cf0dd6470429c825d1f16250c24d894122064a7c72887512b521444891904908ea526c9159251007e0df4bb551c1926a25148bb8ed702ee4702bc7c5f520d35324c124e079dae250c0a3894525ea250449f917724a65fc43428e11126a568c2f183ad279e381c04080f9262e41a412c8271072e5e3c28d94a927424a42703c7632fe2204c97a89410d0a25149e7893f075a178c49a95a31dae38448bb8943028e126c0bb8e070a7209747c58943093624d449f894122064a7c72887512b5214448918f8101fe03f477090489c0f25148bb97f110264bd44a08685279e24fc1d685e3126a568c76b8e111286051c24d925302ee381c4a1849b0ec624d449f9103253e39443a895a90a22146c8918e9529363e027c5d24900863e2c9155049a09259328bbd7f129d245dca6485f5304945de8bb8cb518f2464cbf885e3158a5a8c96b908b17b61a1476b8e1115b652b449a941f22b65d8c40987632b4624fc1d692f5128225149e78d311286350c8328cc92ba233c46b18f491bd637c46f9954b241e461496e9107169a55947e392eb2d1a4bccba4905b257a4ae46ad96812afe4eec765958f27b53d26bf88935128a3b5c97a89410d0a4f3c70891772ba2250c6b1904f100233c46648d4317b6507c56d85e3158a456c7a494ad196a5684ad488ff120a23dc72890cb176250dc881974922c55686bf889451dae4bd44a08685279e38448bb95d11286473cad091032521563eb10958ea52311ec94855d19286051c24d8935127e0eb426190531cb2133c26f91892fd2574416494ecaba3250c24d814722f654fa8bbd4e922ee57442fa9824aba345dc5ed97f10d0a3b5c7088935283e2b6c2f18ac522b624fc1d692f5128225149e78f49295a32d44a18d43028e33c482788011ac65744ad488ff120a23dc72890cb176250dcba48cc922c65d82ae8c93f2fe2251476b917712861a1470883ad239e5684ae880811ff1574634292f5128224fc8918943093624d440987632b460eb49e79103253e39443a885110a363e0407f80fd1dc2629abb0d10301025d848345163a5ea25048328c7923262b14b5192d721162f6c49a941f15b634c48778b4d31ba3b2c9658cbd16c6458aad0c49b126a43bc0a386f31c2224d4ad1804329be5bec3a394ef0c426254b055177afe23b5c49f894529923fdc4a14ed7926a5fc42f195a3127e0eb497a89410d0a25149e7893b120a4ff476b91d722ee05dc2fb85f51fe6250cad0825d2ba211ec1649016ab43250c24d9174a2ef24ecbf88ed72b2a1a1448291d7127e4bd44a093fd126a178cad18945279e53a42fa8ff3128611ec1649177252257ec2168fdd010a084c8b55017a1e6405a6fdccc9259561d696f97c125ce61d2c6dd2ed20b53b5e49f8ed72fe2133c72c98db128a24eca648943126a178ca0d92f512824ff4ad183ad0d0a4f3c85a808521423f446fd94432b4248b407c91033026084ca414ed7928a5fc497a89412992250c24d941b1dad) (q (ReplayFast.packedGroup 6 0x19ec94987fd100a1ebc3d697792bee22cc458982322e21c14b4d519fafe24a8c49d951525ea250499792f512825fc44a292a319e234c48ce83d32f9253648a88adb295a24d4a0f85e3158a456cbb197ed233e14ec5ed97491e5e31e4632965b12762d8c95998891ca631b49df8baf292a4b7cab28c8108f6569cb7590650e9e204c6b18cc921624eecabf95052636416cc0592b91ab646ec69a908919a23f4c7b996af0ffa433c3d787ad197a5de4b665173999242c49dd90cf2afe32f4a828cd12636422482d8d35301646ec9fd92b8aa2b17d4473957d2a293f4e63c8ac5175e25047e98cbd19660eb4164948d22e5467e56d94ad126a507cbf892f5128225142f18ac522b65d8cbf683d312765f2423d95a729b231e4b75915118ca33c48cf8baf1026358c8ce8d31200a4a4c762917f21c22d343fe81771e5e596c7e3880917b6394c5b18c6d277e3204a4a8fd325be45ccab297c12afe3f0cbc58d34a5474bd4bf88945126a250c4a083cb29b24a8c9429317128e126c23d86852b4e239ca5481472696565c9458e51085e3f74b9296eb1f424bd4bf88945126a250cbe48941079653649519285262e178c6648adb295a507c562915b286e2ec463c915118ca33c48328d431ac64674698817702d22f6cba498dd1e5e596c63693bf25ba559497592f320b64af495c8d5b2d0255fc9dd8b6329293e868fe83111f26606484083bb1f42150449a808f1fbe079cab38e990a7a3a7c9825203aaca480ab92c147052a250423d83cb093645d48f681751fc6023cb925317afe225144a192f512820f2cbe4847b126a4a1495196eb262e4bd44a08943126a5ee4809979312894c5eb1a8311262d404e76293caa50b4a8c97a8941128a5fc44a183cb0936204c49a92852312404c3a885e32b4e42c4ba790ef2fe21f8497a8941085a19ec0a38945126a126c379969b2a9a54fa877c937266658cc8778f731fc6440c3fe88091ff55d3e35786b10f994a8e49a894512864bd44a083cb2fe25f2423d893b2b4e2b6ca56941f0bc62b148ad97632fda4a148cf8baf29b231e4b75915118ca33c48328d431ac6467469892a328365d3c8028ec5252643840bb8b4d20663cbcb2d8bdb1f8e20245b197dd18da52549df8c8125be3f4cab292eb22e65f04abf96811ab64ae484b905b2e324fe469a908919923342951cadb295a24d4a0f97f10bc62b148ad97632fda24ec9428baf128a4bd44a0894307965f24a6c8c7922a231946788d63233a34c4951853b17b65d245b18f2f2cb64accc4497dd18da4efca4a92df2aca3fa4abf8cc927754a8e56d94ad126a507cbf885e3158a456cbb197ed12764a148cf8baf128a4bd44a0894307965f24a6c8c7922a231946788d63233a34c4802917f21c22d340bb8f2f2cb63f1c5ed8e5316c631b49df8c811fa64b4c66492a2a2e724d465e8cb31fa245caa4acc6518da31e4b2d8ecb25a652546595317af724cec794812b252d4a8e96e93bb2aca55fc7f4cd311282250c6a190651fd141a627c91e2a2ef3d6c14891d4abbb2d345ed93db16c65772b86d7132e1960d6970956519a24b34abf968125de5c3498d8d5320b6224cc0595c330695fc62f797f1126e24fc49a85e32c355fc62f797f122ee55f48345177a2ee24fc1d692f512820b244a1893525460a444a28177262e380c0a3849b2fe21a149e7847b2e6644a49fe94a92306097c9005733afe24a8c8bb8943128a126c97a89410d0a4f3c23d893f05920eb449a829102ee4c5c70197332b464884afd842d1fba48042f1825d22d54c5e49a92f51282250c49f82c92fe21a144a293cf08f624ec9fe9221085a57ec7ee92a302ee126cad183ad2402178c12e931721e64552951c94325ea250449f917705920eb4bf88685128a4f3c24d92a31c2252fc18695c11eee55cc7e79669302552fe4a192a3028e5fc43428e11128a126c97a894108f64f3c49a893f297e4bd44a0893f0a0e5fc434289452b465a7c0ba92a31c22250c97a894122ee11ec9e7893f05920eb449a9245244257ec2168fdd1c324bd44a0893f22ee0b24bf88685128a4f3c23d9245205a319463c8bdb15b652b40b48b4d1f665d8c49a941f2d3e2b147e3968d2e92596cbdb95ad0de64f8cb7581751d825a6c9518943075a2414357982b0e1a565446f88d92dae4edc232989329463ddc7bc97331e3a3d8492053b7a5ea25041648685279e11ecafd92211ac64d146788fe319924edc03d94c12a65386670c8fe329c6084c98b54bfa4025d3c8fe95a7062252fc894850529524d2c728842f1fba3d447d085410a7a3a5cba254bfab4e178c0a397f10d0a384424d92f5128211ec9e7893f05920eb449a8941244210b4afd8fdd127e52fca1e953f2e6646b498b92411d2e3a4c7249402ae8b5d148464e19927e0eb403d94b92982499cb4b8e18a547250c4a2849b25ea25048bb847b2fe21a149e78bdb20ca350c49f97b718ca2b6ca568935283e1bcc65a8d31175e2d8c9518f5b2d3641fc6b193192e9e2b14678915b2f526224bb1968d27125e5cad698d318da422ca4a8cbd19924b2a951c93525ea25044a1893f05925fc43428945279e11ec49d93fd244210b4afd8fdd075a4a8c7e780812b46490470f955ea54724d497a8941128624fc8bb97f1128a11ec5b18baf17b641946a197b718ca2b6ca56941f196a) (ReplayFast.packedGroup 6 0x514e5619452a38b47144994f6f927a05dc4a09415017646bc7b751c5901a413aa29d09528a62e6c5618b4d1f7a2e8c49b91c531b23af4b0157ad969a2b0c49997ad31b963665cd8ac3169a3ef45d1893712664254c6c91c4b15362a4b3c53bfa0b25722c25cadb126a2b0c9608b9b258624cc85c984b277e456c91b970e9c7b38f449d53c38852121c9e1576f928a0f2ca7b51a3a34624f2bc8c9052f2162e64a0847b317142565cd8b4d1f7a2e8c49b944d1f6a592ca328b9b238a592c771cee32c05627e859989e9e733ce484a53bfa5822e6c96190b930964efc8ad514797362b6c7d98ba3177224d456191472c965c1c79f968b2ede3f128d1c27330d9451e7d98ba3158624cc5dc964b2e0e48dcc6e52fd927a14eca0a58759a624b7cab28d4112862504c3a93fb25fa451a8fad1f5128204c48d19218a6e734c46b1937319e23f2ac6dd2c31f8138867108f2ca12b42cc84a53fb9a622504be093112afe4224b408d3525de4fecc6d5273a42e270c939575f9d5e1a4c82b4f3d8bc2177c7f9520d97362b0c49996e3241a3afc79e95b12ebd41e683c8946a41b2e6cb718eb7216644dcb45945322b1554649d828d039e37c46f9955113265b6a84ad6e31736451c84a8e2524195e56af69794b0b731e4ba4965b30b65f44b25923722913cc6a378f312c895e56aa89136ad835b0465e500ba01624f287ecd51298e0fbc11e90fc9edf4cfc0959582a7574eac974530d90525712a3ec37306ea51f2906d71b1dc659e2976c93d04e6073c14694871ebe470a723d76f1c8e43d2c4dd57f1eae4224bab989b25de41949798d2f20b64bb46ad90e72419621ec559886a76731e49d99158a2a7541497790e71a8563768a78fc4aac74194ab1560f9ac6250469883cb20ca47f4b0798dcaa8b5cf4aa291532cf13a9e8448ea72a964c3498755f7acfe57da9dfd76f2d15637665a92cab13755fc7ab8faf2eae4bcc6ad92ed20b55906b208946a2a3251c48291cea8f3251c48291cea7934f24a3c5779a57a416a901ccc92ab64fc48a495c324054b2e63c8cc9259554b649a8adb283e5132901d7d124054b2e6368ecb19024b849659565197a4bacb9e92f321663ad482d90f52a59480e96e9202b1b74bccc6d4ea99d523caab02c19b22e954364a284772a1957fe48695fea98b3e8cc2c555da8865574a625569815e40a2a47d48f1f794ceec2c97f4ae071c243888952b1535c6cc548ed8a997532cbf889452e0624ecc50933aae0724f40f49636a6775fc449e89450a7605dc8bf8942a713251429d894525eb05dc8bf506d8fb641b2b4ac943028e145c8c4917b2d2957fe3a788132bfd532ebf8893d128a5f0c49a52a3872a0e6c4a851e78d86479a906cd431286356c6ae8d511aa64fbc6a3844124195fc62f797f12546532c97a8941265e4e244a292f512820f4c49a96eb267605a4b8191971daa55a4b0291f4a6772514bf8973b18f24bd44a097c918ca4cec29d8bdb2ef22b6ca568935283e178c562915b286e5d24b2d91511e5e14dc29992a331362ec467896eb27120a541e988131ac6467469898dd18da4efc640951319924b74ab28f6f19660b24bca8fd10fc24a64b7c4f6f83aa34c44a08ecb277655fc9b98d352112334465e973d191a42cc75a8e09228e51fc7b753739a624dcc4a0533b928a24d4b7592f5128211ecbf8973b27120f4c951874f10264a4cbff83112676568ca649619302a2d340b49333304645d474a910722556056bf892a310264bd44a0894507a64a4c3fe893527125de4a64981519925bacbff8311267653a4a0f8adb100e2b148ad8bb12f92319467891512e7631e43a78d631a6259847e396cf17723cbc84590b726ca41acad4929917b64f6c6a093cd0fc252bc636954d190250c4a63970cb02b46dcc0a89092229441e3c784a1011e441c84980fd01fe526c9e9957ab02b20143ff91b7219623e488a54e99966433c94c9084aef3251449a96eb25ea25049c492a30e9e204c2fa97790a76178ca7495a7302a578c7958f372a2a2d34999803d26723ca2a8ad389128a24d4b7597f10bea5de429d94e925ea250440992a30e9e5454c0a8f2b1e6e4cecb6e890d052a569ca6f8b630bc62b145ed95ff2f92319467891512e7631e46b18adb295a507c8ce8d311f665d8c7e3968d2e923cbca899469303213147e88e15199256cc8588cb320c252cc3f0908b18da3b2caa692dd190244dcb7995652e7a45cac0ac53b0ca25d3cc0a5779afe24a8c4a292f5128211ec1e99778a7134e2497a932f12814e269c493ed15b652b449a941f2fe24bd44a085e3158a456cbb197ed2f923194678894508f64544b9d8c79233e3504951893b2a2a1d3c409890d2bfe2ebc1e98d63233a34c466497790a6614ec29b8bdb2b4e3e14ba497dd16c63cbcb2d8c6d292a4efc64092df27765594abf968125de4c6c82d980b2572356c6a88d53228a531c84a97ab089a599475a983519665c4a9c4cadb295a24d4a0f97f125ea25042f18ac522b65d8cbf68b4d1f8e4e248a889451ca656bcb9d8c7929ae5f246328c6d277e33c423d919f1a824a8c49d95150e9e204c48695ff175e0f4c6b1919d1a623324ad992dd2aca5de429d95dd16c64b4c9dd957f2d024bbc98d905b30164ae46ad8d511aa642542268fab197e60d2bbcc74f102642c4b9d86f3121a))) (q (ReplayFast.packedGroup 6 0x4b12c27d41f27555e668f295472f315c568a49714b15f6344c57984f2e0d5c7675b90b32d155e668f297991fb5457e9dd9789233a457a958d2b1261e3894b1090f52625439665990e4ad4f592cb5351d395862d8ca4789332efe474cc68556f98f255bc96e9073a0e64fca7edcc792e2e3f6abb1d2c122b65d8cb8e942d1f8d4346ab792dd27e6551caa490d12c953aeebcd90ccad1b4674b4650e5a1ca3aec75356c198f25b02872ccb3127e42248728ea798f23a9ab61d0651a824fa28b3d68125de4c6c82d980b315a607c6a993ef22ce4fa2820d8ad2ea641027edd1e520e65dea8e2d73d20e64ecabafd71320e643328afccb52e255ebe0bb97aea36b4fa4c0f51659aae4592b5bccc92d6d5eee49c8b6327da5eeabd8d7b1236a4fa27d6cfad255231bc8af4eab928e3aacbaf548fa582523c49c50d9927252b486c581f9aba607a8b2cd5d22c94afe6ad92beaea7356cba950979ab6425ac56cd5b303d4b8669b8d46aa6331bca98531b9ac64c6a979cd6325e54aee6b192baa23b447497056b7ad6e4b82845d08b25c14b7688e92dcaadf5adc96e52dfa23a4b7ab46d6b725bd3f1e7e3968cae3b5c74b46577baef655ba9d9d77b197d5cf6b9e8cbe9e7f3cfc49c530ba6164eca9dfd3bf128d6226c4498acb1b363644a353b592024ed2c58c5ef12793b6676c8938a15337a48545889a2b66222bbfd15b16c64accc44977f127147ae9678f2ea89b5d24c358f2eaeff5dfca16944c9e9f3d3c8f556ff87be5bfa9d5c939128a4eac4a198b122fe05dcc3f8932a7572514c5889330a76178c49e53c3892e0db49e1541788f63f8ca0b4f0fa06a24f2c58d8b10bc624ca81fcac3169a4adc5d88b9b207d4a8e95192409e7f24ec0e7828b028e3cfa972cc7925c93cfe79f9491290240ac7875271928e20c49384f5f927224f40bb849b22ea0f847af52e5a5ca4ecaaa8cdeb2aa162c649e8943128e24ccc5885db126a54ac4a2876f0ed656acbc293ab1276471449998b10bb624d449e8fdb275624ec5d889472a561dac2ef95ab0eda358c8278c65102631e456d8cf1233a2f746a1894315864b04470932323e25b0c8079685173624e4bca90c131b6612c8d190fb1f765d246648b4d20564b5cb2d914720da447463692dd19025cf4ab793bb3136334465f96e32cf22d8cbd651c59282471423d83cb283251ec808893702da402a9d5c93328f24eaca0a4fdb928624f44a289330bb624d47ed8ee712753f6ec58893d128658ec4a093ab1265404649d86ff128e239c2dc90111de21884a54921d039e3f6cb045479928e239c33f9478ad8b1dacb6258b1926624f4c588943128a0f2c23d952b0ede51ec24d89389dcf24e40a39500b16324e4c588943126654ac4a2876f1dce567465a8bdd15864b0449c8b63291e5d8c7e08933209e31947dd89412a561db43b595c9286e5d244a1893d128a05dcc588ee731023cbc84594b1093650fc700876f1ac634bc6788d432596251449e937f030602e482252cb969a4adc96595512e8d567649b962f07c24bb2822c1e728753b9e7738934ab9357244a358b1b162250c49e89332a5625143b7963d079651ec24d8938b163251c49d8905126625049fd86930d2a480eb3f952aa59731e4b2d92cb240662c28add15b12713d7e7af8938a81f02eca074f99b10a5b8a9d5d3ab128d3d7e49e894502ee46047af4ee78bb624ca764c945093605dc1e59174a09f2034827566bacd6592a8dad54b211145665b09158b15b62b49f69094a7f7251c9fd91d6a49b251c482924d22a15726482987d20a24fee50091cea06b176ca0390349edf4fb449b5525a1125494988572789e2143498456f7af1255fac01d5631a5d4c469889802af135e249665651ab465942771d4651dc547d69fa9158b10b2e6c5a68baf1f8a24ec49b98852f7554d64a0813309f654d48fa96f6a82b50542ed8932a82b24cc49c91c5126a178ca0a503facf262a479f97aca82b251c4a295ab25f93d7e49e8f5f2829471649985db1266178c4998939126a471449e95ab0bc2177c8d181d903b640fcb938fe3128949963d99264a07f5a140e781dd207d471649e8935238a24e44a08933128a11ec7b795ab0bbe4bf4a95876f0ed659fc9fd88130bbe1784ad5894502ee24dc4a08ea51e7a55143a795c9236a44fcacc893b1d923bac7738f990fb62374822959d0b9e51ec97c83cb204a426445890df1e013dbe49c8945128211ec5a6893d126654ac3b793fb126a24e44a28933127e3dbca95876b0eda1dbc409941b127a14d429c8ac325822e6cc6d91c518ca2f747dd92c31f7a42e4ba495ad196a422c4a082c919e205dc23d8ea520be551449d8bb1039e451c6fd976f2c1d37ee86089010ede4b045cd98db1f764b0c7de90b92e9256b48458d631a6225046a08dfb254243f48eb92cb1db61e1c7958eeb206d37ee6a092c117364b0c7de90b92e92634c63698db1f7656b484589410592251423d8d631a6253dc63c92cb1bf65e729fdc94309360f2ca3d4dfbaa96531aaa2d57125295e7669892c11736636c7dd92c31f7a42e4ba495ad21164b7cab28c811a82358c4a28adb126a25048fe921d092a5e747da8fc52a8a59e465e8dfb27f63ce4c3a4f6f928a24f4a0a80b91edd596640f96589d7b25041e5933eb1b31a648eb58a9973624ec5d890c13151) (q (ReplayFast.packedGroup 6 0x56da857d5a70bde42ba7adcf5b0dca470aafbd5710c6a18dcafb4e3fa31645d2a2ac9450a76515449c81dd02ee40d44995455928a5154be18938ae57569c2f79458aca309d4b2893b0a8ab515449c81dd128a24d429d972b1c7e4ec4aec893a9c7f24d42ed8932ae5717bc49a5455927225144a1853b25e949860bb926128a93d9640987fcaf1b634cbc697d09edf2e6c7b7578dae3a5e32adac94502ee077481a8932a4332504c5181312431525ea4b89409ddf24ec28b95ec9e0f251c4828f06a0e7251c34c91d6b19b24ec8608bb1173652b4961933731995e6ead385ef23854046808979aad235f44b5d969120e5415685c944ca2d324d42e3916920aa3bbac68c9392fe75fc4bf98944afe35fc4ad557f3894617bc49a97f3094617bc49a804f0d1e0214c6884ff2836568cada85e32992250c09e83df1eca5cacad2828104f638fc2688e3b28d538fe4a183df027a13fc251942529e638fc722843b086a546c7c690e32842510c6fc972eae575cac7988f4cab6b490ca0d84ff126e09f409695b502d25e9c26e9860afe724ccb4f97f320fd38ee71d8e4121c551aea6e946b1eaa45dac68c9050d1e4fec8eb8941254204c499f4f3189761344a4f4f6f9dc63dbc79857f5a7ea5fd2aa1d74918f2596cc2d97d12a866342c66cfb33199519ea338e0527b2580479650bf9286126c1f190bea877073ca1d527d83b25a62771cb9b28de3b8c7985205926e120c01e9204a34f01fc07c9250a9435794c5c521f926e09f401e8483243e52848d3927cacdf4bbcb71966f25c13a3e27d8e8eb14738fcc515415ab5650529efd3df1cd2465a970d2e1303e4c5495d506d838a41b2bf8d4cb2fe224f2744ce891d363fd28b2c20b23ed5e8e1e997a2a7d34fa48b258258bc624caad5d5ab1271571675a91492b8a56a48784f3d9e7a251aad5c9330bc6176c49a85df0bc256ac4a293ab25fa6092891d68122455adebe897132d6d4b9eb8992e6a2cb45946ab90971f3a416ab7bcd2f128231e476593bb2afe4fccb898cd12112489c8a9931b2dee416a9b6c93704fa00f49b656c3b15a5b0cc0f55fba99624f4bf88938ad6f5adcbc495faaf635064668957f2d024bbc98d905b301662b4bd8981ea3435c5c8d05715b16a5a44be851a1a3424792776d1a125b9448eba993e922ca448a7cfd4cb127a5fc449c526fb1a64fcc9dd97132afe3344937529198f231949f98ecb27df4eecabf8d4327de5a046a8915325214f267b18bb1127631949e4939d289a59ac7cf526fa11249ba7cfd7ef277657ea973d2e719a24bac7cf8eeca7df350c4a193bb2afe5a04977931b20b6602cc56981f1aa64fbc9f484412e2952e686691e6a37f3194866978919a255fc7ab92eb263646fc82d51e7af8255fc7ab96f130064b32937cf572eae3ebc94855fbaaca55fc9758eedad024a4698d9290a357204c3fe52bba57646ac82d5291b15a448ec05905aade34eecabf968122ce4bbc668931b2e26416c8598eb530165bc4c565473ab46178ca39547999a24b348739372aedb5db42fa956ca083332469789412f123344abf9167a2ce5a046a8915320815906b8b91a12e2540a618d921ca4c717bc49a5581ab022512753c033068947b64a28477092647b27face7312a13bbe7778ff4a997532c49c52a385864a8a8dfd80b315a5d5c84491bf1d4d5bdec0598ad303e439c6a193e8a34f3f8c8d3547d90261d8c40187fca71b251c29d8275271a0774a3e579baf363aecb5b96f6b07b2414c1e56f7adee5de2bd6c10d24f5626ea278934a8fb51f485752878bc62b12a65d4cb12760a2c4a281772fe2569c9435779aaca5de2a65d4cb3136532c4a397ad127e19fcbf88ec924c6250a764c945128211ec13a817709363b24946901d0a7214d43b7831306223f8cad393d900f240a449a85db250245ac98e9537245a0c6cb5c5151aafe50668ce97c0aadb55f47f957adafe22514bd6828b02ee569c94357ada99624ecc4d97ad075a532c4a3893b0cfe2514ab689430936506449a817712820f2c164847b203a547c18897912cb224142e391512c8251e4a0e912325223cd477695fb1e5249bc8f394b8af5b24eca6597ad2ada250c4a089450796494ca0c8935093605dc2ed928d059211ec764901d243a14e47f1831f2a6e02cc917501da03a2512bd6c9470cfe4932808d79b2ef555b6a0c89352996251c480874f2afa55b4c125419928a5064bf8944ea833532c4a3893b0cfe506449d94cb015e0a444a281772fe25bac23d96412542404449d94cb2f5940464a1849b28f60c4477a5419a49a2502bd6c9472ae255f4c12533b969a3efc49b93bb22be337466f954b27e61fc4b01933aa4c7498c4a354c5969a3efc49b8ecb2fa2592c75b8ebf298a4e72aa2c9472afa5512c4dc9470cfe4932836c1bd1e5950b663c96c12e2e5e24b5b9565285956061e99580aef35a04a829778a34731e4a6b956eb0973504b8354859d6e3afcb8e9484b1b75c4cb8e9678a85b4bac979957f285a416abcacfaf2ef362b495f9778a01f5d5c97792f3201e416abacd7132eb25b02b35d7492cd5403e95e8fc7b15a607cc0193e8a85b5c1c95e50e599665b0466890e4a62b355cc019314a59b3344966957f1eae42247d7975720815c46b259711315d5c1eb4098acacd73b2cb35985ab007600c69852c59ec6) (ReplayFast.packedGroup 6 0x4d549ab8fb09d4b60646975265a4ca1f52879c94121e6421c7524e1bad0a1a3caf64deb9bd637c46f98e1ab08b24d456d941f22b561c649f8fd130e156d6ada8938aba7574c7339844a97707744a39685039e52ec9fd52639cce3dd2adad5b5128944ce4a39685039e44cca5dc905127556d6ada8b7529764a8493189352b0a5644b4281dd23ad5646ada94bb16ea498c49a959112764a842f6972b0a76251cb2c987cab23073cbcd5585ab0a24ec0e7979aab0b24144869585128d5e6e13a828b2f35498e0bb97c30522251c93195a9120a2404ac8893b1286065c02481cf1fbe564a931d2a124c6475aa5dc81316ea56d4a5d894702ee556c712983305223c1cad489051202564449d8197033a073c8bd96da9e0f5fc4ada827502ee60cc14895751e0e24fca5d928b317e0214aab93fb1282494c88593ed126e3c1c49f95b5297609d40bb9833052255d48e7912927f6250494580af317e0214aad95272a46469c7ee96032caa4b42885c93b039e442c93095270a72526ca91583396ee2dd4c1993ed126e3c1c49f95b52976251c94598bf294609d433a9439126a569c2f7943b12762414bc8983d280244bc3f687e50ffa202cb81905d22d21e248ec54bb8a760774be1972b1269528eada8b7529465f0ca5d9518a947556cada88131e0e24fc1d6928b2fe2021413a94a3128e56d4a4e926305160a44b6a893b126a5964a0e549da7da24dcada949d1286126c4a38e25249a4fec49d8f3f2b52051c8bd8fa2a947250493e850708f60b24a51921d28be0c44a938e6f2202519aa4ec947105224048eb926305160a44b6a893b126a5734a0e526384ea05dcaba528bab6a3c1c0bb93ed126e58845ba876f0ec6528c4a0928b2f86498ca8c528b928e4a2c9508f072b6a1dbc3b194a3128224fc5bb8b750386555c7128947293a2414aa995a72b79527695083ad2fe2021413a893b039e0a2c88592610a6a14e422a8951293a43b4b1f528ba516462c24d819b033a250c86488130e9e4c32945cf072b6a1dbc3b194a3128205dc71291750a76251c735955312760a2c945876302ee45d429c85352fe256d4783876f2946250429d8e6b2aa624ec8608b6317363d8c99b8bb1128e33c4a788d2f18ca5f9c712955b274e332465a88131c3a251c783893f2b6a0eb404293ed126e2ddc5ba81c32aae38946a08d431e7e20a4acc8fa322524a8a70ec76d1c3a5a9a945d3fb2b5252049458901284158fea40963ead4f5fc45cd8bdd2ad25d2456c95ad21b255049ce96a72ef1554e29d8947249a1a4c34a967e9cd75a140e7924d1275528e49f83ad2fe209d45bb8b750386556ca51850724a611ec16496730066517c7358e772aa60e7c0ed96e92cad56d649985db16c65054a788e252ab64e9c9f693ab12663c1c65a8b7516ee24dc33a9833287224d456d91992b6a14ec4a38e7b11b623547f59527282a4eac4a3890127f620a4bf88b9b1ec62b0ca4790b9258a2d3495b893723a63b8c967945919e224cc0bb874f2afa413c3b5987b20b2319449d8bb117ba56b48609453207e39f4b488ebb2fde5f04abf8f57201e4c4497295010f0e62049c155b59266204ca93876d0ed656d4a0a93ab126605dc4a3890110524fecacf90591e1d403e0bb900f2f2a3504913849b203a34baa2cc9330ede204ca934f0782ee3c1c49993ab282a545c29d81dd20693c1e9f6893716ea3c1ca2c894704ea610447088dd11ae3b244a18f8d128e24147558ef12d0a1a54b3f97689de3475c41a941c9f1b24ec0e7828b2f356106783984116ea51644a38f8d120a5224a158ef121ed3e3678382751276073c145979aa1ef251c87b8f8c9e0f2dd49f6893728b2251c49a8f07289e24eca258df32fb2580aa25d3ed126e3ae47d14f07815e610429c853516ea4fb449b945904ea2ddc33a96213066555ca1c825f0bc63c1ca2590431be64a84c20825f16ea4fb449b9459128e469413a88e111ba235c86b89412bd258444a19769106e11ec162876f2235410eaf293f6a897251c87b944a9e0f251c783893b0dd2512c8eb88dd20863d0c7ea511babc6446ac20cb7528b2251c13a817730822dd4a2c8275275a4a84b65894722063c1cb28893aad975b2c49d946b25d202d405991af12814eb65ba9459128e09d40bb93ad220658129d6d3ed126e588413a96cb12762ddc5ba983328b2251c482881d2759610649a8291015e623c881826ea8b35464be185ef126954660ee853b02ee5464a2c819b016a02ccc205769ab4e5da48658f5b1ffd57a64a083cb02ee556c7128ec9126a02bcab485e32bd23a9623d8f529d9317bc7644f8da83a20c441a8f8ca89724ec0bb95690dd2473c8e6944b2b524a844a190fb2bf21d447f24e45920a391286bcb7516ee4fb449b86752872237446b90d6a2075a140e7893b120a4fec4a095eb03b607640bb825f2b05469613a817716ea469429d84c12c0946968948e2521ee24ec14591a50dd2473ca2597772b52520495094212bf1469689490f712765fc49f68937128246948818ea52c055816ad1960504dd50867318e50a1ef1a3c48291cea20725044a183cb09365fc471291a527ee440cb1e90f72d713e367648942aad309d4ab44e45a0a2473aa35c947120a56f2a03c27504de5caca0355bda3ae3c1cade4e3baa5624ca973d3bb27e64b9aadbcddf1bce))))) (q (q (q (ReplayFast.packedGroup 6 0x46fec3f91beaedb5db44a3556daada251a966d87f25994c6ec3f931aaea761fcba95167b0fe459a9b9d87f26e55e46bc88946acb359644a35079b0fe41e2785d87f1e155206a408946a27f44fc4a35247a48e251ab63d87f2d8d449ec3f9126b0cb61944a352d5b0fe4b52c1bd87f306d57aeaf58946aafb55f44a35085b0fe4212abbd577128d57c6af88946a17b61fc85e4ffd9ffa251a96cd2d9128d5a96b528946a16f61fc85b538bb0fe4e2a83bd87f20ed40e6c3f9038a0a341444a35279b0fe49e2b7fc835128d41fe34a8946a9931a644a353879052251a811d87f20454bf641b8946b11f1a5c4a3535987da4d62bd1d7a3128d5dce7df92c3266e42e4c509772a5eb5c4cb84541ba5824cdc49c92c32fe22e6ac3fd87f1289443679491c9221954ae13a8079016648b2b84ccc9233a5c22bb3d49f2ecd38cea858e329c534cacb4c8f28a28345047144e4d81f203ec7a9587fb0fe3934c3f89352a5624ec2e389051f1224e449e941b25ea250ac3fc939283661fc251830d311e24f497e80b9017643fc9c3588fb11e53249d5588fb0fe24e4a0d988f20fe24fcb7f89392836623c83f893f30fe54ac49d97cb061a25041e993c0adff5bfc4a1507fa0fe3cd449c941b311e17dca648943214225042fa93232e8661fc40989392fe2506cc47907f2a5624eca6489432b4e050c1d697c329b624dcc58973b07da0214bf984ff120a3dd492084cf217e1d44a3183551e9a1f34a06902b249d498e931923ca0ff61fc49c97f1010a13fca95893b2836623c347907f126e3c347e885f7075a618479981e301563a3cb82986f1282574c99194e4b0c361fc83f89371e1a24e40b4941b21fe6182751c27b310d41fea95893b1272506cc4797c330fe5cec04297f32dd60eb4c4198711fa23dd4a858f292e0a41fc751587fa8aa61fcc02808528e56016a2a987f283e24f42f78adb0bc62b148ad8bdb12725fc45cd92c1258654acc02944d175e4e7475787f90bea568c98e8cf12822250c1ef8d431026332449d8c79127e32cc7f0919d2c225f6475c89411a625504632932f09f64194ab2959b1df6525cc2d90f3225e4bac13e93bb28ca2d8c5a690952afe4ab4985930f2d0243949f45473927250444a1941b28e639641ba97e922fd51ce757941112865154c3f94732c2a484aa39c93909fe24f42f1952b2b464c74c3f893b120a506ca399109288600fc9338941214263043d88fb72c1a4f2a909d455127a61fca0889431d5e17d449c80fb01f2484c07f80fd0bc6126c1ef941b2a363a742898299310e5a3c0f181e101c63a8c4a1849b027a57f4a798e4b1c71546ea2a893d30fe50444a18eaf0bea24e427f80fb01f2484cad1931d09360f7c409952b12762414a8d949b314e3f8491e8e671fba41b409e8e5b0ea2392c3e694dd2056553ac53c94108ea629a909d31d2a5624ec7ba8fe121e5526e4a1951b01fe03f427f949b3156484c90a813d1fba397484e5267926e24f42fa931d0bee1a3c4828fe12646499c91e94e726f63c7c73286512146188c8ea91e10e1a1c1435488a11ec13abea2a893d0bee50444a183df102661fc49c952b1276506c3fe96dd0bc61dbc9498eaf1e6a568c9a2894126465fe4b75961523da539c49f988322525a941d68fd12612495c933851329363a42a08d455299224f2c3fd87f126539362f78934a47f24e491f96eb1c9954a64a097f109f607541e9941504fa11f49ef81332a525042989c2bf230d54aea95894328aa532449e55fbabf656aaa95d52b127159be6598c7921ca5d5cb37530fa61e4c4c95890b3274d54aea0d81d52a564ec4c0389411026051c24d851707be5574b4a941b03aa54ac9d898071282126c3b790b5272a05ec761893f0bde17d449a8fe129c15a562f787fd126a4c74ad394c9052a62f477d969529ea40ac86d552ba83624ccb4f917eb00f0f7ca0d92931c760f7ca0d92932fe2145c0ea84fb1026051c24d93b1300e17bc3fe952b126a4c74ad394c9052a45ec7ee9443317a00e4c09524fa49e24d2acdc5e323564c74af250f387be250423d97eaabcb579487954f59286556c14a849b29ea45ec3a890ed2b3537b66f88ded12820afcc5c54e1a99224ec14a941b03aa250c28b83df28fe538410795a71026250c0a3849b052a556c7ef914d07be1d448bd8e51314644a427f893f2d8a38f4a73883329dd38f68f78e3d040a00e4a6158a38ea20f7ca0d8813052a5fc49848e5931463f74c4d97e5120a55dc3e680432056605a7efc943028e126cb7582952ab646347ef90f12b2645ecb6d94c1127e5b142fb90590bea47c2a70d3091cb2626e0a3849b1fbe5fa48ba555bad0a07544d081d3128e614c4a193ab27f6126caad8295313617dc99191f129c224fc89496a5075a5bac89095931d9e5d32aadc5ef126949c693887d522524e8a92ccb4d1f7e4e745b19858ac0f22c4b035559aab24962ac5c3810fc2562c3a88e0cb0fb5f1c48695f6a2cb251c49d81d522ca49e2973ceb721665b6a7b6d19d19923efcbf88b9b25863f0499b974923d6550449d90c1176231e44a3893515b2170c7d996b1273a3db4b25966b2ac24b9aac8c6a50d4e1f32ac2c7e125313fce4a38ff32b313ec6ac9917ab13717d42f4989aaabb178c2ed989aaa6f10b4a9b955c9df703ec77d524f81f6493a9abc5f70bea) (ReplayFast.packedGroup 6 0x40d4a0f915b31664fcc4a084fb03aa5fdca0d97492cb643045d892c723d646746a089430a6614dc7e297992d1a5d64a0c957f199251e28dac53b127a5f246328c7917b63e7c2f18ac528365d24b2d8b9b21822ec496391eb206a204c8ce8cf1236a600c65983ad199243a45a68fbd31663bb48748b4d12723e7cbe48c6518f22b14a0d97492cb62ec45cd8fbd31664684adb94850bde5982776ceed277655fc27f9035010a07544e5929d2e0e11ec91c89392a263f44811958520d1600e8da98030a7624f4be48c6518f22f6c7cf85e3158a506cba4965b173643045d892c723d640d44a1874f102646746a081d5139633c449c952902d24d648738f45231617bc2fa85f729de24d456d935524aa507c14a915b2b8a3324c5997d125be49bac01cb4d1f3e2e6c8608bb1258e14ec49e85e3158a506c5ed974923d63ef4c598ecb2f92319463c965b27e65a348ce8cc917b63e7ca0d974917363ef4c598ecb18f24fcc5d88d41128633c49dd957f28f2600c866948516c64ada8cac94108f64cfc829923923295c1e6a08943128234bc87397069e8b120c81a803d23fa1dbc7f195a31eca202499c51e7a776479cabf9713253a3adc85996f11e8a34ba8dac53b127a2f6c7cf85e3158a2e6c8da98b3222632cc49c8f9f173643045d892c728365d248f58c792f9231949f9965b126e40d413e96bb2d1a46746a08cf12a524cbc697956519925bc2889c9370a7643a449e56bb83aa5aec8f28cb31d6e42cc88951b5969e24f47de85e315895d0eabf971325d65d0ac01d3f32e263344844929d2eae49bc9779803236a4c6a855d57f253a4192a92ccd12a494b7696e911d233a42aabe9cd311fb64ee488e97d2a77331e47ed971722bd5f4eab2957f20cb34c44a089431a864194b83508b996a332484558b392762ec4c595829a56e60a4be9527d84ea49f2a6dc93f29b63f449dc8f28a68724fc04284ff3106527a7a2c1d51e895f1649a8adb283e5f12719ce331269540e49b827d024e540ab63c93f21d224da959d2b331515eb66788cc9233a40d4bf395ad23464eecabf929d18f24fcc49d97ad2fe233c4664919d206a5f9cad691a3253a24ecb6396e703aa58544098c790e9e4d0c27d93b520f24f2c81c9115279a350403c8e150a2a1f848a2926f2a8e5524bfe57ad928641e44a08d2f27dd45168a294c72ffa08f4bd65343927607544a08d2f2dee439caa395491d6e42cca82934321da4c6ca3f984ab15f24f45a68fbd0bc62b12b0bd7f117362d347df92c3233642e2948d7f117362d347df92c323364152732cd2f1282204cbe4919d1992250c6598cf12fe22e6c5a68fbf25865594732851712762ebc8cd90b9273a5d249489711256e5f4c56285d915b53996bf88b9b128a250c24d917502d22d347df92c327122f6c73290b92e92250c9c4893d127e2514b0b8169169a2f6cbf88b9b315e4adc2f18ac4b15f251449f919d196633246a189411a5e559494898af16ea53c48db819322764f22732c9451286126c8ba9389127a05a48cd535d9d8a4f2c0f192d4ac7358e44a2519b969a3ef42f18ac4a32f506c2f18ac4aeb35c4cbac8eb7278e3f129b6c93726da465a81ad4152756545c9efd3df127a07744998945265a24e40bb9034a7bf178c499532d8a76178c49e54478a7624f4a2383a90bc624caa23c4830a7624f44e59447265a14ec2f1893ca65b24cc13e8079010a01fc49f947d265a0d8c9ef919b06723f8c2fa937b1e6a07849ae85f71cca4d544a1532d890605a4996951103223f8c09697710679511e29d944712794ee60f193b9015601f427f926330dd5cb611c972ca57f32d4b5b5707a5d65c1aba9d02b0b8216fcbd98934b01b603449d5707ae0e4c6aae3c93704fa05a401e84832b8d56de8f2969127e632d4b9d8c78a85b3f6ca165417a51a0f2ca0b58719bc637a4c38552baa5624ca6f2cde52b6e24f2899c1dd22654af695e9753257d4c6e95e931b25e5542ea85910ca8f34a74c3f9478a41b56ac9064e4d9c9a5052afbc9e92bed40fead5903ea71b24f4c3f938cb1535fc4c545481af9652027e7cfcf2829486690c94149cd726a47354efb9df624caaacd559128159460e796509ddb3bb4ab75889b11224e2ab4d569127949f6a65927ca28f56ac8a3584987be61fcc2452fda5fa60bac04d6ff30115b9e0ea987f2dcd56360ee987f2b193dbebf88f6ea34346847ed5641ac825b029dfc74f1fde55f4ab693bf1fe61dac9325297afe2048c94b8e3122526192938c93f058649c2b57cadb01ca2b62ae5d31d2b9624fcbe4803d28864ce4b578fdd2da63f8c95a81431271469e1ef931d126e09f48d395cb127e5f24b0a803d09063beca21933901fe03f490f936906220cf49ba96d31c96393c796812d240a38d47218e83315641dc2308426ab9709f404295caa5eb4bd489152bda57a416aba1d70922454c960269324ae632d8c49c97f12e614c8e5b189392fe22e6c7b154cba99656aa7cfcf9f2b554f06ad58b9b15864b04961580ba756439ca0a52bda57a61fcc0557a3b0fe5e8a70dce1b128d6346c688946a24761fc8915165b0fe4592722ce45128d5f2e4828946a3cf61fc8f354b9b0fe52e2b78d87f2de14fbec3f93eeaf6361fcbd85041b0fe4102b7bd87f2ded49bec3f926ea52361fc94856b7b0fe5ada9e4d87f2791)) (q (ReplayFast.packedGroup 6 0x250c3a7919d27be4d646648f9f03aa58dc40996112c2a3194b738cf12ca22f6c5cd8c79232e13ecbfb93cb20725e8c9da8e8f00f2145494c83751c2a178c9e68b4d2522585c3f08cb3158a4514ba495411f7a596cb488d41128633247cf8c793142089449a8adb27ae507c84a913724dd5a46c599690a32f250c3a781d527be204cb28963712824d1c8cb974f216255c4ac8987d0fb21f749b091d51166581a8cbd3df03aa58dc8ce93591992204cb08961518ca5b9c678919722ea09f4241803d02d24f14b4392012356412c7f184a1092a4b1c4048ac500f24dbc91893391ed6456a8bacf9f03aa4f7cb1b88132c22319463c965117b6465cba4965b26b22e6c5a6917503aa4f7cb1b88132c2231948cb919d19925b9c67892c71f7a3ecc56285db15b545d68ba817b315e4e2cc598cb32d2138fe49b8b4f26924cbc13e953502d23efcbb98d2f1c7e412c961974930fa2b147e091eb2cb63ef4c5993f323465aecab293bb2afe5c1ab48d6912f594b1e2508c792ca22f6cba4965b1f3e2e6c8608bb1258e47ac697961503aa62cc9ce93f323465594b83957f27764794b3595611f4a32cc13d9476a6b34f7c0ea963710265844632965117b633c463c8f3526b2544ca818141215205d4948961712825d24b2d918122ea462c250958730fa25044a190e7268e35046978b4d233a33247cf93df2c2a0754b73965117b6204cb1b90c1173631e45d890852d624a6481591b72d924964ab0964b21a256dc8b2587db0fa250a8b2d565277655fcb835085a10a459465989351d5261fc7b656518a765942928c9cb0a763acc9288813127a178c499851703aa126c0a38295317a57e4a4389372bda58849f891b72c064fdc7f2975322f65124bd955ed8a7624f42f189cb1d66521c8da95eca90f126ca438f4582d23d12af6c53b17b63e7c5cd893d0bc62b1496092c31266272c7599251283e2b6c8ad90b92e92415428b95f9028e075414a98bd2dd643045a697172cc257b4be48c65233a204c6978cf1199242c48d187df2aca50c4b7b8cb3219e3b0c79a96dca6af14ec49e93471dba53baafcc7510e9e57e2af6cc792f9231949f9965b233a34bc4a085171f3e07546788b9b2bda5d5466491371fb64d5cb7191a32afe4714ab2970919a2489c8b391531a86439c95e5251927a17bc49a535799924eeab8bc93d0bc62b145a6893317b63e7c5cd964b236a54b295ecd2f244e62b495e51b58bde24f2759ceb3128614ec8da9717126e4d5c4a0925126ae34c44a0853b17b63e7c5cd91b5158a4b049619717169a3ef485c974920aa24cc7598d41128633c463c97c9233a57fc632965b316224d456d941f212a4fccad287e12a9a50c4a6391e525be5594975931b315a5a04abf8cc9277556964869114a4a33e7c49f95711266021427d81d52fee24343a78813127a0eb4c5087d50f9a5d3cac889352caa40ac8298fdd2b464944ad291d512724d84a8990931e6e41f29abd717126e46d4562893312863acc6a0853b17b624f476e893926ae4d1ca7753579f3e24fc66489371dba439c5cd92c125862d347de90b92e924154486874f102633c4c5087cd2b2224d456d86b326ae53bca0f9053212a319479b96eb1d4a4afab8bd7170a7624f44a196671d6624e4a948edd268e53bab33cf9f0a7607548da8933158a2d3c8608bdb173624f42f7952d2c96599c11f89390a6614dc01e94472b8d599e49e85ef126a507c56d8bdb1f3e2e6c96092c31f7a42e4ba4905504fa33c4a3b9667127e32cc697919d1d965fbcbdd95652d824544b8351b58a76178c49e4eb39d6624cc29d85e312793ace75991b50a7624f44e58cf1309a24fc7cf89431026332465a8b9b21822ec496381d517b624f467885e30bea2b14a0d974923d65b1c9b0967b21ce44743b185f526c23e7cc38893f075a178c042881327c20b2499e85ef0ffa53bc49a86231c525694861511da23a43a45a6567b8ec624fc27f89412cf64f74a49902d02563f443fe95a3006643ac861584d98ca5c5cc269871127e0eb423d82c924724cf47948f3529dd61364a0894321ce3e7c5cd90c117624b1c5a68fbf25864cdc29d8bdb2e9247acc38893f199213fc6a081d51a5e4afcc59984d1f66531456c52bf98f2596c65a8ecb27e6422c95f956521663ad487a96f0a98b34bc63c8f9f17362d347df92c3266e5d24b2d90c117624b1c8f58cb512722d8c14a96eb298a3ca484581411c6255949739707267655fab8bc93f0a7643a449e511d9a5e3e7c562941b2e92464c6a08b9b18f23ef4c5994d71d964474b5b95652e2e5c1cabf93bb19ba337caa5839d27ee5d545b192b69d673e7c8da893f1026332427f8cb51762250c0ea90c10a762f6c49e8cf1173631e47598eb11d5a1dacaf185ef2a4e568c49a8adb12662b14a0f94ad22b6506c961905531665d24a6b8ecb211646548c990c7128234c4bfb93e12aca2d347e296792d824ee4668957f1df64e9c9b95195a36a3e7c5cd853b127a24fc2f78adb295a4b0c5ed88130ed6549c5628933126a507c8ad9055196a506cba498b31d96422c79b8cc9176235044a190c1139633c463c8c65232a43a49f990e7169a37fc8df51b5928614ec49e89cb19e25f2481a8c65236a3cdc2f79347126a2b6c8ca8cb32f322d34a948938af3331e47cf853b17b62e6c49e85e3158a) (q (ReplayFast.packedGroup 6 0x3e3aa4cd4152bf659d4c38919d06e632cc6648275128a14dc4a084fb1c5a080c5e2847b07a60afc90e8b9b04fa2d347df92c317b609ec1408d3119e25264750842b215a350496a8ac51f7a42e4c3597492f923194ad695412aca4bac98d98ad2d0255fcbd0971731a55266a0a8941128a11ecb3a8311057e61c41e9921d293239fcc6d54998a6e09ec1409509293239e4af0549995de59d4a0a8945128211ec15f98710622636cbe4833b282a09d449e89450a6e0a0413d94452ac20dcc659987101962b1419485ef2931636ebe49186aceb2504a0a894507a613ec23d896f04f60a04b3a941504ea24f42f794152bf6636c96a8d41128225141e984fb243224d4b798fdd28e959d649f9493075a4cfc164967506ea04ac9208f291fc63a34c5b8033068a39dc73f89510a6e5602aecc943128a0f4caec893b1c7e24e2a3acac5282a24d4a0f95fb04fa09d45ed8adb212a2d34b308d41128225141e98b9b28ea24e4b7590b331523ae49fa96791f8a2ebc7598e3ea167505413a97c918ca34c46788cc9233a2f6cafd8b9b04fa2d347df92c3158a3ef485c974930d656bc8d1956518f2535c4a0894508f60f4c4b78fdb2f4255fc859948d21ca603a859ccf121665334b375475a82a09d413e893d128a24dcb9d8938ade7505413a8bdb2bf62e6c13e8b4d1f7e4b0c5628fbd21725d24c358935283e2b6c84a95af12822514b79830d2f9251d2b79c941128a11ec1e982c5243a39b4a0a96f32f92461ab79cc7929ae25044a2847b1be637bcb798eb707a650546988cf10626523465992dd1d965f24ab297a118ca4bac97a52d5a82a09d42f1893cb1b7505413a893d31b6178ca0a95fb128225141e984fb243211ec96a93a1085645bc9e39675196624fcb5c89351fba5ca4b728c8ca5ab14dc28992d4a7434e84a0c9415075225044a2847b07a625bc27d893f29264cfc1648375025649049af8fe31cee3a9aa0cd419282a4e841d495fb128225141e984fb243211ec4b797511966547499f8ef7025645f4abc94cd1fa243cc1cb91e2a833251424d8938aea35d448bec80722fa1dbc8d5517d928a2504996940aaea3505413d82812ac24e84ba88ac5282a09d449e97c9128a09f449b85ef22fa52629d0d4152bf609ec1409561128209d449e894507a613ec90c847b274259d4b5c916f127e32cc9e398db126a3f742f19729a82a09d413e893d128a24dc562972929325cec49c54999a6233c4a0a827517b657ec5cd827d169a3efc9618adb1f6642e4ba4986b212a56bc63298d32932559463c93f32e265064abf9709301d636ea0a82750bde24f276ccb9b1db262249f998db2c814bd69f9957f25e951d623d9474a77f41cc2fa956ca0e73fbc4099073277d5b0eabf9709301f34c44a09227301e5b0c98d518fa7be01e48c791aa9dab25041e98ed5275254d2732d5411cc95a1e1f596872e420774a6c893cae435c84b9d893d04ea14ecbe18177215e24d2b90d68707d65c8449b56878572515449e9687057e25046f394550622378c96b925112764d5c8da8943126a4dfcbf88b9b169a3efc961941f057e2504a2a8bdb18f20af46598d2f233a4cb4a3e8cf1158a31947de90b920aa5d24928893b26ae46d46a18adb212a4fccad998b52aca3324b785687a69224dca52812d1e5a09f4bef52d786220fac9a28323191a31e41988c652fce4b5cb438e4f20ee0afca2a8bdb127a0af46598d2f0572467467896172e92596cbe897ef2aca586c5ed893d2c2e5d24678919d2fe22e6c28b8cc9315e24ec5d796f71d725fd2b0dd7072afe33249dd558b810a0eb40f181e11fc6075449d89a52dd65cbc7e882bd2b160e4a939d273128537ae0ea8deaaf434674bd055b3b1a65fba96eccc925b952668ce97eea91b250416483ad010a13fca468fd12392526483451f7ab4e178ca2150b1810a0eb406c518fa63a201c8c74ed5a82a3b544a04f9f8bde51f46328c79128a5faca2a8bdb1f3e2e6c56d94ad25864d649ef941f0bc62b148ad90b92e92596c82a874f102646749a390e7218233c4664929921622ec4c5993f3234647dcad48517279a56cc6a08eb3286249bc8f28cb3259a586c829973d169a58dc8ac51f7a33a3e7c5cd8adb295a4b0c4a297eb28aa2f6c9ac93df283e178c562915b20aa42e4ba48cc9268e42c4c5991a318f251f463293f317624a64b2d90e7218233c48fb823b226e47949dd957f253a5b9c85b8d2f2dee471465996792c365aaa8fbd1f7127142dea3e894527be58549ac847b216e14dc70489392dd64284bdc98191fc64c4ab73ceb3216e5c1a8fbc1d523ee4f7caaa8147011e3accb1b50b19dba53ba94cc74f102607549ef823d011a55343f092992162555449c57eba7be07549ac97eb047a0234aa688130e9e1f8485892992aaa24e2bf5d359128a178ca3e8f9f128213ec0ea83d3243244dc63c93df18ca5f9c96b919d158a11ec6988adb283e33c466497eb075a4c7465991ab2a821dbcab296e71f3e2e6ca5692c322b642e463c853b17b65d24b2d97d1277655fc9b98cd12e264fcc49c952921295b9e9a28938afd725041e995a708f63becbf58eb31c7e24e2b1bd6eb21fe38fa8e2cc792dc64714a0c957f2a0a4c6cc569709244d4d662f789349c7f46746648f9f03aa4f7c409961118ca33c4b288bdb173631e44a1874f1c7e) (ReplayFast.packedGroup 6 0x5ec4a1874f26fa57dcbe3518b927249f48c5849b2b0e61f2b4bd69724814cb69ef8939265e5f24632932d264657ec5cd989f17b62d8cb958adb21b224e449e89452e76415463c83d321725d2449a941f24fa558c6788cc9233a178c8d58ac52e3e2014c4491a32b6e58446648939313e24f44a2973b264657ec5cd8bdb16c65cac56d90d920aa42e4ba4919d265a178cb8f8935283e2b14c4491a318ca31e49f9965b2b6e41e45d791e5214246acb7595a30bee3e7cae58d43310a0f4c49c927d19e25ffca5c83111e1632cab08c9431a8238fcb08874f222a24ecc3e945b219e1f74459926f2dae5924a5555b7a65a627c49e89452356178cb9589352b4617dc7cf89432b96627c49e85f71f3e350c4a18c652e5624d449c989f127a2514b9d932d0bc646ac98e95fb2b463bec664932317362f6c5b18adb21b2415485c9749233a5c7ca0f8ac53112468cb75961518f249f4ab184fb214256dcaa395491d6e3afc65980851fa262ecac58ea32ecd56de9f995fb17364c8c5b190d921725d24b2d8945127233c493795b719664b347618f992e793e7e93e93471f3d4cb699195fb1736627c5ed8b632e562b6c86c8939127a2514b9d905518f20f4c85c9749126a507c93e956319e21dbc3b1876b0eda4a4c632965b1f3e250c6a1849b199246749968ac52c5e5c7c84a8b4d2c7a4fcc8d183f9231224ec5d798851d7247949668fa3276558f649c989f127a2514b9d963d07a657ec27d87630ed61db49498f9f12863a3cb9589352142350cb75853318ca1dbc9918b9b17b62d8c56d90d920aa31e4a0f927d2ac65e9c4b7827b1d7e32cc1d682c92ce63f44c5d958b081239fc73b9886af4f24e4afd989f128a4284b9589352dd60f4c5ed8b9b26462d8c56d90d92172507c27d97a71e523324b43919d265a1024562842f30b62514b958935127257ecac59628b0b75dfc659985b212a4c8cafd8b9b16c6436482a8c7921725d2493e8cf127e6468ca5c91e731093e8eb7191f59d6e47d275fcb4d2bf62e6c9918b6315b6436485c97492cb649f46788cc9233a4cb4aa08ac5212a4fccb8a926f29723afc7d192aa9f3f24e44a2973b24fa17d47cf980cb13f5cac49a89392f862512b95c9390bde24f40ee972b0a7625128afccc922bd5a6613a853b07a65a62b46d68d21155c4eb8997892afd5c7eb8f8932ad2f5a5c2045699abf60214b4c938aa2bf457cc4f93baaa4b4ecca925757aeae4bbc7e3931a9ddf57ec5cd8cf131663bbc8a496f6a6db542419e4e8f858a10b4204527dabf649f449b8941128a0f4ca0a8e8f26d949f693e893f282a37944a289392ca224f4b9d967531423e7c49d5675a4fa24fca0a8de5128a24e4b28893d2f923194b9d8c7917b646746648cb32cea34c4afd8b9b19e224d456d941f2dd652b476a92c3169a5dcc7d9974920aa596caa09565279a49f449f8939128a50546f29651127a5cecbf553cd975e4e749e6932d158a59847e28ed92f1a5b0a9e6d27d127e46746648cb3282a37944a289392ca22f6cafd8b9b127a5cec56d94ad258659d449a96eb1daa2d347d990552a825dccba4941f10261d3c4a09611279a5f246328c7907a613ec67897ff292e0c442f18d412e5e2b148a09219212a44dca63926eac2324347cf893aaca35f0cb288935314224ea6f2d27d127e24e44a08943128a3794b9d849b21420f7c409961118ca4e24a4b932d158a3d14afd8b9b25824b0c5ed8c79127e46746648cb31a6233c45a68fbd21724154ba495412cb65594832957f2776634cbe8971d2e2d525e6f2881312822514850847b282a58541ef949724fa24fcb3a92f127965ffc949935d1bce01e43fe85e30a2642f44048e172a6e40a49164de592822514a0a893d0a7605dc6f29416ad875e84b61527d928249f44a283d3267e04ac164847b243a13ecb709415075a0214b3a90691bc60c4c01983450bde39b47195069a4fa25144a083d3267e04ac164847b243a13ecb709415075a0214b3a8fd120d239bca498de72a164d62a49d415075a02144a0894507a64cfc0958fd120d2524c16484fb2dc211ec7948fe324961d444a0894507a659d4afd84fb282a1f84be48e0d1cbe37ac49d527d928a2504a0a8085127a49f427d83d32b1a4e341b99100a92750540428941128a0f4ca49893d271a14ec0ee927d016a4e2aa49d4151282524c2f194150bde57ec4a098b1010a59d449a837306ea38a2c58c5e3282a17bc49a80852cea0784c58932b1fa162c6a0a9493128147d65cd8fa323e959d6a0a82752cea62c449a893903ea25144a084fb1c5a5bacb9751e597364794a42977aaceb505413a96752b4624f2b3ac941128a11ec1e984fb2cea0c4415f949924f23a1cba0940a9d0f505413a89452cea0c444a082bf08f60f4cafd949930e23a1cbe48f1515de319463c919d1bd2378c9c58cb309f649e4ad48cc91c5a080c90c827d169a3efc5cd92c31f8224dc5ed896f1a6233c44a18d4125aa5764bb991151f122b1456d96612e9247ac3ef87e120563ef484a95432a8249ec9f997a12aca44dca6397429d0f50544a0894507a613ecb3a9871293211ec15f921d24f23a1c188827b05025f248c39689281552664a09415128a11ec1e99675057e487427d9871062209ec14085372932449c9258e870822398c7c794452f92461a7c7c5371d66)))) (q (q (ReplayFast.packedGroup 6 0x57ec9d580852d32251449c894307be350c93193df196a4cb4697932316c649f45cd8cf12c2a61c49fb95a70bc617bca6090e9280e2b1449a8adb2e3e3cb4ba38b4d17b6523cbe2984f2dd64aa4bb18f6f24864d0cc3598832a624e2c7e88ec304f656bc29b9727175e55847d696b6b0e34eacc339871128a24e48bf96eb01f2472479a817530ce24fc9d583ad010a250cb8584ff2d3224e4a7791f70e8e38341d19241065e0c6cb1a51c9b0ce24fc7e891c8a2ff24d42f79698a037619c49f969921d224da931d69927be5a2c9319867127e0214a60518b8946462a931d6990bc624caa03c9392d3225140bb853b03ba501cc1253dfb0ce24fc9ef808509fe498c80d93df30ce24fc042970b31420eb44a2894307be619c49f837312720dd4bf484ff058645fc92084c51cc24e5a931c3ad24c54f7e80d970b31424eaa80dd01b2d32178c499501ba03624d4b85894512725bac8c593dea03724d44a2893909464f7c0bd901aa7bf619c49f80852e1613fcb4c893924fa4f7c1d682c324820e747308e6f1c1a1d3c4a18fc91cb54f7ec33893f010a13fc1d69262ae17619c49f9699128a24ec0ea89392e16619c49f9699128a57ec49d81d516c624e45cd93df09363fdc28b984906ea0dcc5ed97e921f64364c5994bd310217bc49a54bdb0ce24fc4a2893b27be52f4bf0984917b65cc42f19698ae632b149968d2f19e2619cb9895fb26464cdcba492cf1e5e32d4765908b2aca49f48739699127633248608bb116c624e45cd93bb2afe541498d98ad244e422466896c12cf217bc90454bdad32178c499570b92860f7c24d8ff706ea0dccbf4970b052a17bc49a50fb927624e456d8ad921f603a4a5e57e1ad322514c33893f12763fdc1ba893906e65fa40ea849b19ba337c1ce97e1052a17bc49a53dfb0ce57ec49d90c126464cdc5d88cb5265a34bcb988b63173633c49ef893515b643649ce946f259e48fca2a8f2f17b662cc765908b2aca536c9968d2f19e2619cb9895fb26464cdc49d90c117622e6c5b193df15b643649ce946f259e48fc7978cb5126a51545ed98b31d96422cab28c7929ae5a6466489392e0e414cabf9193277259e49439208a9b724cc56194db2bf64c8c99b893b21822ec45cd8b6321b24e74a379867196a51545ed98b31d9624fc664893927765e2466e8cdf1c8e5b041ce92b2a9b755fcb83523f92764f7c49a923f2d32178c499523fb0ce24fc4a29871247d414e49d9867127e414ca2a8bdb128a57ec66481d509fe4cb449c8cf118ca0eb4c3896eb29b653129efc5ef2d31619eb4c98670bde24d2c33d69930ce4f7c4a2932316c624e4afd8b9b2f862f6cb1b89b90622178c562948f20aa57fc87c8cc92bfe5a64c3397c918ca31e49ef894512725f0c5ed95fb17364c8c5b196370ede178c562948f21725d24b2d90552356507c8ce932d1a5e33c492885ef2b4617dc49d8baf15b65c7cae591a71f3e3ae4c449885169a350c9f991a31fb65594bd0957f20825d5c9d991f52dc543e687c9639126e3b14bdc969924fa4d1c76e94eeabff58dc3b79867128a4f7c49c96eb2bfe3accbb98e3f04fa00f48c790feabff3324c3389430e9e3504b4c97c918ca31e49ef894512725f0c5ed95fb17364c8c5b196370ede178c562948f21725d24b2d90552356507c409919d265a34bc93e8cf112762ebcaff93ff1c1a48249ce8adb2e3e433cbc695411db25594bd85637ac6e24dcc3393df2d32251449c97c317b65f24632919d265a34bc93e8cf122220f7c24d919b03aa4944c1b8cc92c2e4a447388ec519665d24aac93472a824a64ab298af1ddd466e8889637169a24dcc3393df2d32251449c97c317b6507cbe48c6518f246749968d2f26462d8c93e95fb173633c449d8baf233642e482a97492cb65c449a3876b0e8e3b148d5982922ca4fcc8f2968d2aca332470690cf27dd3b1649c8ec51cc95c46b4c98672f9225149ef89392c6e24dc49d92991a86319463c97c317b657ec5cd9323233642e4ba4965b175e4e7482a8b4d283e4cb46978b6319e2178c2f79829158a2b6cb88988527e63f6cb46956519925e84abf97572dc65494b8e92e49ccb5a644a283df126e619c9ef89392f862f6c8ce932d16c63324732894527be24e4b75958a9ccb32cc732558bab164e2a94cd69924fa3b74a775111ac6e24dcb4c927d12864d1cbb9893b1dba53babb9d86712862d349ef894512725f0c5ed97c92dd63194bf38c79233a4cb469795fb173633c40ea8eb3052a332471f977321fe5d2403c9053011e4444ad6965b1966132c94c954120c244dcbe85637928a619c9ef97c92c2a24e40b48483007a58d4b1b8945127205a4c3384832c6a250c9be927d0e9e61f2b1bc93b03aa3accb1b82952f4a4d148fd950d011e132c2509555263e08e4704936cb0cf5a6449c89452e76619c49b56e3adc654928b2d699128a14ec5ed95fb22ca2b6c84a85e3158945962f79698afa35f448b25699a8aa24f2996d32d2d32178c499532da8aa24f2b4cd699127a4cb449f95fb010a57dc4a283d309f611ec1649883075a63047e8812b21c65304b4b5699abee4cb44a2893f03ba5a62afbc939128a05ecafb83d329ed57deafb893b128a0c4c23d893902f637846ef83d32b0658d475955f7abee2514189893902f6126c80e55f7928a0c4c23d927d1272) (q (ReplayFast.packedGroup 6 0x5574ad18085057a5304aad8ebd03ea52828f8c93f23e225046f6847b057e3f7492296ef22d549160fa81f72489498ea0a85ef126a0a542fa85f7128a5574ad18e6f24c65054a549809028e17bc49a8295317a2514aae95a3093639bc1e591ef0bde24d42fa85f72b46251482b927330261d4492480432aed47be8f79135047e43b47ee93c31df6010ca84931d211a3d9474b9292a4c725049fd9263290224fc1d68efaa953602473795a92952146c288912923ae4f449508941210e5cb4a0a894530124f444a0847b25fa56a48eb92a1295244a428d903b1cde568c2f797df126a09ec14082952a9a46b473993051d120eec88790811cae3e4ab96cf2d27865426a0a8039128a568caae92492886542413d81c12e5940eea0a8e6f128a40ec49b94a5025a4d24796827d2fbd40eea0a89452e7624fc81d98d11be260240a395a30bde17dc2fa9325126a0a54af78fcf284a44848784fcf928a4f44a5491291f9d40eea0a89452e7624fc0428e6f2b4617bca60903ab013250c97ed2fd301253ba737d415128a39bc4a2849b028e37ccc29941527a245ecb1392a1075a5ddc49f4e6f92864734c29894108f60b149df945f279e39bc90e51cda82a0eb49df893eac4f50548bd962725425ddc8e691292d4a49047378e61242d37ce6f98def12820b14c5c57899cde517ac4cd41505926264997575faebe54c4b8a9788a82b24e4a0a93ab2a2e32d473d95ab17364f04c6c8bdd158655d45a68fbd30d6523c85c97492b5e24f4ada96ad1a8233c4b858adb301624cc9c3888b111a211c8a78d2f1f6a413cc3d8c652eaa39f48085387ae1624d49c3804f128a636449e829102ee5ab47fe5387a82a4eaca8b8cb5270e3fbc92e8e7b2b562e6c9e098d917ba2b0caba8b4d1f7a61aca4790b92e9256bcb568d4119e25c2c56d980b126631e4c3d8e3b29ae24ec3b590c12f0a3bac8538b63108e40fc697942caaeb636449e82732e1624d4148894502ee4eaca0a93871fde55d492e56ad92665ab48278c64ad5b5ab4c6c8bdcad5b5ab4c2f93f32afe61ecc6c893d206a32d4ad58b9b27824cc47dd8cf12e1624d49d5893b266e554414681cf2be25d247eb95ad31a608ec84591372e264a72c2fd57f2d5a56ac5cd93c126623eec678970b15b631e4c2f987b206a63645a698cd196a24f4ad698d32c76422ca87557fae1624d44a2957f18f2636449e987b1dce24eaabfd57f127256ac5cd93ab282a4f045618e6b169a3ef485c97492a2e32d4a4793f331a6457aabfd57f206a32d2abfccf12afe5c2c56d89352b562b0c49992b7246e56c486095c3233224ec5d789391cd62d347da8ed9282a463449e8cf130162514a2c900f2112332466852b7a56e2ec4a0a93ab12664934755907f24054ade5b18cf12afe5c2c49a9415128a4adc5a68f5f127161ee9d5957d282a4e1cc3d585fb1b224f44a28c7909320c349d5957d2e1624d4a0a93871fde05b4c2f83e124ba38ec976876b20a224eab56d48f169a39ac49c587b9c761dacc3d548fae16523cb2596ad228d39aeb858935282a25147afd8d9127a3d7c1398e6b281e61b4a2c80b926fd4adec0592b71f5e4c6cc5692271a5e636449e94591e9d4ade67892b72b6a636449e52b795864adca47964b2e162b6c49a95ab17365c6cb3c96412b724834c10570b8bb624cac6cd3ab282a4e1c7f798d912664bf49015897927e020cc4b53bfad324efa7f7d6991fdd4a5eb4c9296a4e35a649384e1bad32386ac68d69931a139eeb4c8e7aa01f5a648074e45ad323912be5d6992f955db6b4c976ca0235a6480856c5ad325b144a3556dad3255b2a16d69928595516b4c9544a7f75a649fd524dad324932bc8d6992f215966b4c9658b1b35a64c6c4eabad323aaa79ed6991e795206b4c9480b0f75a64c3d513fad3244fac29d69930a55ddeb4c9776a5fb5a6497e55efad3257baaf5d6992bd54636b4c918ca3e35a648f8557dad3255f2a2ed69928b96026b4c9808aaef5a64abb5295ad324a52accd6992b3157c6b4c95f0a4c75a648f84fcdad323f32acad6992b29545eb4c9516a5b35a6496c56a5ad325a928ebd69923ad473eb4c91cea9135a64a4452e9ad324ba282bd69920ad4146b4c9050adff5a64b7f5031ad3240c283fd69920fd5326b4c94c8a70f5a649c35589ad32562292ed69923ad4736b4c91ccb11f5a64c474f4f928a24e40bb849b20393ff6b4c93ab0e9e50549c38fef1ffa3d3c92e548fab562e6ca4796992756505449993871fde475c5d88eab20fe480aa47d39d15862d8ca475699ad32498c9d55699ad325c2cc5085e315b624d49ef95fb173624cc562977ea4c74f7cb4c95fb1736178c2f78ac5126a2b6cbbfd41f2efd4f7eb8593df126a628493153dfa7be619c49f80832fd213fca7c83a32e16498c4869114afd35fa4b4c9867127e0dcc8c593df304a251449c96eb272a4722bf4d699128a619c49f837512720dccbf4918b27be020c409927d20365c2c9318edd121a13fc4e595a70bc653bc499874b01f20eb43ea94430746490418d832f23f94f7eb4c93df30ce24fc4a2893926aa021496d95711fa2490ca608f2ca5b74d544a296eb1271462eb858945231624e29aad6990bc624caab8d2632e1655c493e969920363b74c33893f09fe178c2fb94ef12664d5496d8085075a5342931d867127e) (ReplayFast.packedGroup 5 0x51f4bf35589ab1224ec7e68eb11c89470e49c96eb28294876aa2893b2f9652ecaf5921cafcf2514bf394152a8a02bc13a8e6f2976470c1488938afcf5054aa297e7127e021405782751fba505449f83ad1282141c042894512765f2c6f99655222a250a7eecfdd209e45aa813d4152a8a09d4a5d9026afcf24e4a0a8c652fce39bc5ee8baf2a8a532c5cd95b5273a2d8c7b18efd2e9256b4678893f075a02144a28cb5015e24ecbe5817705225bacab48ef52d0a52ecaf582bd0622473c4a0933f1eee44a4b39847b28be07cc9d38cc92d26538c1d18e1f178a5504bc895672c962084c69913f277642aaadad4151cde24fc1d689452a8a02bc49d97cb2b6a2d840bb82912dd655a477a9685297657ac15e8311239e2504882912908f6517c5a694e307463eccbc88adaab6b505449f80af04ea56d4c2c90b1282a24fc16183ad010a251413a95b530b243647df8b4d02da00f424196d301b2547c18896af1de942c67df8fdd169a00f48585545927a39be73789389c43527c71056ffadfe5512737ce6f127640c48c68940a06350544a2847b1cde24ec81897cb175e5fc45cd945d2b2a4f3c94d8cf1265e50544a28e6f127640c49e7945d08f637cc1628943243a4efc8e69788a65f4cbc3b785ef061a24d456d8c792b46178ca0f94ad2eda40cc56292c312864c74aed915b2c56393477d95e5288642e49ce93a72d1609f413a831f28de2f6c5b1911918ca3cbcb25988527e6634cbf7975ea65f4cbc737893b2f9640c48eb96ff2a895d7ebaf90aaa65f50546788e6f12765f2c81897f1253625149e7945d265e11ec5cd8943093658cc80e962b28f62d34b4f97af278e2f6c7df8ac515b65984c22952d212a4b0cbb1986b1dc656bc5b198852a623f6c664908b19ba337caa593a70fe250c49a497d29fb754c47ed97152e7632d2845d3bb2156422cb9d91a29cdf39bc2f78934a693505423d93492e760d7cc4c9671127d39bea0a8e6f2992250c0a389450936557449f83ad010a5bac14a988f2d0a204ca6094ef1e6e1d1cb6d8df324e256a47d89699248d5326a0a955d127e0eb404282951cde623ca6490312d0a59fc7f7957d2ada5664c3195f122524dec8069241222a625c1ce8f2d29835054aae893f010a5302aaed55d128639bca64956d2d3241caaaed415128a568caae9415301239bc4a296eb311e53247b28e6f311e25146f996c529dd3d96b6d8efb263a59fc7b256dba82a051c14a90312d0a5b6ca488e1b011e4a5c79458099cde623c79b94ee9cdf50544a28e6f3012568caae85ef0bee17d449a96eb24c6074c890959323e250544a285ef126a5bacc0492632242))) (q (ReplayFast.packedGroup 4 0x3c24c485545a82a5514a659685238624d42ed82752b4e580449c901d25024c742f6916b2b124a344a2817709360f2c23d8fe324323d4c01c952aa03b24e4aa2876f128a05dc24d901ca2d75054aa294cb127e141c0429685238624d42ed95a704ea0eb48b593a31c0a3882b42d1c3126a17b42f489392a8a24ecb4281d903b652ec82b8941128a250c0bb849b1fc725147f1901ca747505449f83ad238624d449d82c327465e428e1d1c32252251449d97cb1f9a2504bf39545128a05dc49c57e7afce5054737954503b655a449c57e7afce5a148ed89452a8a24ecbe5968503b250acac157e7a82a39bcab48938a38755144a291c329965f9ca4f89431f9a24ec90c96ff2265470ea0a95452fce25147e68941238646bcb758938a93f527c4a2908725420f2c9748940a10f5f9c4a28e6f210e409c49c51c3a82a532c13a81db2385527ea4f89411cde25148138938a93f24fca4f89451cde409c49c549fa82a5514a6597e704ea02140988945293e24ecbe595eb267d470e03c949eafcf2514a0a97e72a8a02bc13a893b2f96470ca3e8eb108f639bc49c8177052255a477a91332bd65a1418882bf239e487496c81fb2dbe51ec24d8f3d12853ac64a08e6f204e24e27e6ce6f204e24e2974d2e91275409ea0a9545015e05dc1489026a8fb) (q (ReplayFast.packedGroup 1 0x5e6a8e1d1c3126a17b4aa2894112765f2c9fd965920a155168e189350bda17a449d95451286573494a5545a38624d42f6893b2f96551489494891c8a) (ReplayFast.packedGroup 0 0x128a24e4a0a91c31cde513c49a893d039e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000000040000800000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000000040000800000000000000044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000000040000800000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 155, 174, 207, 210, 215, 219, 234, 250] 0x400040008848000000040000800000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
