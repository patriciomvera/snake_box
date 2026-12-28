import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b22e44c889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1a631461883)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4c821) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa34c62855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14f86e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x10ea1b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d479875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x72064)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c698c7)) (.fork (leaf 0x16224446889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x152874)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1b435863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd619431843) (leaf 0x15222414809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb574)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18bf102ae)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459893) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xf21d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca592)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17a2844e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2c45782f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x16625449883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x17a2d459895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f55e8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e22c457891) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1887092ac)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b435865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1706d929e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1161a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0x12a824))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x108139) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc60881)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x153876)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf61b43582b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1626bd578)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2b5)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c71867)) (.fork (leaf 0x10e1a1) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1111e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14e8ec)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61cc29833) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5602c)) (.fork (leaf 0x17a2e45a895) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x181efc2a8)) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15687c)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108153) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16f6d729e)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xd219c32849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0x13224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7506a)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x107131) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x63e)) (leaf 0x1ca33462845)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a6ed2a4)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d432835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(finish h)⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18ff1862e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227448821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x13623c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x10e195) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc53897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1696cb594)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x16a2cc4a835) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1548f8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c457831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc39867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1b432845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15787e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844e899) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1508f0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2944a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae33c648c7)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1111b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17def42a6)) (leaf 0x10d1bf)) (.fork (leaf 0xf61bc35863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1121ed)) (.fork (leaf 0x1722a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15629451883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1be2844f81f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b826))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16c6d129c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61cc31853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x109159) (leaf 0x6a054)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822c456891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1722844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x1f22e45b839)) (.fork (leaf 0xda1a432825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x185703604)) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43582d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f891) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103153) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622b448831) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14f8ee)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433865) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0x112a23) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x1722d44a835) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2bf)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc59833) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1528f4)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c71863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc56891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21d432855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3946686d)) (.fork (leaf 0x15229c52889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd619431823) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(start h 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18c7112ae)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x13623445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc59897) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1696cb29a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438841) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc558a7) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a625449883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x154878)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a839) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda19422825) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x188f0a2ac)) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x150870)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10615f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2d452895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d8ea)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f460881)) (.fork (leaf 0x10d1b3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1538f6)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xda1ac2582b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1622a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c828))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3983b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x14e29451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x18620c21803)) (.fork (leaf 0x16e29c4b837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16bed029c)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5702e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x11518d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd219431845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1568fc)) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c48821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16fed829e)) (leaf 0x10e1bd)) (.fork (leaf 0xd219c32829) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c54869)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc1f82f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a228448889) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17aeee2a4)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc56831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d42a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd296)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2b3)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1518f2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d439855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4b837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14e86c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a29451825) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1816fb2a8)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1822844f89d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc39837) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x10a177) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4780f) (leaf 0x12781e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x168eca29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e6f52a6)) (leaf 0x2023045f8bd)) (.fork (leaf 0xde1ac3184b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c457831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc5a899) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x164ec2298)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x16629451883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14224446889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1121fb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16ced229c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31833) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2644a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x6b056)) (.fork (leaf 0x1722d452835) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e2444788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456831) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b7a19ac3351bed108e19a8df4882b0cd46f94413866a37c2208c3351bdd0d361a68de888170d346f34407869a3792202c34d1bc5100e1a68de0869f0d3c6e34401869e37121ffc34f1b850ff61a78dc087f70d3c6df43e7801636da1edc3591abd0f561ac8d5c87a70d646ad43d186b235621e7c34b1a710d461a88d28877b0d44693435386a6346a1b2c3531a310d0e6858365068633f21ddc36519f10e765d785d287372ecc2c94169975a05a2053cbb1014d02965d880a480932eb4024439993f232844fe439797862da445d8aa2872b25bc1c8ca2b13ed0e3e341868517a50e365e0889d156a2a221c5c89d156a234a1c4c119176d0e1676d80011db90dd60fa8bba83032ec40bf818086d70c345dd4369811201fa1b1cd311a66025e2e8809717790d562f58bbe869f36ec1928dbc869b37746ef817f977605fc3708bc2869337246068dca867737e46fd833783722eea19acdeb065237b2083cda71b4a35e46028d7a81ef363c07b8d908017002c6d08d8f1b220ccc005835706b236840838d4f1abe35c40058359069636840838da31b0e36246bc8d7b1ada35741b48d4a8667358c6018d64820f36446c78d4117f2350a005c36b020e0d646b083571aa60d5469f83511a5e0cdc19a833b06920d34199800b2146428465f400b80163332199c33319b50d361a68ce486930d24679433b8676340a19ac3351a250cde1a78d20820f0d641ab834b06a20d4c6ba8d771ac635946af8d4f1aa235046a18d3b1a52346c0838343066e33ec67e8cf719d605bc67441079a163414683810706c50dae1ac83570696362c6c68d791af60d9c6b88d5f1aa20da669c8d3117e634ca1b3cd7b1af2358c5ff8d6486cb0d94673832119d10d9619b8cea86c7197c5db43599aaa0c9c6ab435786960d5469e434b86ae0d641a58343066e34346878d0719f633f467b8ceb02da33a21acc3531a390d5e1a88d2a86ab0d541a9834f1a3d0d561a88d2c86a734540018d1686a3348c1918d24869f0cd41a58d10866b0cec19a8d0086770d2419d8cf086930d341a48ce2869b0d341a790a1213e32f21a7c00b19950d361998cd886970cd41a18cfe866b0cec19a8cee86770d2419d8ce086930d241a5909f213a32ea1a5c00b19910d261998cd686870cd419b8cec866b0cec19a8cde86770cec1a1909d213632e21a1c00b198d0cee1998cd4866f0cd466e83370676426484b8cb48677002c66143378666334219ac335066e426c84c8cb6866f002c662433599a60cce5d88cce80172eb466040098012315400543318012314c005432f80123144005432d8012313c005432b8012310c0054007801230dc0054005800a2f8c0034329800a2f840034327800a2f7c0034003800a2f74003400180022f6c001432580022f64001432380022f5c001432180022f54001431f97662ebc5e7431d97622eb45e6431b975e2ecc5e5430b975a2ec45e4430980162ea400442ff974a002a17ecba100150bde5c3800a85d72e0c00542e39702002a170cb7d00150b1e583800a858b292400542bf91a2001a15ec8cf000d0ae64668006855b232c00342ab9192001a154c8c7000d0a9e4618006854b23040034297917e001a148c88b00050a3e44480028517221c00142899106000a143c88100050a16439800a850721bc005427b8dea001a13bc6f3000d09d6378800684e71bbc00342718dda001a137c6eb000d097e374800684bb1b9c00342578dca001a129c6e3000d093e3558002849b1a9c001422f8d4a000a115c6a300050896350800284471a6c00142218c02001a10fc5ff000d08762fe8006843717ec00341f38bee001a0f0c5f5000d077e2f9800683bb17c400341d78bde001a0e3c5b5000507162d98002835b16c400141a58b5a000a0cdc5a7000d06662d28006832f168c00341958b42001a0c9c59f000d06462ce8006831f166c003418d8b32001a0c5c597000d06262ad8002830b156400141838aae000a0bac555000505be2a9800282db15440014155800e153c0024151800e1534002414f800e152c002414d800e1524002414b800e151c0024149800e15140024147800614fc0004145800614ec0004143800614e4000413f800614dc000413d800614d400041378a5e002209ac52d001104ce289800882631444004412f86b20012095c3570009040e1aa800481fb0d4c00240f986a20012070c34f0009037e1a6800481bb0cdc00040c3866a0002060c333000102fe1978000817b0ca400040bb864a002205cc323001102de0cd8004816b066400240b3832e0012058c195000902a60c9800481470644002409b831a001204cc18b000902160c480048107053400040818292000203ec147000101ee061800480f303040024077817e001203ac0bd000901ce05d800480df02e4002406d816e0012035c0b3000901a603e800080cf01cc000406580de0012031c06d00090186034800480a3019c002404b80ca001201cc063000900de0308004806b00e40004033806e0002018c035000100be0198000805b00c4000402b805e0002014c02d0001009e002802b000d00960028029000d008e0028027000d00860028025000d007e0028023000d00660028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1652052c3a7177900765e280a5003a00f42d98bb48be329045df45ef8c1619322eacb8f174d17465b18b5917a516f62668c2d098515765548bc285230a442ae42bd855a0af447e45b785ae30ac16945a1976a20d4304864c8b3f0a5c15288fc873b0d041ce45979232244448043f9978e0fe42618c2d099916565e18bb5106a182424a864d03e619dc33c831f17a622bc5ac8abf155912b631a86410cd512565c88b6310b62e9a1e4c3c917862f4c2cb8ac115550f265e1811115462b041e443cb978622bc0888aa3157e0f265b18bd2873b22945e0426f97721c541378712830306045dc411182222f0a13acbc3115e0ab4088caa519662aa200ec01d178902b610d84ac814f09d41388710803b00bc016803f177200a4030803d176a02940888355073a2f1c2c28a13177e29045dd8041092a0c442d48595014a04441aa8bbf148212540068019014e02b400e83cb026e0f22256c4ad063d165648d8915120115062db8bb8892b00b40148061014a0444006801906aa029c056801d07962efc52084d10bae04d41e4439d86422efc5208bbb06aa1524182831116da0e6c0bf81fb09322f0c5df88bb12de26d21cdcbbf0b421e7c289425196d21742086c10d1769060613b82730e210436509859f0b0e15e2057c5471369029605785ef176e043429d8251007e00f40308041005a00bc014802b00062eec0ff84d11826029413f8bc5177607fc2688c13178605fc5e38bbf0642175c2528a3d117615441cd85950a82175428f8bc3178e2efc5dc8bb50642003c2c28a130b3216e441a88d70c2e24044ff864d12660714143897f12e607cc18f831b177a12541ce87010d5e06022abc4df045a1322256c557057223f20c3cbbf0b7a071418f88ad137906063c786ac815f17bc5db810d178a2f1c01f8bb9007a0104016802b0a3e153c11a82d2814b007c00c800f001a02940c080af095a061a2f7c061005a00a45db853b021a0c845e28bbf147a15222f6cbbf16d213ac153821b063d17ae30b8b9513f90e9e1d28c39074d155e10d85568bb70c7c24e88d5111e240a2ebcbbb09421342257c32d095d112680d8449203912be2408441091e12ba2e9d06109e2418a2a4cbbf177607fc26884a502fe12641cb8549178632cc4bb85d1917626d22e0c90b122e24022dcc8ff193a23f22d3c9d717a515ae839832f20e914ce5df8b6d0ad626ec15385a685c314cc5da425185c217041708251176e16e45e245c1978e147c5e245a98b522eda2d0cbbf0a8e2db42d045b9807a2ed42918a130c1628e44fe896f177d16de12982570e2116d6509858c8b67148c50985b191ae16322d7c7a70f4a0c6a2d6c4a3164d165e5ac8a950afa2f4c56e87791611151e4bb859685d72edc31e86450cd50b861288bb706aa00f45da8097007e2ee40308041005a00a40158321001a2914509854f11ae182c2bc86511076210c42085870cf20b5416b8bc7044e08dc4328547177616b4170817f03f60bac5e1849917890bae5e38b6b097a128c3f18bd305d612c22d6c93715ba24022d5cbbf12de144c5b682a70fc6097418f45a98cca31bc33342e18b221f741708b6717a5169e2d185130fc609742d2c221063d168e3d0879f063515e62bc8bb48b431f744da87a10f3e22cc18d459f976a20d4304864a84a309445e240ab8c22192a00dc01b0155094601e8bb504a2147c5e38a1311ae2e5c2a28bbe8b3b148c2cdc8d70a890946128830d1775166612082d28b270c6c2bdc7010447088c3894251805a00f45da80970056164c1284533942615ec41a85328b2f25d418d4593807e2ee401e80410a9d07fe0ff8bba8b231f9c64687de8b1b182c2c5ca3513f5161e421823505a916165708ae917820f7c23a4581843a09c418f457d926a24dc5e9457b976a0b5c1c488430af3192c63786488ad72efc45989b484a30b4c12882d68ac7210c27e4561843e0c7a2aec2250635156e10f849d063e0aac47e4559883630e420e452d95d214b462484748aaf0aac18f4555977e26f465589b68aa70afc18f4551924e3274492454f976a20d4299452d95c22ba42968bc08a9b2ee4388890104ea12722a5c8a116862a12227c44f177915265e184a3072d151e4be87a10c2216ea2a2c96f145628022a1c79d16d61f7229fc97b063514f63ce8bc682cf059c3628bc08a7717b45df4539861a0b7229bc3df07ca0e5c5e344c7898e2f1a29ac8d5112623fa299cbb51426185c325452f977e17b4052452d87ae11e2295c31f093a22b449645259782105c20f80b1088a0c7228dcbbb02fa12641ba42a7936a0a9c4dd451396da1f72288c17d0865141e36d831a89fb089c16e44f7977e22dc4da44ed85ba30cc16b44eb937a326c4dd44e7977e2da44ae89b489ab2bec268c1f9177512f60048b8f15ea2d8c5d344b7900a1272259c929193224b2258cbc7165e32b459544ab976a024c17480ea8947297c530831a893b24e4499831e892b0a4418d8a6514c229545e38bc109b21312248c56f1272240a246c64f176911c61f584ff098511b64e2846c889f113c4cc846d93920c7a235c6531769119e27f85010fc511960908123063911561f28a5d1781114e5b68bbe889f2ef44ca82ab133111361be837b06150e464ac8390887f42548524385870a3b9a21ac3851dc910a61c28ee2884f0e147704425870a) (ReplayFast.packedGroup 6 0x17a45b68a3b137504d65da8a13074e18c42bc8bc3015a2efc5b4896f026a31ac0eb859f137d04d65df8a3b0bd904764df8c6b1371044e08e8bb6815f00ac016803d007e02bc017801d00a20184020800300520c8409a8113177e2ee45e38585176a161c13780a70a822eec5098a3d0b72154c08685e9092a152443287e70fbe09340d68501063614d444a8bbd17820f6426c824b0995167e2cf831e8b272f141f584970a0515ee4ce8bbc894b0a1c46d89fe857b0af45e2428997860a2444a8afb094912565df85e9178617ec5ba84d510ca1f7a15ec3eb045712642814113976a2ee45e38587142615ec0868bb9178e16142f88bbb176a0af42a4822b10ca044c30584948af7154c5dd428f976a235c30589010c9a19cc24e4287850e0a3c47f4563937e31b44de42bd977e2f0c5ba8a3d0b7222ec2b1855b136e17842f3831f06360af444e86db154a2f0457d84728ab72ed4056855b0c91158e5df888f050e0c7c2f089b4894b11cc5e04223942617d2057c03f177200b40178bbb04462b845748373178a2f0423a84771786129405786d50a6e2efa057cbbb007e2ee41118bc5005e00b45748477094a11d45708bc106e6000c19080ae8aab168c2aa8c690fc115465e185dd0bc60c7c24e88af125e0a4655188d50a0d02be5e18b6b08aa2efc45d8537147a2ab436d8291015d088e09a8061007e00b4028802b005200f4020801d1776000c19085510446154a2aacbc316d61b543ee87e50bc609ec1cd4549977607fc60984d087372f0c5b584a305d72a9c64c8aaa845716e418f889d178211cc24c8bc4844717c45dc8bb5177e2db42f4822310860b5416b823710ca044c3f182eb0fba16a412e85b90b82155415585a484472efc2f48b6d1776088c2a080a70b221f8418887a305a5088e2f88222814f029c5dc4223977e17a45dc854910ca0e6c2b185470456088a2b1cbbf16da0a9c4dd89b5063e22cc11085a30fc5154e5db830d023d154609a879d007a2ed401f8bb9106a01840208003005a00a41908bbf16da154c2f8860910aa17a42a887dd02fe07fc089866b0ce60c7c153857b0a8d154e5dd801d00a200a40158bb7061a047a2a8cbb90a82029c3f2452d8d6a1ab2239cbc508e6311c23b450388e62f1224ac1d703e619aa196d04b065a41321d3c83510860e9c2b143f9942612521d3cc2f05a90dce2968bc48523151c4df827583c2154a09ac01d007e00f40288061008200b4017802900560c842818bbb0c0a2ee45da800305222eec1fc8bbb00060c145da8bb9177618143098631178617c40ff84d109aa05fc09a8373142616840f983a704ea154445d8bbe87f30c142db4291978e1614509829102fa07ec24c8bc485232eec1828bc3178e2ed45dc8bbb0c2617c40ff84d10b3213540bf83730c12172c2d08bbd03e60dfc5df83f90521140e015802d007a2ed401f8bb91776184c0148051003a01045dd8605176a284c2bc44eb860a16620c3c5b917720a442a080ad063e061c447859287f322ec300429197862f1c5df88bb052217fc0c08bc5154a140c1fc4291977e2f0c2dc8bb9015a0c7c27581870be6223c148831b0e021c4a1bfc37f0c6f235c4ff4633a03640745628ac7063d02be5df88bb16d202ba1d3cbc315ba2b9c5748bc508ea124c53183a68a9315245e24631977605f40fd84991789184e41a83050ac518165db8603862e047a300c6570aa117e608f8bb68b0f20d42c345f7863e226c4ce4119976e2fdc08c45858b0a2f122d9cf731f1114ce2fb85328b2b3f7c1958fe08a9b41b42ca435591422f0200ec01d178909fe5db830d023100762d98bc70a3e00a4017801d177616cc5e3803f177200f45da805100c20104016802b00060c842fc861306aa09fc5dc8bc70b0a2ed450988350b4207cc46b8901093a09bc2a688150b1915365dc8bc70b0a20d413787010a82060446b8901146a18241aa85b90a9a043c2d48911177e28ac5df8bb9106a2f1c2c28bbb0c0605fc2a081fb015a12643008bc28c072ee441a8bc70b0a17ec24c83eb08e515365dd81ff09a2304c2528289063607144ff427f84fe161c301810f0622183c2a686730c1619aa2a6cbb514262ee42c2860f0b52165c3028541177216145da8a130c0a06041378bb90b0a16e45da860b11ae19342a687e7035a093418d828909320fac2394613976e0c3408c460f94762efa302c49d11ae2402301c02b005a16da2fecc41099516061ef84c48a9b240449985810a990a265e188b5051215722e5cbb9106a16e429a889b0b9617142fe460196ea22ec4db45fb977e2f0c5ba88bb154a26dc0c080ac8bf32ee408682e1061a2eda2d9cbc50bf6014401e802b176a00a400e85b30bf117fe0c085410ab917ee190802b005200b401e804100c2014401f801d0bf217ec5dd831106aa16dc2ff8bc48bf717ec015801d005201442fc8a3b177d17fe5dd8311176a284c5dc85a10cb615222fec31b063e1c0413745fb8bf62f1213fcbbb060a07fc13f82d28bf70c84001802b005200b40308051003a17e45dd83550a660c142a444958c16235c4ff8cad0b190e9e5da85a10cf219dc5e18495074d09d62dc85c104ea04440c0831e8bf32eec5db830d023117de5158bbe8beb185c5ca88d713f514ce5df896f0a6517ce2cf82bd0ab915ae2b590788b2b15ac83b43a78792))) (q (q (ReplayFast.packedGroup 6 0x6ac17382da86cf17a428943598ad223fa18ac31510ca2eda123c249048e0c2a1abc5e90cc90d3e2de8bc6869b06ac16a434b82ca15421a4c3b313962ef219ac4371785059e190855e82cb05940b38bb881ef25944b0831a81e73d2c1bc8f4c81b727ec65289f680170d2434b8335069a0d446ed834f07aa0f3c005834b06ae0d646db8da51b72358c1b380f31aca358c6d38da51a6234cc06d862f176903ce69c8d5101ee35946b18da71b4a35046a180f30caa2eda07bcd5f1a9635746b98d8701ee36721e7c3cf1ada0f9c0838d8287ab0f9c08383d51b0e367c0058db88d2f0cec70243499c36386434b8e070692382234bc3511bae102c21184018676380a1a8c4010d2e0f4c6cf835107aa362234bcdb507a636646c78d911b66369c6038da487a70d446c28d8306ce0d4e1a18d6886a30d0c1e78d6e86870f4c34b869906a20d4c34a83428d330d8c69b46978cbe351a34ac695176e34142c78d068d2b341402f8d06800f3b340038ece8d273c1c0028f088d233c544718f16821b3f540868fd28d1f1a3c5e0903915c640da347d037091240e20d2c1a520c6138483041a59782069483184dd20c106960d28bc68d134214198908687b74234004908e87ab0f3c6b983db0cbe0d5c6a743cf87aa1a241b183ce8d13197c6a543639a620d8c5da80951a651a165df8ef9117a3bea341c03d0636237c4fb466f97820f5c292466982e6080c0fe46639776081c02984d08cbf350429d8d428cbb36946d386950d1e0c7a32dcf451eb23d6c7a58f4d1e7e30fc79b465991ba284c2b388fe83f32f1c5978b3112f6168a0facbbb03ea02640fc46578ae2194e50985b88ca30c9c18e464f9136241a323ca1b142e2f4a322c7ef0fda1272321c94517a51906492892f0b06181c18f893f17a5181e49e8943063d159630385650abd18fe5db85dd0cce08743f1463d97822a2464a8a8a8c7718d4403857c8c73264c5de46359012202c24e4631978e2c9c6538b2e8c2701ec03a826489bb1374307c4e1178113262648bc68c0b1c545dc44e1968e13845e341dd976e19a40ee86018cea0c7a2ffc8bb137d17ee3288bb48beb2ee40d18bb902ba080c0f4405f80be2eea2f9cbc1090e0f8420b45f1888a111c18e45ed819e034418545d587ee0fd418545d3929a255c18f45d1977a228450489631686172a0eecbb70cd2077433245cb932a2ef22e0ca85178109d65df89bf04ea26d22d0c2950639167e04980e68b3b1a443498bd28b232adc5598ab1156a0c7c345868d17a5161e80d8ab9203915564ff8c75140115461328bef04d10d06278834114fa1062244c489178914fe0af855886c30d8423c4501978a11ec61e847489c72f04223815f083912b618681a109d9115622a8474892b047c18f800508c90f2e5ca897d0c5227da1e4c4550a050e9e5de83b709c60d041cf439b9eee26247bc43738f021df45e943118efe1e145e9403d92fa14fa00ec03d178e007428f8bc485c31e6c3cc828f91b60c6a144c97b05110a1e143828991b627e20d2d06120c6174c0c3cb4b177904d63fd87f517a500f65e2803d176a0074509859d177d04365188bbe815f25bc5df404193b6275418f403f982207ea016c7ff17a50076017802d026a2f1c5dd82bd17862eec015802f005a00f4020803f177200a4028801d015e044c09a8bc7021a2ed42c385851426018400183210c1e0a3c2a080a7030e2bec26a81fb182212520c3cbb9178e16145da8587021a0a3c2a08a13014e183c5dd849517722f1c2c28bb50b0e04341478541142616e40c0828904de053c307859f074e2ef4637837f09d61c0418d81a5030d0a664dc8bbe851f2ed4509828e85231274480424b9c6e39320ebce8505323a1a09ac02b0052014400e80af022600fc5dc8061008200f4001802d005e0c8409a8ae906e62f1423a84771786115457d839b16d6075c36a8aa3155622d413d855483af00bc016803f177204d41b98bc3064200ac0148003003a02bc028811316d62eec5e28ae908ee128457d847508aa0b841258bc303ae06942a8831f093a317c45782911255092e01480af178600ac028801d0496044a170c02b005200bc0168003007a0104030803f003a02bc0288113026a0e6c5dd8bb905c20c44280439b97720dcc5e18bb514260e9c1cd865904950e6e5da8a1317760e9c3398add15ce0dcc5e28ae908ea11545e1847715f6127c33b867907360f245dd83cb02fe0c140ff43c9863e124c18281ff02fe0f2452185d4874f2ed41d3860b0c990e6e33b86790ba104d6030803f005a01440158029007a2ed4020801d064200bc05781350b42044c256839b0bd22efa256c041005600bc01e80af00c200fc01680510052007419081350b42044c5dc82e110ca14021cdcbbb177212b42a080a7073616441888548895b20d442182d7061a2194256439b97862dac36a80a703021f843d0839a8b43044c5da8bb9074e18c40c0826f0a82284c2bc8bbb0b720a242d081a506361c0418285b68b4318c41258bc28b3f172c18285b684972efc4b78a3b04a104d6015802900a200740578113007a2ed401f8bb900c20104001802d026a092c41a884305ae2194280453597861b6c1cd44ad8c8218d4256853398be19ba280c02b0052014400e80af0226000c1908bbf0bd214ca125cbb5142615e40568bbf12de) (ReplayFast.packedGroup 6 0x3e7c7d9473b9ee63e2a39ccf471eb91cde7a48f5c8e6b3d247af4733882a3cca1c2ceab07091cc675683848e5f3a0c74b472d9d023a5a395ce831d311ca672c8e6c8017002c72247278016390a392cd9507f50d0e39283431ad51c966b38d8087b741f41ed4423a0f60f6a205d07d2101100683d908086670ccc71643bb866638aa005c333001638ba1a8c3bb1c210cce39284010846102c19983511bb11c961dd8e168e470eec70943dba0fe0f6a2b5d06f0ad5069682f81a48e4341740d2469da0b61a7238fd0590d390cb681a832c8b2b40cc1964573a05e15ca21ad02d086910a67e88428884f3f3c213410d9f9a16540868fd88b2b16547f246939e721a463178f24882b3bdc20a44139dea104a203cef3080d1a1677784048c5f001c31786911dda1a1477e46918d263c2a317c6911e310e1675e838487fb3aec1fe43d19d720f42212ceb50779001e38e8425000e3acc3178ec2800f001c768471d9d3a1c6e74487199ce61c5e72f86959c961a3e71a84119c42100e19d8e0a87f736ac1b2433b8d120cec20884031b9a36a41fd433b867637f2344cd930cbf359c6be436399ee0d8a21fccf506c50f6e21f83db0d12422a1edc3db212510fe21f865f0d12422232fc3db21210cb619690490d1e40fa196c32d20a515ce2b990470d1e40f22b9c32d20a110d621a90450d1e40ea21ac32d209d10a6214810d1fb910a62ca8fe8884f109c0868fda884f16547f34415882a109c3428f04884f1a4c78944158d223c82209c413082a1a1478144158d263c42209c6911e3d101e20384130d0a3c02209c6931e1d101e3488f1c880b101420386851dfd101e3498f0c880b1a4478d4385870a10143178eca880b001c76c43fd886a0ff43178ec887fb001c76b43d188520f443178ec687a3001c76a43bd884e0ef43178ec4877b001c76943bb877610541998dd3080d0eee19d8e0086cb0d94209840507fa373a1b2c33b1bfd0d8e1e8865f06c60ef41b283bb0d290fc62b9804717690f961f88bc307ca295c5e04643a08210dc8214641947a2efa303c7eb0fde1fc43f68641115e0c7c2c189290c0e190a24ac5e9176e14ec2f08494879f136c27984ef079d054e19281b302ee054a38ac2e702c609a2389c00111be22d4446407f8646021c03f459d8646031c050807e8acb0c842b2452d864a14b229fcbc1088e14fa2c8cab1156616742c8432b8656277c52741b1864a06c40bc81528a6f0f5c29b4711862a21aa27ec2e909f90e2e002838a88e32f1c5a28a591651047e2388bc680972edc031804b023d1c3e4fc8c731401079e16a8c1d05b107965dc81e51812079a08cc11902250a9e1538bbe8ab315645e040c5864e0312265c4cb178d130e2618bc6899b13345e3443388662f0a1d0c3a117791c36000888c8e172a1c5e04709954a2f0a383caad17851c165538bc2865f0cbc5c446ff800a234a37ecaa3178514a65558bc286630cc429440eb81d62ed2325c64b176919263248bb48c9b19345da46fb93362ef237cc9b7177d1bde4df8bbe8deb265c5de44bd946612f219cc00106711bce4cc8bbc882f105c5e046f1864a054a1cfc39f17790e8e1d18bbc874b0e945de43a987522ef2377c3290ded1bb6191807e81cb03945da40ef81de2ed2073c0e7176903a60748bb481db03b45da403b864200ea0fdc1fb17750d6e002835a883f107c5e0441b88362f0220cc4191781107620e8bc0887b10f45e1443b88762f0a21cc43917850676194819c83ef07dc5dd41eb83d62ee2375c1e5177101c600180708dd3079c5dc41e983d22ee223dc47b178911d623a8bc488f311e45e2447788ee2f12356c3250d5911f623e8bc48dcf2a245e046e595162f02371c71717711b863888bb88dbf1c645dc46dd8e262ee236cca8d17811b5e1988ba28da726ec5df46d1936a2efa365cb2b178d1b265978bc68d8f00245d3469b964e2f1a336ca83178119ae5988bc68ccf2cb45e3466596522f1a08bc117176d045608a8bb6898b13145e345bb8cd62eda2bbc3230b7514c63328bb688a319b45db444b8cce2eda1ffc0090a610d4e225845117a1011e023857717710cce1ff83331b5e36c46d38da5020e1a6c1998daf020e36946d38db10cf62edc6c88d951afe0d4c6b180d91ac91a6e5da8129176e363c6ca8d7f06a60f4e6b186271ac90cce34d83d31b22363c19983d31b1e1b2434d86c706a636046b383d10cbe0d8c1de83650d2a0eec67a8be719ed1b261e98d8f0d362ed46bd8d7f0d8e0d4a199cd791afe0ccc1a946c79ac603346b246c5844e1afe18382de8d6f3e8c0208fa483c7078c5dc46ab941a185c1cc46a986ba0d7c18544e7977e22ec27346a7977606cc0bb83748d4b27dc64f89fc89372f1423d84791732126a2a5c54b17811a8e51a88d712591a861f1830a8d3f002428e85308237046c5db46958d2a34221e9c3d31b3106960d290668d3b0694832469b87a6366a1b1c3631a69197e32f8d448d333a143f98e868d2f3e8c4e58fa48cab28bc5db428994260a244fc88dd0635193e483890515c215d45dc8047176918be76083151d7d16f67498e85186a3a1a2c7cf4b12763d322afcbb501ce2fec072449b91c627da21bcafb09362f0a1f3c17d087501f6040807d06e9017e02f858f176d0f5624e864f063d07f60fe8bba879f2cb44ae8bbc86f3)) (q (ReplayFast.packedGroup 6 0x243655c845917851c9e41a80931769002e3218727122e3874452890d0015245e1dd800a914b222c7034871978a3fac1f28fec8c8737240b28dca887f190c5e2436386c622945da8575087d110e2218871177921be7e48fc710de28845da490fa1060f6a486c3510665242e30e85e30aed21d6065830d10e923f65dc8043090e058c0f148f395aa2b4c18f4771877e0f045e8463f84061dc2283cbb70bba18fc3ee85890a0d23c650a870e895b032c25648ed9b4e04a46d248eb81a627e2474cbb711a71874310831a854b0ae415286f880b30164469429785560a5c37b48e796da2de426648d3808600ea0c6c5bb031a14c2468cbb50cea15b440388cf98c61932407c5dd101d19de33b867917a5201e4038bb483bb2edc18f858303b923365db86730bba16ea23fc49908fd232e5da883d0ae215e2464c1b7061a16da33fcae309122f021a3c33d06710aa648082a911fd0ce61a383388b532edc2f485a88cfb19fc33e8bd2918f2f140d5848708e923161868bb6918702d418e4869893a21a2460c49d063e227448348bf94a21b2a433c867120d0dde1bb831c90a712045e84851860a214a0f0c6d110a21bdc0f0831e91732efc5b688ab8bd21b42440c0931101085e71882171c65229e74287fd1d0d0d9670f84048687178c3ee41078686041c1b248a5887e011c1b1489b9e563cfa44bce310ef638ca2b2c5890ac9223e5dc81a10dd5223680d8ad520390146075805101cd222e718820b1c651bae5dc831d0ed20114375422184422efa08ec11d177d0cd65e18335187610ea36fcbb90d761dec36f48899ffa403a443c801063d2216200842291073974732488182c6098a43fc123176d21f674288011d0d172e0b1841c84bb1f8c12e87dc843715ec10d85ca847f224c386423d847a08fc185487b846208cc18548798b0624a243bc56f15d220a243ac2ed03420b5a439cbc3201611243a5901320462102438cee9073a3baa405c80b177d21be7e387651f91110e77488a31dd508862f086d304421f8a220c443088121ae37b81e10da10b9617782e517a11abe35786ac8fe32db42f4836704ba1f8a3f5c7eb0fe121a618f83d51136219e62d89048f8f1fb43e348659b4e369409d81410639217e42f8bb690c30c7c23688ad1381217e18681148fe31fc45e9485d9f363eba42ccfaf1f7d215e1868853836e0b4a428cbbf115a1bdc15c892e9017202c23686d28b330c1c2cc484d893a0c7c456892e90172efc63685e11015065636e81950dbd212e8099022909306dc5dd484786920c72420c5950ae615ac38f84010a9a108a1a9c353063911062208bd0895b0bb4256483f8fde0c7a41cce651cf120ae3c186e08ee71dcc5e2482992023244481481d978a12643e94561977e2edc2f486d3054e15842dd480f8fde1f8a406c7ef0bc21f8a405cbbf08da0c7c45686f683372ed42b689010f46066c63185fa9013170c2bb45f784f6097c3f2419791fe065c483444f977a113c23685cd0bed201e2b686750bf520165e281ab10072f1424385008fff2edc33985df0b751fee5e382350ff3137c26247f5977a22845aa85ca8c1f183c5e247d98ae22b8447f47d78bca15da3eacbb5143a15c45da85cf107a192a3e9cbc5036e140a307c1b70942140a279c4f30c1d1d5e5de85cd0ead1e8e0cd81970c990a065e087770f4509f613e828106e91f4641787b910511f3e21b84a112491f2e5e086e50eee064c3e4c1990dc11f1e36a87e48dd72ee43758c0b03d51efe0d1822a8ebb12743fd875c8f7b069c18542eb85d62f0a3ddc30505bd1ee6381870106351ede2b481668f67010c2cf47b182ae1ebe0bc86f08f5b055c0cf86f08f57077c10e85ba8a5b1c042964757977a22843ab47a9863e1274457892e8f472f0436c86e5113a1b0418f42ad8dca0ab42e0479794a6295418d4795912a1c323c0c5dd0fde1df63f38c810fc5138627084d90ccd1dde55a8ab7063d1dd61f283d707d62f045a28664812f025c5da403f977600fc268477388ea307c23e46a187c21a822cfcbb505e6167a3b8c15f03d11dbe5e384df047613222abc557178d1db619e83388ed705dc37847698406081c18e476781260e82278c30505da068416f44e189c213c45e047658786287c5de476398b22ed40238a151412039c3b0c09317791d7e52c8a5b06351d762be87f509391d6e52c875991661c323abcbbd1412172a3aacbb501de2fc40744753811e03aa3a8cf7d1f311c967be8f928e3b3d447b3471b9e4e3cea342cf271e81109621286848e333a2c74f47179d163a9234ac5271ce91a4e7308e748d23398473d44118822393219dc33b1c511a3e7068e288c5f0cec71144059c1a388a1dec0070d263d4a003c0070d223cf2003c62f077a10140038ef08c5f18bc79443bd8d120ef438e8eb68d13197c38d8ea08cbf14d438c8e8c8a6b149c38b8e768a4f149c34a8e628a4f10443478e4e8823100c2088e3888070cec2018e2486d30c8c009844d06d10cee196833b1c1d14360a2813f0a690f365ce8846809b0f3402643fb8a4e14321a1c3430e490d961a18d9506ca1a246d6432d86860fec32f8d96834b0cb40d24721865a1c822cac5950e411d3e80b90288e9b4064813474ba02e409a3a4cff5200d1d1e7fa90048e8b3f0c21447439f423ed23a0cf9f1f691cfe7d08fb28e7b) (ReplayFast.packedGroup 6 0x2efa2d0c9bf051f23741474453977606dc41942bb976e28d429842af8c22170c3c58a1e849f1bd45da412b82560c720f6c26300e609a20edce710d32061e73c8e8e819b2ee42b88942806300c44b78bbe80cf2ed46bd899a806300c41278325178a128c5e18bbb093206dc1f2875f1782121c23d85230a3e261c47180cd03da0aec1578067178a128c5e18bbb093206dc1f2875f1782121c4c388e308f6148c0ed8bbe80cf16840c38a01142a114c31f802102c6019a31fcbb517760c743b480450c7e1522229ca151412114a31fc03901d1114e5de8bb51352023c02186f500f2114c05245a18cd22eea229c0c100d20c2a0f6c4a317861d7c5e08bc507ca2eec018822f049e12640db848708f6148c4c381ed09462f0c3af8bc1178a0f9406681b705da24a429c8315060a2edc1b38bbe83db2ed447181db177d03365e28499036e121c23d8523130e238c0f68bb5019a032c4fb82c9946a2eda0f6c6191379076e1ca8c710a8900c618d803d051600c445c8a2f177d00c63af84a317862f141f28bbb093206dc5e08487130e11ec291803d0636000414585a105922edc18686630c7e2ed4494803114562efa0e6c045040e07b20c3ca2b177d019e5e284a317860f943af8bc1004a111422989df0ab2061c3334031976a0bb44718bc11402285433785f1006215645048bbc806305640ed81cd01ce15240338031061518fe5e284a317862eec24c81b707ca1d7c5e08487007a11ec291898711c618fc447ca0118e227da31fca2b177d0b265e28499036e121c23d8523130e238c01982c914622ed430c89f7146a2edc06a888e8b432f145e18bbb093206dc5e0848708f6148c4c388e30b4228ac5df45a19782121c5dd81b7178628044fb8c71176a0334176863f0cde16845048bbc911f223c1854a318bda0b24447c1590f5d19be50a8a09177a2ed404786f5024222e45db45a19782223c010866e85270a4c2d04a2d976a032c2554a258866038421d4a23831a09742b04a2192da25c418d4a1f92e2179c2bb466f978213bc19f866e9437188c50b4853890a214a2dece950b7a39c473c4a1985b62ff41694a1792de28bc3524a0f976a20f450140af8c8202bc352492392c6248a505c30b0bda00ea502c8a710fa0c7a501cbb5142615c432645a584ba1f8c2d28298935b128c4d64761812a153c504876093fb031c064830a93e73ebc8118fbf2026109c4f7c8a3200120ce25083748daf20cc56f86d693db28243b089da93d7024c2e849e79786126421d49e388ae2ae45e149e18c5618a418d4119977a0cfc08c49df89461d7c5e185f10839045e08a8bfb022d277629d86d08f5f06cc3d749db942a28241d243a994561b421d1cb6d166504665de83a917e20e8a04bc8550fb9015602a8118812b025404b49b5936a2eea4e9c79d16d62cca45bc8b70e19272e5a28b328d070e5451588e10d05271e5dd81fb17d207f24e2c15713870bcc13149bf8c2e26f650989f89377056c20b49b991b61e522ffca2b0bfd18b650a8a09074103be30b862d10fe03ba4dbcac90dfd26d602989b3862e0dd22a7cbb50ae2153a4d8ca51135b2da4599487f8c2e188c43f8bb4819b03343138bb68573163c7aa4197920e065c15c831e8faf18743eb49ab96d61a6a4d4c0e700de03a2300c6730c01267646b8a1313f502a613180a904cd1606092812717a1078e5e384d90b0106a60d481e28b5b2f1c5b585ac8edf2f1c4ce83f70ede17524cecbc709be132c266823908991dbe226876e87870f0c46b85549337041c19688ed1b1d21ce30f870310df16243db484189be0e82321ca350c4627da1a9cbbb02e6080c0fd4099978610cc21e809906a50d463218e1f17762ee4704888b06a2389c71d443f887e21ca3a2c43f10811c8e4378744886b10fc21a410d90de043232fc6430e4510962218424880f110c20343638c860d8c32f8ea48827110c209473388861cca1ddc64307752666321835086770d8c321833a8667190c19940078c86110c1b180068d2b190c1b186948a6b190c1b18534877b0d8c3218443077a3d9a317c3630c8618ba344c64306c61a22438c3630c86197c74f44118c860d8c20844038c860d8c201432d8c860d8c19641078c860d8c08345278c860d8c2938e7a8e53002c3944595887e16520d2c43f03491c8621f87208ae710fc2b9474990e21d223a3c8710e8d109e4378426885321bc7e28428932f21c47f848a390e23fca1cec8a3073a2ef20bdc17b0de1265618384fc932718744be89f6931f2f0418e85f1067e10624c5c1e300c207a24c4c1bf03820c2a4c3c479184211f24bfcafb0a051bd60768be501d508fe45a823e8de71bd464886f292d725a44b5831a92ef12640bc8374917f2d0c45f496181fa0c724afc1f7183e07fa4abcbc5094206ec28149559d0a0a8c7434953977a024c277839e92a32f1c3ce8b6d0d35253e2f08298929b0ba40f3494b9b4e19ec6d249498eee2944175494794a21ddc3724945836e0c1416d4943907a1b724a0d01b11e6407249fc30701960b6249ec3630c86104470f492985da06ac16e49279456280a491ca0913f10a565da80e917de03b2135c08d052a09aa48fc17d03f92206277888092370c1416e49199e7e3c8c795477f9c62222c3bf8bb8921f15ac38f854d121d245e3ef8c870fb90d0e42a879b0685)))) (q (q (ReplayFast.packedGroup 6 0x2c5257cc8a115f12c665e3896314d12c565e389630c62199c2798cb104c6058c5e046638cc63cda588d0690c4e41aa2decf610c223d8a235ce7f0b790a8e2468c5908d50a7e151829f06391dae0ac876a961f391c11b8e488837107c607841a907727bc80947bd91be238418d46778cee20ec50141af835e1ef238cc71908492c2e30a8a1311ba27ea584c30703560bb4065851f05bd2c1e06c8bb71b2223b42014299977e0a6465486f8960b19fc23b470d8636288438643d382b6054a196c0d9176e363c4a5840280cf0364196806681b3358c6b283d301b22eda581c8431e8518e65de8a1d0b9e18e2580c4d907be078c61884cc95ff25cc0f145cb9782121c2e5479190423a6a3c7c78f0f220c6a196c32d020e252c6c84afd8ace2374509890495f72f141ef851f10092be65de8a090af52bde0db87ba95e7157464d8528869b0b9c11a834c83532ee402181a88a4b2f0418e833f0a492b9e5da812315cd2bc61e88e8f1d451a1e0ac841687a31a1c1e844258d0e10921fec68707f91cc63438730870b1a1c1c240078d0e001a1dec6870779135e5b6878d0d35134e26984d704092bb611a82e9134d2bae26b833095d3147c55f4ae7976a01143aa42e1978a0fac23c42ad91ba0b8213dc61f055a09ec18f43a392de0e8a572cbc507ae2b8e243847895bf0b9c3dd4add8cfe121c154857117712b6e65689fe87f328d41fc4ad9976a28742b8864a95af2f1c5a4895d0d952b565db805d10bd2b3e0b182e710f6022c1314acd978e2e54565c96f0d352b265e08161088e1072441c6971f1d20a674985bd0d32220a1eac49d07aa15bc4144ac789de098a562c9e3121a0c721f2c3e517892b0e5bc84ff0e112afe4a28bfd10a12af671887831c652aee5e186fd195e1c2255cca0911ae155206ec0dd17750dde4698a1681e73d2c7a680f306ed2ace5a189b0906f234c18d88dd13fd20b650484ea8fa720b441b8bd28aff2e5409f813d0c561a0a273c005063d09a6134826505ea025432544bb8162107a13acb950b5e26c206ec37b177a030406e80010afe2efc25d897304ea12ec5e284c114c22acc17c89e111a6139a2bfcbc309762072273c857176d09d65df8b6d178a20743e98437145622ec27383970e0e179c36d86d504ea0c6c470857f0f9d2ace4b98a0909d5286e5ca8a1a89d728ac31b41b9837213aa558c09f00d9174e7a585d31e992ab636d86ac955718845224aa989e6136436446879d620bd475743338666387c713419983320c7a340c6810d0e0c7a05dc26301760992553cbb9008e0bcc0f54aa58bd2288a551c31510aa16da4edc8b30b120c6a3fcc5e903191c2e5048a1513b603f41d04511978613fc28846e5978e11343fc4059835e01621b4c9fd06d1187e5e0870b19261b92104c61b0c3e0c6a102c209040a2f42550c31d0526024454fc06f00ea01ac0624a9596e21b1a549c2f9007a27da3ddc2270f752a3e18a83050fc52a367d58fad0d2e3e3c3924a8b85d217b416a45a7939e169a45ec8bd177d2a26049826292f325e45df4a87912a1f624d0c963134129164b78a2f13ed26ae742829f1d0d269e16a8c0105b526865a1866a8e5f02a418e432f969e0cba395c72f0e563a147438e7d186a39c24cfc9a1134e27da48dcbc1168a17020f9c64d03e6192a451c2e90e9308d416f466b978e1994646866a8e8f1d1c2918bc48e8f2e5416a4723836e246a0d8c15b036112262448bc088871c8c22144298852110a203c4290e8d0f461e8840687770eec71f433386663902221c8a30e91105645190028827104c22184151e6923a62098f309087104c79744279f82109a306c0d90c1a2eda313cb79177d0be606c8627176d0bd617a8bb905f2210c5da462581b218945db40d393c2034c16b830d11d125de5e38237135525264a48bc2928f251c5e0495f943a267a45fc3f514891d9e5de84ef0ecd01660648058847f235411f47d7836625da3dfc8bf178d1ec63df8bc48eb725d43ad47af833e1ec21f3cbc309fe0f9a1b4c00d06d10ce61ae83388de725c43eb43ef87de1eba2ecc6f3177916fe4af8bba8aef1e2c2df85d90aed137629084dd162213223bfc77f1c651a3e32f868e950b2ed409084aa9507188450b47538ea62ed253fc66714ef148c5e24a7396d219aa534cb490ccd299e5b6866694cb0fb41f7830a94c71e4c33246ed81aa1bb252ecbc70baa131252bcbc70a3e13124cfc5cf133d293e2b68904949b2d0c5e3499f91422d544cf4a4b8ebe1b2a524c8bb1785291e1f58bc28ac7158c5df4a45978e0f941f68bc314832da4258461993fe155416b861901a62ed219cc3ed067128f67df8426836b06d402d803a94732efc4ae8b6d0da528ce35c86ac94632f0c55a88b10e09122620c841f02ca122436e4a1f846a0ba413349df81da2ff407249bf81aa035c18549bd91421f624d4c7230e8d250e2c38bc28237250c5df8697177901b65db811b17d617e2035c06b00da099a4cdc8df11c2261a4cbcfab021b265c7dd810c8cf72b3480e427f9c620c44719412d825a19ec5db4077976e017413f407580ea01ec133406f80de01dc13349878f361e6418d49439f460ee47d24859804a008c6d38da510ca04b45da894b176d1bd630886a514562efa337cf9b10b2109a334c191063d198e7a58c3f1e9918fe4fb861192e6) (q (ReplayFast.packedGroup 6 0x2f7e32287e097bb136c11a84c497b717a43694ad7978e1e3456b474596861d12502c87b15150b2606582c88843121c0b184ef084116f62de871b0e32102e502800316810f6e20583da9763017c3e745e3848e2d7a2ecca0d0b322cc22e6ca3b175915ee2f18530843717342ec41978436065c2bd4bab946a21543c0849d0f52160c2594b5f81962eaa575cb5f065d2a564748f4283cb01140f2459d9f5a109a22fc45f0ba50916122859c85f70bec5754a37972628dc54a4b5198da1f9a0d3cbb917622f1450488d716a22e745df4157834e055a4dcc79713720c6a2e0c67f090e1b642e08273032d2d461a6870905930be4164470983560d3460087088eb3182c5a842c9859227fa35fca2b0afe0f2c3af8759063512de17386be88472f0c5b484b68803100421146bf937e1afa5eccbb7145e2eb20edc1db16fd253e64b894e885710bc21584c297af312c2624bab85da06845d54bd5820e10125e7cf43179b3d645844bcb9f1a1c92133c4df0126099a5d8c51f1789171679187308b4317142d04b9d94562ae2596cbc316ea22ec55d4b299cba39943488b9c959f3e747d747318d0a163c5c844259cba14d438c8b1d08491bee63386fa84d7072c13543dd802a00345674369802600541b441b187ba08c40d844138e62104a1c2c38508251cce39887328ad70e14399440b8ad6102a200c56b08011cee594873a96572ca47c34b0996523e121ddc3bb16590cce1998b2c87fb3aa41fe4b019c7a2caa13ac96f04e9122620f848892b72ec45e3475992b61d622ccc2f90b312bce1208b0893432c045e343558cfe121c1aa85b892cb0f94291847a908b26845e3463585ea21122e3c9650b8d0fa61f486348c97295432547f58fea2ef2151c2a3176923665798bc290e7236443947d78fae2eea296c79914aa1b6c296416982ca05a2038c0450246081c029807080ab2edc091805497531b6c04b48659b4e36945d48864812f17a404b4bc989b6131256fc465071121c60d08ade884b21c42124b6796ce406a487c9a91f5e243a5d9ce8f0e2d1c767c68f968dff11b43bb86ff063d0f467c6871c86c70d8c1e84bb189b211345924baf8db61e243f04bad976e17a45e18b75119a16ec0c6877715e61c1c36a88b10c011c26173823505b509de13b870892bf11b44af489f84961a4237fc8b1113e1bfa374c1e917ca1ba21a8c35116552cbe7ab8b2e887f27bc21f44358d323a3a0d2cffd0ae6403c0d2901f0ad610d25c4cda71b4a2e24432441f9782107c6058418925722f44954bab861a0b7a328c7810f8e0c7a22fc32901e5117680d901d0c66117c22e8650975300143404ba7943213b406882468c6b067c31a4ba5862e04525d1c64110bd28ce20a90128c971e2451941938326192a5d0cbbb1c3e222c29a42b985722cba5cfcf3f17212e764f981d71d1d2e6e75383fc958b406c562901c8f1738ec59545c78b8e1e2a5c8cf55165d2e261948680970f08e411d830a92172824387478b8f16242a4cac0cb13292d9e5b3901c910b1b5455b86c10fda1bba38ec74b1f361c72132c2651812099a34ec24b1ccd15361258692886b221421a869d0a992e167968f3e97073d545978f8096372d040028a0493e7399c58d471d93e61c725c0c0050cb92c6e73881db1cf22c6a5bfcea307a12df61258e671cf12dee6bc8bb5176e363c4a58694921f28f43a589ef2026408c2b9890e96e314e45db46898d121092425c74b13de212c38e4b6788ba117c18e4b658ada2402519c6db14651dae104831b0b12059a31ac2430ed5013e31a804e8d8b032c17486c493772f0426d89ba96c73c8c0034b1f963e2f025aec71b0b792d6e3c4878b063517664e485d88e8b1d145e04117822e2eda12fc25f0e0d2d660ad86f08837106c5e0411d916204724a7cbbf1392253a5abc3151431166630b860b0b322eda5a8ca3513fd064e0c9848c913308dc3ce82e705a9202e4ac880a8eb322643ac47f58b9e1fd25a6c22712892d2e11c8156956725745594a3f947e1b1a0eec8cd03b92d1e0a681dc96833a1414f8e86967f1b5418f415782ae1bc259ec6d505d52cee193831e8e8b058c3a2403b803a00ea495c92b18be24ba59cc56d063d2cc64ac8a2b13fd1c7e38f854c962328344ac8b0f8c1624f651789fe8e8b13cc5a1841681b32c3c06c893c887f2c4421f471d96221d122dec5bd0e390d8e06c8b0f06c51cee2de873a8b6716f42d9433b81b20cea34ac0d9161e1a5229ac0d9161e14d2317c0d90c5d1a2606c8b0f0d1121c606c8b0f10e1104606c8b0f0821100e06c8402820f0364083424b961e092a293cb0f01b2149a394cb0f0e51002e587800b1cb239ba2b5cb110ad51536588854c965f16f47b54b2d961e3952595cb0f1ca12ca62de8f6e8feb28743fa45338a6616ea593ca3b0b06213231dca3b0b12249225bc8bb0e0d013e31d84b70af900ee027803a964b2f1c2668c31098920fe3f6883e963f058c26d8416877b2edc3048a3b0ffe0772003cb0f0b7a0364003871d0cc60ef2487cb110e42243a58ec1d71ce123ce562832711e52c6e7488e5d0d252c665a180931779246e35c891a958f2c3c06c862f0496229420847178e2e0f42531ca35157104ae46b864280f32f1c5a28a6280c7056c56340398072018c2a4406580f201940954409881210341d04b159632) (ReplayFast.packedGroup 6 0xd5c5db43f387e62fea17dc3c105f5086e10d8bbc84872be45de417b87e6090c0bd45fd978e17f42614665978e1b24655866481130df4044496996a21f92330c3150cc108a61f18228900320045f8423f92d208fa02cc35f00b107560ea8fa292fb29cc5e3443f804200641084433804e008c10840c392fa202205fc0bf018610ca0f4cbc11ff210fa0e8c41d03a207a223ecbc50a06306c23e4c8d978e168c2d64427884e3eac7d686971ef21c92645c81d17752fce5e38bc517e619945e1822b87ca08aa643cbf7057922ae5df8b75115531b619486b698a332c434d4c15831a0c7a4c5c2f5106a0b6221ecbc109de2f0419e8c5088732f0c21e8c150871230e17a8b4c8f071e0c3024847867e107a210c3d7063a17c419f842083ab3e9408d884683a3262c461410597721acc06640ff83aa074407340fb824203fc082810101f631b260bc1210ea5254619e841881b7188c51a80da891b305c0fb410b90621934246856d0b921dda084c0970212042c0bf83748ce325445e341298a6204a43384c83978e2e544b7895194ce32c44a84c818ebe2f1a122cb450d95022604482448d572e543554c7f977e28ac5b488bb12de21aa51bc85515ea28da63ec7eb0f0e1df23a1cf9d0e8626a43a5859507b61c7c2b99023202627bc51e871d1f6111d633f847498f31aa42c94c778bf20e245df853b0c822db44b786d095130ba426f8235151131c611a84df015131b60fa84d100960c7245bc895116d23465da8a1311a131ae5e3878d16d612c250ecbc3143a0c724dcc6b513711afe3de86be886b10d45bf4563977e28ac2b14c69812a024c2a749dd93ba17e2633cfad0219319617a872704c5318e3de864298c3011c07649cb8f26272a62fc317088d292624c8a488bff17fc5df4c5d810a028c2df44f7945e13da0f2c1e5063905ce5dd8769063a05cc4e347138c5618a4251831b007a1c4a355c9630d55316e047824e981f1aa46074c599782121c343c6871781315e2508ae293632d144b789b098ab07ec0bf803f18a7215448b455f976a0bcc022855e98a32f040b185f2989f2e545e38521172a2c92624cbbb0942017435343d591ae0f5209ccbb5011e0efc09c80e486cb197c5dd8e1f1c4e0d92623ce651cfe20a2272c51f14fd02e602f80b8853b139414e443580ce197c713878b1cce149c21a824a8a9719fc2a54c45977607f451287689887137c5cc8b95099531065e384db07b213123d8c7b1178530fe5e283ed0f61293e49c8a4e987b28ec2ef89c0974b2edc0508ba48dd31ba45dc49c3810e270a61dcb3f0fd130e619f8768986f2edc6c888ed0c5d1fde3fb875c97b72f141eb849908f522d679185d28f2b22d43ca4217977e28bc5ed42119c6238cc5dd82170421198629d8661022930d65db805d061a02bc1c44c33978e2da45664b2984662532589c237129923f65dc82f311f92b6e56d899c961b2c3458982ea963b2efc50986170c2213aa49fcbc70a3e1fea46fc2e9044e24fa38bc39914020d8e46f89e08497019c32f8e270f1610141258b291cba14d41b18b1d0e2d2de65db8bbf16f217a46094c3193562192617cae117c128762f88345087919265da8a1d0ae21922616cbc7168630b24e1c163138530b63af86648b431c0c38080f70b4130ae137831e813b2824147870e80db2edc232831d013a01b225dc4bb082d2e764ac8b9c9853128c5564c278dbe134205cc0b906e916865da85a10a9d3096153883e85430c541504b7996f22efa60fca2f182530760308200983316cc39e4b6f970e1b9251fcb6f147d304e0c685609823068c3b48200981f01641854bfd97fa2e745df4bfd92b22efa54fc897157a0c7a31ecbc10d7a2adc31e465580ba19524dec959145e2ff2353c3170d4d0666154819887a728744de40b9817207ea149c293153e0c72114c22907a5303650e85710b7129a65e08ae10d6a296c2a54a67978e1e7453349e7978605f44f3421184220c72487cbc70f2629a2106c20d17a1196e795865b1e8a2c2439a8f9b0e761d0c4874c0b83462b921acc8dd06b102c60588260853b0a74130451b862e146a571c1a315c50e463de8390981328bc31186a48df72ed42e7854e889f113c23686fa97ef06ec5fb42a182fe0dd214ec2a1053a0c721b2c365114a1e2a3efd02b0ae519ee3ef8c8b0fc10fc633d901a80930fc4024407f847601fa603c62b0c5226e2602cbc10d7a2adc3734a9f811a2a7a601c5e50da1300602f805d0a612ffe11c823b0d512ff6504828f13fd061e0c38b7e86cb1a3c1b28b0086af21541ab4adf976e07d456f4bf58a3e032c5fa4bfb836608e40bc8b58956322f43684447976e04845584335978605cc22383348d5f1b3c3574bf98942255c2818bf783660c2a5fac1b7061a228a11fca5f047d2fce3338cb30cc90ff674783fc97e31ff4273829e8abb1c1c640855c97532dd45d44bcf90862f3a33acbb50ada19d43264bef8bd21f8a5f5c075063914a65e18a550db614a25d5c8d70f0e2eaa21bc43717892c1e5da8d7b160d1bae00f86ea8c73328c31c46eb803200843754be99eb21cea2e6c5cd176d2dee6bc8bb5176e363c5bd894b17cf1c6434c842497cb109434a86990e312c7e4508b1e97c7147c4b18bc697c3228447f490991422422535ca6b11fd174e79b858f16b903ce07983270ba5))) (q (q (ReplayFast.packedGroup 6 0x91c26744e392de03fa198c55d17850bbe1778330897f0c6c459870c897b1adc00181d4892b19fc21b847a88b72efc23688ad12b2158a228c67f0a010f363138b6d0bf90d9651088b6859b128c6194283812631c212fcbc7048e078a12dc80d109901ce0d5828317860d94243807317b508f629f884680f313cc26c8a6680e70a0c5e1836507ae121c40f882703560adc28f82cd178e185c5da807904be2f8c5df8a6716da13cc5a48b150e2a138c039825b047a073418e425f8a3e2f1c5de825f12de2efa12fc28317860d941eb8079090e14fc15b86250c2e188c5db8ae70a3e209c53988e3177e299c2798847004a28ac5fd40798c2e2ed431586290a3e2f1c16682b706ca207c413825f0ebe2ef444083cd00f10d961b28bbf0c46185c4b78bb7176a2fd45e343cd8a3e2f1c4b78bbe86d7324c482436586ca188c30b8bb717ea2ed21b2cbc1104e19c45df435b890e2f6a1a4c493093e2f42141c6230c4a0a0c28f81ab176e0c343a442f7927212ca142cbf108f610dc37e4283903e18a45e3862b094630cc5df425f978e258c616423d97c6147c5e385230c6213941f284f319621d1408185ca838724e443c418994122f820b3c33f06920e7a09acbb7062a17a42984111846e28e207fcb6912fa322434d400991c222ec515896f028604fc2bf8e9b026a08f45da8d7b11da032c033865f0666002c17b8e71178a002421b8bbb1c3e0d940db830d1cd61cac73e88291736104c07f811111a605d42288d9109662b1c02e89f303ea31dc5bf812311d207540b38b6912de27a45048f7917760c348158fb71f1a062428f90550d36294454c8a911ff2402480e8f230cb506265dd81b70b6d059e2a28b970b6d044609a857f17760c344b78bc5036e08f45da80cb11c20e545cb85b681ff25bc11e857f026a2eec1868bc5036e2ed406588e101fe06241ca8b970b6d03fe004891111c225bc07f82f712de08f46bd806700120d94738865f066639ac73e882900161cac2bf8e9b1736104c2c789131e6e1ce449c813517760c345158bc5036e40ac70f8bb5019623b47db88e116d2050c09f88d302de11446c88ac713e62dfc4748f431eb21cec08885e10c6612740b3830d036e032c5cb85b682cf280450488f51ef212fc27690550d36294454c8ff92012097a088c8bb14562da44b786d081ff13ac47b8166801325bc5158bc505ee04d42bf823d176a032c47088bb16d204f409f81c3001225bc5e2823d176a04d42bf8b971776032c464400995561a0c500817502de28545088a07141224c44928bbd127224ec47a8009036e2eea004cbbb061a1f3c02e8c77024a049c07f8009097a07d423284510da2032c5b4896f092a19841b683710bfe0d2425f84ed0d360f94528847917820cfc429845b06b503fe186805d07922ed41b58bb51176032c186805d18ee04840918b6912de0a8426881f5050a1d742898937176a12743ae877b02220a0c302809301fd04465e98711158221b455781110dde0f3452886bb0c6a2f0421086048a272ee449484ad046e25dc3f083e514a219845e0836d0d9112fe17a82ed04dd114611b82e913290f260bf845286d7032c5b482e90a7208dc3f285130bc21d72142c937145617841b5828506120a0c3f08605046e0bb44ca436b8bc2169c4e041c392de2f1409a857f047a2ed4470818903860e545cb80cb06d60ba416b42f7978a25bc11e8bb50afe237c09a425f8b1e244c79b8f231e863cac7ac8f3f16122e447c08742847b284c30a84ea826b15fc47088bb14562da44b78321028604f409f8bb71556234c1fc88370b122e3c5c58b97176a281c5e28451026a10dc5778bbb036e12fc12f81b7176e0dbc1ae823d0bd227042988315109e0a8450c8bd3046e0bdc3f0425f925a127459a8227157d04d65e28bb70b1222ec5b483210c7624c449b88f711de23d40b381c3093a306c09a8bc511762da42ef8c23100a0f5c12f8536826b2ee41e48bbb176e0d7436a823d02690f2623983c9180930a60868bcb97963eb259acbb70daa04d225fcbc5177606dc577843714562da44bf847307922f045db85e90a620c544278a1917a608dc25f8b35096104d609a85e90a621f8418a8237143108f611e8abe98472f0455b8aaf04a61b9a2efc3e514a220145e04451976e30f42ef821f08a1306e49284a1177528e625f869a8f6f1c0c3db499585f2207c16e48df91be30844ca494f977e17844e48b6d12ba253c51c4bd7978e2f5c2644c0b97820f644234bfb93ee223c50082f9142a2f22423cbc1063a17c4423412d82fe05f43ee40c5825a03125fccbb90f721b723a4c2e70e91255e5e2835f12ad2fc65e2849907d611ea58fc39d163d0d4e02f835284030c5c02e820097932ed42328c5b0639247e5dd8499123d080e179888082bf2ee40af82030dd111fe0d1847e96ef2f245e343cf89b60f3c5e34a43893a12ca1ddc3bb1c620ccc4cc8e091c0e308c719450b977e2f1c5b6850a8a132f0c5bb850887032f1c5df896f070101260248bb8896f2edc027849d14861eaa227c44f177903ee11384b681eb03d407d4435827e30a2208c4110869230e5fc8bc48fef20d4461454b890e152a184c3090fed146e28d8bba96a3317c5db4af998ae2f123caca530f2922de52988b695c720bc6324a738932302a364cae317891a9e3538bba86af) (ReplayFast.packedGroup 6 0xa9416582d10d060f34111807d059e189406580d7176a2b3450988d70b7e206c4098b8d17261dac2c8817f0c9a077c59c476b976a204c5ca8b8d172616445018bb916961b923a1cbb710aa17a43f18423976e17a442a84228e07064449742a5854a18945ca88d7072918ee5db88550bd2307a294c5e9145e0a9a152c2cb05a21a0c35d8bc30e0622c40a8814d0bfa0a341e6807d007a2f0416782c10a520354152863b17750a96515874314aa1dac55d87db054e0a944b887b68e872f0c4588ab514621c1c3ed897f0d560a943a1452985960b4434186bb17861c0c01e8bc1156a17f414683cd00fa0b3c1608625176e21542f48a2f06ae14a460947b78f7a24ba3b5c97f0d56238c295474391c624b2294c58914421aac294470385960b4434186bb17860f3403e86250e060b4434180cb176a2c743fd4703976e144c42a85e9145e063418f821f11760a6237ec31f107e17843f4463b978a177c62444238a2628bc10e8c14872309e4133422384462ef43cc879b104218941c842238f3a208434182d10c4a1fec515899b0c7d01f634182d10c4a28ac5ce8bbd00fa20843ce899b044501f6165807d05a21a0c5ce8bbd079a189421182cb00fa0b443418b9d177a0f3440d8b9504ba17a45db80cb176a2c743fd442382f22edc0658bb514562672111c63f0ff505e642a85e904b9054e02e8bbb02f212a41ba407d84462ed40658bb7143601f4341803d05a20b2c5e08b9d177a1aec2fe8bc30c4e2adc45d86d50e0901f634182d1059601f445d8bc30d762e745de407d85960b44341807d0c4e17f45ce8bbc80fb01f45e38b9d09be2ef203ecbc704462ed40658bb7145e1a0c01e8bc105a20b3c16582c1056a132c26286f309fe18445e18a5514a61e5c5dd8bc518c61ef42c488250c321f3c3b58503018217b447b815300fa0dbc496425394aa18ea111c25309e6088c211463b945622ec37987970f7a18ea211c68305a20b2c58e84c484a7108c341803d05a20b3c12986fc8847088c21145d9977215c437042239456088a211c2cb05a21a0c35d8bbd178e0b3c46b85d884a72f045e18ab7029e052c5b48a511292108c1298495128d1bf65e382d1059e1bf43418bc5163a24fa37ecbbd11ae1762379c97118051aee5e384ff0bf91a0e01e8bc1059e0b0431283e5178a1a0c35d83eb07ea0fdc2f686f317691bee105877b17710d9618d828f06c91bce5db8a2f178621542f48b7506ae23345d6818d0d561ddc0bf82ea8d772f1c5ca86ba8dcf227418f46bb978e1a0c5db8625142d1a0e5e283e50c4a035c06a85d514ca2f1c5e18b950d7630cc3d386828d631ac437346bb978e1e9461946ab80be10dc1ba45e58db231ec37345c9942a16fe4fd8ca913f116c61f28bc718662e544b786fc8b431794404403d807a16845e383df178916865df85a101aa286c5db424b9116092a2d0c03d0b422efc4b78b95181116865db80d70d422f1201ec03d177d0a8e2e482a28b0b10dc23d447597721ee4066cae10d86033201ec475007a238c16882cf05960b0415a85a105a20b2c31280cb176a16145e245a1976e286c5178bc50b422ef40f18611145e22ec45545a19412256430c447585a20b2c3128bc508ea2edc0658bb5177e16165098b9d145613ac5de822315fd11d65df8a1b178600f447182d1059e0b2c1608625056a2efc23a8bc5007a238c16882cb050d11d65da80cb16ee2efc5178bc70c2218fc30c8821103628245de85fd0c4e13fc55242879622284c5de8aff161d066642c889717020842082c21317a103fe25180fe807b0b4446382cf178a11cc21b84750b0a2ef416582c10b4204145da80d101962edc01e8b95104220945e385fd03c6189c6458611089a2f0c5df8199176e2efc5178bb9105e10dc5e288d7117621ac5dd87cf0c1e05dc02f8b270dbe16fa0cccb751776183c2b1403d820a2ed40658bb705a2231c5dc85a1105e0b3c239843708ea2f142c28bbd059618942c58c9f1776183c0958873033200f44bc83250e021acc2f686dd0eda23dc49541998dea078a082c5a1059e0b444638475178a16145de82cb0c4a284c0cc80cb176e16c45098b95104220940f181050c222efc587828f0b861bca0ccca13177215c44178a030a9e07cc2e1819911b60a1c154819b104a30aa0ccca13177215c44178bf90f721aec3598605051e06622d0c2cf05a2231c5dc84750b0a2ef41658625056a13bc634826300c616845da80d101961b945db8a1b177d162e46b858a8b4305944638bb9106a15c450985a10dba1c043818a21177d168646381650dba20941cc458585a20b3c1658625056a1d0c5da86ab08ea231c5dc88350df62b642b8809509b6098c0b28585104a1b722c2cbb5177220d42d085850eeb15c436e47458c4e2db426546ab978e1d0c3558bb48e87032c5db8a6312b22efa38ac3370a051c4664989008e1330cc5e146fd8eea2f0a364cc850dc1015e5dd81bb00ae146a29fc53f047a00945e446718c4a27da330cbb714760d5a32dc51f0e11077e3f281df0fb919265da87d5107a173c63786488c6b15a46174633827a0a3c3db463198a62d5c48b45df978a1aa430745bb8bc227244e04563975621543e3455d978a1aa42814537977607f45f681fe89ef2efc2f48b7509ed144e5db85e9145e215431185ba89db225c59d821089cb)) (q (ReplayFast.packedGroup 6 0x51c03f84170c4a188c5dd8bbf12de0ea429d87a5027e05145ca89ad0bfe28ac530832507be22ec28f88d70a8a28544c280dd0d5203e41928b95177e25bc51585ff075214ec1ef851f11ae28543d2813f028a26b44c282c505fa03743548bbd05c62edc5308c7f11761c0435781bd093a2bbc57a84b30fa6017c42f855301ea00d45fb844d067a1d9a07ac10115ea10dc2c28495090e03d426a8005062227ac18f40f99772121c0d18585037a1b3c14240dd977e1e9409f8145135a0f7c45d851f01f207845de83df0a3e167c06e833d0ecd07860de88c3176e01745de80dd0eda0dc442f41bd8e06078207cca610f4a0f7c28f86cf04e606f407c82bd072d09ce3678a6107be147c35786ad177209cc243847f1619051e5ca8bc1177e22ec5e2807f059625bc603857f0a3e051c192827509e62c645388bbb0b5e0fac28645af945619fc45d877311c61aa42a288f5088a24bc5fb858485972f045df82cb15661e9c3d286be85970b2c5df896f0c5618a45e08a51117625e44dc8c070f7216bc556459f92fe2fdc5dd42cb97722ef45e08a51177e18944e2813f028e0c9430b896f04ea31fc51588d709e62c641e1859f0086011c22689bb059624e424e839d0eee1ac24e2cbc1177e22ec4b78c068473024c26f823887130e2432089dc847308e44e2481f89e62aa440f8bbc93871b6c3ee407f977e28ac5df807f177a25745ca8417064618ac46b85550bfe270c4c189ad0f4a1c4a506cbb700ba2e924e1c5ff130a155203fcbbf14562efc45d8bbf12de0034009844d082e1894368853b00fd1a1e00a800d170e270a1aac0931389067e55383550dd105665dc8bc102b2067c3438c390dd122a624e836b11510c0e181831910a526ee4818901073a18b20e8c9e10e2600041ce89bb0615040e08181d094071d445464869912e2af4434495192a22f0220bcb69177d040e081841691032f1c22687fa8f6f2e543db448d977612a40be8881062e017424649f9945e1552470c8e1178d27ce2f48a2f0da127ae2b7860493c719fc48349cb9ef21d445e549c9819623221f7c3ef0de205fc59647038e0624924d9cbb50ae207ca3c0c78710aa1e024bed01b203a2b4c4f1842d177225ee4458bba92f3235c4bd879492ef2eec10281a3138d0b4e17c861705a51c6e5ca8b97169a2f12267c4df0a3e0fac26744a797222cbc331871a87ff0f1c25383fe92e71c644a4c43f157a2c6a440cbbb00ba12a4440415397760c340a985b6928f028c2ac46c98d921b8a49bcb4517ad24d65e281a317e118de1d883ab040907fe51a863683fb2eec0ff8bb103f924c64598bbe925701742eb41738346009c011801f093205ca329c4a3178d15d62ba8652919f2db42d1869a8bf7233c2fd491b9772050c09e8ae10ad22fe234fc4010a460f6a229cbbb00ba114a183c307092e0f1c282869e922712645e2490f978e25744874911891a0dd2482cbc7173208b435d83eb178923861f586ba84f7121c13d485b95ea216c5c98a3e8f632db45f7445583460f9422a8487178229443d841cb83960802419cc4717351b9e4ac8973177a137c263c4c9189a131a36cc1a3106509ee1ef8b1e84e32f0413d82710dce1b620a9cbbb02a626fa3aec91b17811cde63681d487532efc45d83a8899729444e54445818202f4316434597860d14222843887b3136c1ec84ca8e6b1cd439b86631e8510165e284a10ab90c260338404805b24dc49a8309005a1d72453ca1311ae229c43e88a883bf189c0ef4129946a188c5da85e9173a04a43aa8bbc919b185c515899c915312745b288c091032eec0be89b290f32ea451045e59782227455a85e48c9f1c44327486d949e24e42b687108b232884111410b8b22042a2bdce270f1508265db82090af60c6a38ac0f7157117962f28bc081f310dc38a406580ca119407c839e905300940138021178213646054827812a27aa40fcb6912ba2cca2f7cbb50c0217ba404cd9107f235ea3edc2370f3a0b6a3e7c819103627da3dbc9e107291dd651588b30da11dae45488910e191d0e5068b308e0f39f47494705942a1d9a355cf370b1e2e7a341cbc704821aea30cc2f912b220b2307c07d177d13b62ea860e885b2af427642d182920b4217bc6590f2d0b460a58b468497387c5dd8bb91c12092a167c60105450b2e2798b1907410b061f2817f085a1c120eecab5156e077215ac58305ed0a965ca8a4484a725641298bbc854720c4151425392de25cc3fd407d80fa2e745de41df82fe0a3404b407d8c4a01f45da81df0447284c27541df8d060b444b789730ff501f603e82a505960b4434183cd04460b3c160862501962edc330809700be2eec0bf837509322f12084c775177101f615282cb05a21a0c1e68223058218945e28109176e21542f48097177601f41e48a2f180101f603e8bc304460a9416582d10d060f340848bb7012e2a5c01e82531781042601e8bc1178601f452880cb176a1a0c1688b1d0ff501f65158109176e032c1688683059e0b0431282b500fa10dc5da850311c6284c2df8619172a25cc3fd407d85960b4434183cd00fa2f0c45d870682132f0c03e82cb05a21a0c1e682c1059e088c1528a2f021222ec3834109812e05fc31284370d5604241ab407d97860a9416582d10d060f34111807d007a2f043128ab50e8600f45e08bc3156a) (ReplayFast.packedGroup 6 0x2ee436183d28edf183c74d476d976e027c09085f88ed72854500476791aa1b62380c96f0e0106be5dc830b035e23f20c1c1831ff91d9630884eb177d1abe48c86ae8dcf35ec25e8d9083af075c578410d8dce04323adca2b07851cee27d84f517a11c261f283d70e111cd656485248e5f024c42045b187be16c20afcbb9090e057a394c1e91cba311a03bc60f00ed18ce7958632839b0bcc0b1848703460732393ca7914fa241a38bc52113ed1c4e33f8bda859f0b3c5da4703977e28ec455429193660a42380ca13052d1bce7968684836706cc5df46e79406272a05bcbb7145e188c42a87f8816302dc05846e389e624da16cc2dd18420b6236cc8950eb519ee80d8ad12039198e5f480c70d21180e5ea854c83ef2f3435780c78cc63cfa01bc061006e07da050cbb70142017423280c70c050a9631182a4897b284c58744538d9e2ee21f7c7e3054219ea1e9cbb915c20422033c0671602387c18443a1921a060a0dec911177506ce51581bc834f15bc3c14189913e2bc42fd81d70dad060e08684bd1f5505d65dd805d061a07d20b7cbb71b1e252c31741578f16229408341538a9a229429a408181022f145288bc707ca147c40e8bba810329445e38bc50a3e055c5de88e301021b645288bc7153a2a645dd8bbf1456179c2f08925125e1e5c0b6818302de10c424e82350db2179c3cb8321178a12641e98a9914a20f9437287ad03660fbc5dc8153138e05943bd86e282df1b645df85e70f2e0c845e28157177a29443b7415791c6020436c8a9d15322efc4ac8a2b105a24940e381750f2d054e1f2867f034e11ea040c6d902ae2efc0408bbd02a6238c5e28a090c6a2ee4373895902de0f940d5845082df06240b7882c82af1e5c2f38bbe82a71b9c1f2881d17750206379808081bb2eec18684528103294437383e50bfa10c436c8bbf0bce1e5c19086e5178a055c5dc801714aa0a3c0a986d914a22f1c1e98bbf0bce1e5c37383e50bfa10c419086e5178a055c5dc856915c2137c2f0849714aa294c4f083a10e0229b444e891b028e2b8c0c78081063e03745dd47018db2179c3cb8bb914a629544f083a10ad22b84147891512051bce5288235178d1b9e5288bc70a3e2f121e9cbb70db217a45df4311903620843ee415394a22f1c5e2851f153a2a6c1f28311127e220430881bf09762edc0a9431195c229445e38bc50a3e2a7454d8bbd03120f4c2b48bb50f2e0c8c188898915da2eda32ac65518011a0e5e3851f0d051b665e28a51178e147c36c44cf89fe08b426746d995362efc1d483e504a510be5df8971075110ae515897113ed069e528842f07ca17f45e3842b177a259c57081a68daf39c42a646cf8ae2284c48046c99cf20ff20c3c69d030d16e653d8a810b711afe1c68a9e820f041c5808e1f17a918e631c8bbc8d6314cc34e897b1c0d18e64508b550c721fd213ac72904e904a642a8128867709cc19d46af9eb62c22349cf5b16551a467ad873a8d1f3d64595466f91d21cd232fc8e91e8918ee42187348c67210c7a245fb9d222dfa1ddc3bb1cd1002e1dd800a86670ccc73445af866639aa2cfc3330015036606c86908a6b0364349453381b2399a033c0670d1d14a6033865e820f041c347450d8ed60c6a271c63b177d132e4678bc681ff03fc5e344c78dce2f1a166c2cd178d059e0b38bbc897f1ef425f44c198f22f1225dc9f3177d12ce36c8bba893f24ac5dd447f92da1dd21ecc3d9178d116e2948bbe85470a8c5da4435982e2ed220bcb530dad05560aa845a826b0c3409a43a7846e26521d0c13f0c650e5e2718bc6870b277c5da43718a662eda0b9c17317750d8e2fd8bb48683131c5e34311977e28bc379411187ca0442181c8d50f290bf65398bc485e30ba428f860f15ed0b8e5108c088597236c4b688b6852f235c493425184a22efa14ac5e10da509d63958274850b32b42c5427590660e12139c1070cbd07a673886990e0d07863c381450e021acc21a41d1877639740058e690e55051e3648bb8826f2e644ab895a822714d45f341019ff21cfc4d4866f03d103d650986170b7d03b65da876501d5037637d89c6806b00d430b8bb480ff15f45e98aef125d00d65df8417028e00d45ca896f145617fc3898717142a04dc47d8625177e051c07a861712de105c2ff8623176e00d4389839d172a28ac38b8a151306040406e8bbd052e2784000836318fe2f1445d807f02261e4c265809301d904de4c1839d0ecd03b64c18bbd09b20e745db83df02ce0e9c1cf83af077203b425d8485090223bc5dd8bf7060604dc02f805d125904de5dd8bb7071207d424f858081db2edc18e8465000603b418f803711f20e242a080a717760c5418b8968822713040a38bbf12de105c2ff80350e262e54515871713062ef426c8a15073a0ea429d8623176e18a42bf84a30c2e2f141ef88bb00fe1894049895302ce0e9c1d783b9022605842a889d3016e0d02089c31d08ca014414a82f1003a00dc60381d102260e2409b885282032ef426c82f5105e1c9c60b816707420144260872e81f311941c440dd81ba25bc5df40f5977e25bc5dc80dd828e2f14243803507be2efc45d851f00fe105c5ca86230c5218ac51589e106c61c4c5db84a300020e740d7858501ba08dc3c9820311262ef206ec81f135a29f462c8c0f125e23bc2cd4035978a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e640278bc7046a2d7a0cacb6f178d03ee51588d71485013e0278bbf11ae0e8c5dc878701f6188c321885512da1f4207dcbbf04e21822027c0fb17722f1402784a1172a2f1c63a882f0d86246c5708bbf0f0e17ac0db88550bd201740ca8b750a5a315409483d0832b2efc07d8bc5036e2e545e385eb0f0e013c5fe8bbd17322f0c1f582bd12ae0d740c8cbc701ba091c0ef85fc82532ee42b7882a81f72f145ca8603178d013e33488d7177e28ac5ca8bc717322e4c63a8bc5177220bc361891b082e1e1c0db88550bd204a45ba852d01f622ec15a8191039e013c3f4852a825319a45e28b95178e2efc5ce8bbd178619941f5882510aa1e1c5df8b9d177a235c5158b9917722b84361882f07a61b740ca84e7008e01f409482b10cd91a0e5b0880e8cfb2ee42b787c88cdb0f3440781790a5519a65ca86088ccb24145e14609978e2f14301cbf5176d17de39d8a248bd72efc5db8a2f06ae147c23ac4750171178e28f85e286af2edc31183568b1739c434c86c889d319fc23d44938902124c23d42ef890a13a41e082ee88330e7420c43d58cfe0f521c5c8af12660e2a195c67d0655119e50a858a871f0fc433d838f08cd179e7918f370b1e2f3a2e6c6c10bee19b21eaca0907a9013e02786a28b633cac355448b97322fc2238d01b203a223422c886480e324ec49c807111e5105e5c6841685f7122c17d4191832211c2241c897157a120a13bca27140e27ea0a7cbb50c12053c13b45778fe61f92063c68f018e1a4a2a4c0530a91134e79b8a9509a5158e73c853308561a72286cf2d1e7e0ae2276ce870ffa3a12273c471036e2f12269c58f179911c605c8bc7168a1e4c5ca8bbf12de19945f9847114b6238c3db44c38a062c1423983e50bc9120e273821088ef3c8c2e286850d2509265e2824909d902e611a80b8876b2ef410284d30ed2023c1da83a4882f284420b4467a03640741f8894115a219f212dc17904b510be51e9057109510ae219886487a328842f48b7509ee116c0e7883f187502e605c8bc485e31f7473c40b981720bc45da41cb88f6072c2ae40b981722f0c21583d1177d10ae5dc882f0d8614b448d8bbf145622ec07d8b7514420c6c2f386d087a302e45e188bb0f0e0f442c48ba914421c0a1e8cbb516be2eda1dec7870bc21fbc1f742bf8b020e2214bcb750bce10ba0e7ca210779062e42d862310f221542f48b75052e158c5088a0715de31f205cc0b9173a2efa09cc95913f102e65df8bbd04e22f1447080b9177a2ee44178ae10d86062c48d8139039d09c646b86d907a20afa0e7c3eb079a28ac3c38bb710aa286c2f4862302f21f8c2fe8b790846073c30888ad0dc6078c13840b981722f121e8ca5b0f6d0f2e82b83d0874718a421543538cfe2fc205cc8d7177a28ac05c88e10afe0afc1e5875e81732ef41f583cd034612643c38bb506a628ac46b80b90afe1b6452d83cb063502e65de83eb079a068c24c8787176a17f449a8483091602e45af8bb686a70afc2fe89350906122c05c8b5f176d0afe3c38b45172a0e8a0e7c78710aa05e404b880d063e08bc510845a82732fd45da40b980be21542f481df0b0605e405c8353101e315418f873b040e074c0e7800502720c72138c5e909860f3435d8467101e1be441f82bf04e111d65df80c30c2e2f141f58253044511be4ac895e85ef2ee470388970c0506460c88b9d177d06465df80c30e2206445de80c308de2f043d68bc507d61a0a0c8c78716ea0abc13e880d14262f1424c83eb036e140c23d88e30cfe0bdc0c88add063d11be3bd8bbc8187030c5ce8bbe88a7017c0bf81fa877b15dc18d4303866e068c1e942cf894e3e020abce2702ad09f65ba87c684ef0544167418584ae09da0b6c437094224ba07dc96d0605030e5df8bc300be185c5098bc501f62e6407a818511b61e3c03e851f178e0b3450d896f018617ac29d8ba281f72efc509861701f625c427540fb94262efc5e1871108a62f043c38b7511ae03ec40687c7093a21b40b68777063e1e5c28686db05d503ee5e08617044625b423a88d70e222f140db8bc316ea1eb45e38a13177a017c43680fb04fa0f9423785b1110a0ef44998a3102da1b6c28643bd8f0e0ef437e8317103d09f658e88cd09be313a07dcbc1119a2f145e187ad178e19a41f283f507ee2f0430b822312da11d43888bc5036e09f421b80fb0b9909f65e08617044625b423a8bc5036e017c13e803f08ee073c3e94669963a19a240fc17f03790bde5e08a1303220c7c44e82f70bc906460c88b6489e3090403e84f08cd3137c62741cb82ee072c37845b180be082c01f449584821f4a229cbbf178a2ef45e187110ef61e1c5ba81b70b6220343e386691176235c515849d125e161424a848708a519a65e28a130942140440184730cfe2ee447186cf15ba19a23fac793178d1dee5e286170ef6088c30889a08fd31b543f447dd8a66229434e47d3860a01f416f47ad8f262e544d847a78d320ff23d2c89716f9107e097841e8203243c7bc85b320aa243c0808f7917991e565c886928f07185c3bdcb950e011c465df86171456206c4ce416d942605b43888afc866b0cd450e46af952a1aba3bac8970cb907de79581f683331a740cc8532820b3e8c7d28737076e0ebc082418f8d3a227a0c5c18f03161b820fbc65f03ed0a46137829087a7) (q (ReplayFast.packedGroup 6 0x235c3388783078627dc4118073006e0c9c04781210ea60e1415b80470e262db413784e1093a17aa01bc8d7026e2e545df896f1456013c5e08793178a0f4c5de83c30f062edc338814b060a27dc5e1817d093206dc01b851d056e062c5e18499176e2ef45e085f10872279c45e862709f2138418c8127024a214c05a4037978a235c09b8b95177e25bc515804f17821e4c1e98bbd07861e0c5db867102960c145e1817d09320bbc0db80371786126446b8bb7177a17c421c89e7117a189c27c850509c2124c2c08318831721fc0298c1d01d102d629280b4829736441398bb711da04dc5df87831af609242d784a9145625bc5ca88d70ce22ef41e1804f17821e4c5e28f791ff239c40f4869916da052c5668fb70afe0e8c4fb87cf094601cc4068bc3201640ac703844904e23e342c58e7908260edc2d9818b056e10d424181911766134c2938f810d563c8c795418b84e609242d781e90952381c138858b08260edc815858f1e6e2efc79185e71606062c080811b090506467038e710d2a387a0c5cf370b1e09cc12485af03d212a439987390b66381c1388e711cf22f045e1844920161a647fc85271f021aac7958bb30d2a387a0a5cbc517ea2eda09bcbc5178e147c0c58bc502962efc1c48bc7009e2f041ef8bbd134218446048229026d062e5e2814b09422efc1c48a2f0c462f1c0278bc107be2ef43c381b710aa17a428f895708e60d740c5804f1782052c5e38389178a06dc28f84a108e60d741ef8957177e1e1c0c88bbc831706540c58b7514450656308825e83172f1c1ef84a1036e147c239835d12ae2f0c5e3851f07be2ef41f9819482972efc1c48623178e013c5e08bc507be2ef426c81fd004a052c13f86110dea096c4828bc282972efc51786231f6e2f045de8bc709b220bc0c58787036e21542f4851f0c221bd458e8f8d04b62e345c98d7b066a189c1538a23085a052a0fec389177e013c5e08bbd178e13645e283df03fa09fc30886230dea096c4828bc284ff2f1c28f8b2483fb2efc5178623178e2f041ef8fb7177a13644178787036e21542f4851f0316184437a8b1d06fe3e345c68b931af6281c0fe825b0296288c11a83cc82972f0c2948bc106b6381c24c8e1f06120c347fc8f791e6e163c70f857b0b5e07a434c8e71096e2f1c5e083df1e461ccc39c85b30d3a162c2f384e7135211ec243902b177a2efc5e1900b04fe112402983cb104a052a13fc787178e0dd40ef833484b722ec38141fd89061a0c13f418b978e147c5df85e910aa1e1c46b8873145e2f041ef88e704b60cec15a818b117628dc43c865115de2e344e089cd18f905c60fa80270a4902d60b881fd016a251a260c8a50af5083620b83da820b0414001820c896b21742d98a3d0e7e20ec221851b0b6111a621185728773105c200434786ba0d1a01dc37b06fa2fdc5e183df089a27f426086a9096a00ec1584389978e2f145fa8bb683eb2f042f8831d03ea317423485588493041c452824886770cec5e34319977a1bdc43583890632178c5de808f077202922f5c08f024231844dd45e380be24b424e8329063a0ecc08c442f8e7a21744d4842e8b63108c2cfd0230ae710042b984168b2b10ec20045338e9e146c22490088a2b3ff428a43b79e6e163c39c41a7834e0c7a106cfa31f4a07541db83af041914ae45988b880e33c8c038452789ce3e5c4d484c70e9628f423f883b07b6408c2b9843a882b10543a6451b93de1d3228ac9ef202913c67ce8fb089cf3e6c3a044c79f363ec225bc59f0e59002e005872c8953167c395448d80161caa23fd0550b2911d682a87208877415438f4423a0ae165220fd0570e41105e82b871e87ff2e545e34137972a04da1eccc8717890d6e0d1835a8333041c0cc43d387be1c221e8c72f1779069e0d38bb886e725bc26342fb84e2149a177c51705dd0ace28a82fa81b309c406c415588fe2efa0a6c14d02a909c6033853282972ee439b856f17722f041eb8fa31f4a046c39b81d513a217c40a582710c0a058433f8558817302e421d4037806e048c4da82b30ea90cee5e18bc1046a310219acbc3178208d41ec4319976e048c029838885632f0c254833484ef107c08c425b8386096a138cfa31f4a1adc4ec837284930cec3c5420b8b661cfa0e9cf230b61073e0e1884c8173189c558843880af0f94281404f978a2efc02b8bb7009e02e450d817b178d072602f835682f7147c27840719e5601c202bcbc5177e015c5ce8bbc817f188c312844680e31aac7c04057809e02e402b8bbf0f5a2bcc5e34057809e02e45e1848d11ae2efc51581cf119a068c28d805f062e247c105849902fa26d40b980571906022427f83eb0a22279c5128c45117a11945fd8327011e24b44b68645093a01c436086ef0d9a27842df82ed142a03940e981c905c205ec05f830a81732efc64180b9176e28bc1ab84750a3e2f1205cc0b9177e320c0278bc500b2147c2f18b5f06ba09220dec4fb06320ffa05cc787177e320c0e7804f119a28ac46b80b904e22f1205ccbb706ae188c604827700be02e42c4818b17860ac40bf8913058606f2158cbb710aa17a43118787082e025c3f38b73135e268c3f68423096e1fac44e89b684e32efc641851f177e013c641823516bd04e65048138839f2efc1388c75039e1982138cb95178e2e6423a41cf972a) (ReplayFast.packedGroup 6 0x234c522405992b20162064c1f7085d02fe1af81b4817328bc3fc405996ea016205ac0cb0a7102be37d84d0814b130403340a180f2304a04fcbbf12da13da03cc84f10c62f4a02acbbf00aa00d45e281b70a3e027c03c85e904b62dd411a8a190c62018436d8a20813f09045744079978a147c5e183eb177e094c01a8bc50a3e06dc5e18bbf00aa17a41f58a3b046a027c50c82f90196186418a8061031a2ef41e68078813f00d44a6407982aa2d6c03c408f87e219ec1c78bd3109e0dc2044c62110dd01e66128a8e80ef0fac1e64061947618842c48134809720ec2c3804a80b322ec51585ba8073108c4cb803880ab2f145fa8bb6806f3e345df900b1f2e13c451e883b0e9e00dc234404f87560ec45e8404b8e9616c201cca330b3d00de8058bc32046409480d901d111a403c22c8182806b00d45ce8bbe806b013c5e08bbf006a2f141e983df0fe900d601b8bb9009e2f045df803500722f140d1848709420d840258bc5006e2ee45df817b00c1012e1528bc68073018401b8bb9177a013c5e0803500722efc5db8bc50346121c250805900aa0d840258bb7062e017404f80bf022e02bc5e383e900ed012e03c804b178e0e5c52f8a610f6d01e601a803717722f140d1804f1782057c03080a1176e128418b805d182205dc3548af880ef13645db8317011e2d4405f80c913fa16fc226833d0c59018601b8bb9009e2f0401a8039177e1e1c5ba80610c4621542f480970caa05fc5e281a309660b0c4014061806e00e45df87871772013c5e0803500c22f140d1848709420d84401851f1866298452f87b680c32f143018bc680972f045de84d9177200940258159089901565cc880280972ef45e0833f04ed00d65df80350096235c152404b806e2ee45df8bc5178e05ec01c8bbf006a216c0278bc1006e2ee446b8bc5090e068c51587810f0e21542f48b7504fa1f8c025864310f2162407d404b971a2e642c28606806b235c01c8bbf1456012c5ca896f001200d2025cbc50c062f1a01cc04f17822f0c01c83d7178900e65df8039145e188c5e180371772013c5e0804b12de2f1424c81a3090e126a025c0371772013c5e0804b178a068c17686ea809700dc5dc804f177a2f0c5e38829178213645df8039145e188c5e284990346121c159848b047a023c23c835b0936238c28c86110b7e285405283ad076a058c37440399786013c5e0803907ae2f1201ec637023100e601c8037009e2f045e18bb9178a07345db8b95177e25bc5158499006e2ee40d1804f1782121c01e8bbd0786012c30b849a80972f042438bbf00f214fa01ec2f9093500ee011802517f500e65e38bc3006e2ee45e2804f1782147c1ad4037977e04dc4b78b95025604dc3c98bbf12de2e545de804f17822f1401b8039007600f40258bb7177e25bc5ca83230112283407f862b015d012e025851f1866298452f89e114561a92025c3d3176e017425086a70bbd00ee5df813712de2e540278bc10f2600e45b48bb7006e01745e284a103c206dc01e830d07920ef40ba804b00aa00ec28f8c3314be278451586a480772edc02e81b7061a175c5df879307a620bc40285010cfe00ea02acbb7000a22c407c404b9046205c05785430a762b5201dc6df034d00e65db8037178a12840278bc1177e04dc3c983d312de2ef45e18039060a05f403e81b705de0c1c100803b00aa084c0258641078a14ec22080b88077111c1a28bc3176e017415885f1063a189c27c8439041e22f415f403997862edc01b805d178a04dc3c98b95009e2f045df8b6d007a00e40908553186a14ec40c812d01b900e65df8bb7006e017409b8b6d178a12840db83bd009e2f044b78bbd172a01e45e1803b056e2edc186804f178200f40db805d09422efc3c983d312de2e5441781750bae01dc5ca803900c230d430b875480ef05c433f8bb7061a013c0db8bbf108e07d44c7800502ca28ac09486a5063e208c613403b978a2efc09b8bbd009e2f045ca80371e462edc02e8b6d094206dc1de848308be0bbc186803d0d3236441398e71096e1e4c1e988d700ee3e3440284931c0e3edc07a8107160e35ec2d7869d03d2162c399863b20562f0c5db805d009e2f043eb803b016901de5e281b7009e2f045e18bbf026e1e4c1e988d712de2ef45ca8079006e3c8c5db805d16da12841de848308be0bbc186803d0d3236441398e71096e23b41a38fb701ea35ec12485af03d21ccc8158957100a124c70382711f1a162c31d8077016b2edc4768d9104e239e402e84a1009e2efc70f85d70d2a2ecc795865f02023e8c7d2810507660f1c56f4077976e0c340de824709ca0b7c27a82e50b020f1403b4037977e04dc4b78b951456235c01b8009006900de5e281b7026e2e54417814b060a2efc5158bb712de235c3388783177a0f0c0278bc1178600dc00c8023004a0c9c04781210ea61db45e48385056e017c1ca80470e26208c36e826f0d6612743db8931125900de01b814b178605f45e28499009e2f045de82ef036e04dc3c98b95105e0c145df8a2b176e25bc46b86710f060f0c1e989f71046064428e82b703162f0c24c8bc10be210e44f388bd0c4e13e427080b50902160407480eb008e0e4c2444191976e2f140a581b70d8900d61d189f7006a03fa01bcbc3178a013c5e08bbd036e04dc3c98b95105e2efc5158bb712de))) (q (q (ReplayFast.packedGroup 6 0x44c01c8bbf011613b474d8d791cba001c5e2865b1b1e2ed45db894b015a38245d08719015e063457d8ff702263edc29481bd1e4615ac1998067188e2e6c31d824b1e56197c331902b1f1a029a01ccbbb03a61d9451a888b1c3e031c26284c905a210941f2862703ba22d41758bbf1f061b5435b803881172efc0038afb1fee04741f281131f6e06340578bc30b0e40246bc85291cba06f47918e9b0ad60ccc0568e0900ce311c5cd863b178a196c6c78bb5176e252c1258f2b0cbe198c1a6860d06f20c5481580f9011602e40b286b7063e0e340c08f8d0191022e5da8007178a196c1bc8315069a183407c811d0226284c7db80af09be35e42948e5d037a3c8c74d856b066602b47048067188e2e6c31d8bb71296363c138832d035640ac173818d04c607b404a808b100e175418f802b000a07ac10887690312387479584250cbe198c7c680a681933de406441819622239437f40b981722eda08ec113176a284c0038bc5069a18343b2893e82272ed40038bc50cb60fe45db40f9976e28bc3ff40ad800e02b4057cbc5176a0d343068bbf178a0fac1298222815b063407c8bb514262f0c0038bc5069a18340c684df015a2ed40038bc50cb60fe45db40ad815a2adc36a8765098a13241f280ae815b2ed40c68007178a0d343068379062a196c5df8ae1176e28bc05687ff063e227432b410f83fa2efa07ccbb502f62ef2057c62705d502b605c8bb6800f2f1428f8bb5000e0a9c0c680af177a02b426f8b1d17ad02b65df8bc31772001c0c68ae1059602b2057cbb502f62ee2056cbb90a9e2ed430b8a13106a235c11181cf038a1ee201ccbc30b0e40248158acf015a00e2003c18d17722ed4003817b177902b67c68f96807328f439f84290e9600e2003cbb5177206340038f231af214a472e83331c0e019c6238e9b17363cdc58181bd0e6618ec2c78be91776137c8158bc5054e2b842b88fb71426235c15480ad09be232430680d501ae1d9452e40ad976e363c196894b0c16084c3b28f2b17ae078c7fb8e1f177e02b40d281130fee225c2f740ad9f1a029e5e1858720123c8c34282b908ee139c21789a90d2e02b40254007976a284c08e860b0eca0a9c5e28007176a047426f8bb9098a13240f183e5014e1fdc5dd40a7978a23845e18bbb036e0c1405340ad9ef203e2053cbbb176a182c509818d17722b842b88279051a09a429b81650bb20e3437d85ee800f2ed408e860b14261d9400382f5176a04743058a1309be2f14153818d17722b842b88bd7098a0f941fa83f7177e28bc0538bbb036e0b6c18a81350b2e2f62053c2f5137e269c4c58989021e022c3764007976a04743058a13178a06345dc8ae10ae215e43268675000e18441bd837d13122efc51785e9097a1294471859317862dd4056826f0a82029c3f0824d035a20da003c18d176a284c5dc811d0c1626cc33a89411ce2252c7db84df1e4635e42948e5d037a0ccc7038067188e1ccc74d8b9b0c7640ac5e282a717ae078c8048ff7015e363c0f08f2b0cbe198c70f81a50d0a0ae423b8bbf1f1a10bc273811b0d2e1adc4d484831ef213b43a580071f020602057c0af177504765e28bb7015e2eea056cbbf0c0202b408e40f39c0e2ee47918b6316ba10cc44b80f2834b39747038e710a6a2ee44b9842483031c947cb84f10b3a0692057cbb5142606345dc8ae10ae206dc250805d061a0a4416989b311ae1b3c15487a3063e1af40c08541014e1bbc05742a7978a0a9c1fc8bb4854f2eec5db8bb51426147c0db830d11ae0b4c56d8a2b177d0a9650988d711fd0a4617a8835134d0a260fb84b484ff35e46c7816f02a509f63dc87bd0ac909de0ad82310de1097e5df82971919096e5df8a3b12ea14aa109cd790425091e50988d70b3628ac53b8adb0c1a2322120c35b178908a630587008427078442c8e5d1af2381c0338e651772062410981510905084e72e8d791c0e019c7328bb9176a07843ba81888403096c5df41cf976a2ee42b88290831b2f145da8a1311ae06342c683f9178e14845e084db0eb218441ef8235098906360c688d7176a073c07a8bbe839f08045db8bbb0426073c5e2421384022f1c11a8bbb176e0c345e08bb5177a2f14107cbc70a3e083a0c6c201176e235c5dd8bc1176a084c114818d177d08a65e08bbb04022edc1098bc5039f2f1c0e78619177d084e5de8bc70a4208d41868bb5178a083e50981b703c60b4c3b24201976a284c100859b177d08065dd8bc5036e2edc1868bb514ee2e5465685b70c1a088c5df41fd92de2db410b41f5976a182c33b8bd283c3397470380671cca2ee406c840315e2255472e818915e221f424141a59076408c63381a4832b2f1425081b70329073e28f88c8837b0ccc254406f80de0c720d3c13f027a18541444145828a1e7c2d641958d5211ca0c8c237045a025a08ac36f06da04520b7cd7902de2ed2025cbc32012012a0c6c6170e85062e01687e4830714347c0417d86f60df44c4417b91422b8460641778a361d3c2c3900a82e305440a48bbf16da151c2f08221192e16920afca6f14d50566224894282971ef40d94137978e25bc26b412d978e25bc5b68a7e82572f1c5b6895d0ccd04a6103830d0a910466184880917a9045e51d81ce820b10ec34f404180821b4a080cbb71b2223b406c40f99f0228f47cb84c681d3) (ReplayFast.packedGroup 6 0x2f0c2c39009176a3fdc8158c75172a284c4188f23029205440a789b30d6e11bc32e8d91177238247bc888b04e20bec23587a7012a1ccc31d8f8d08220a2203fc07f11ae00dc0898bc507ee2eec5da8007014e030c5e08831060614845df8053142631d45c98b8d1786012c31c8b9501920c7c040835f089a02ac313855681572f041f28bc311622eec5e284a114620b04275836f07160a841ba89a5062e0aea03fc4510a06238c064831f113a179432c87d914aa1e5c5dc80cd064604a45db405d81f6235c51588bb0546087c10e868d0d162bac03f405397862dd45da8a13178231d45c98b8d00962eec06180ad176a2f044188bc517760c0c5e182af18ea284c02e83e50f2e235c228856700a501765e18b7517762ed45e08831178a0c0c250805d01562eec5da8bc117860abc5ba8bc5142620c418f889d010228c445888e30db61c342b388a8815b03ec46b8a2b11760a8c10f87ef0d1a1a2c197807e80a70aa4029405d8f0e053c3f785e1176e01741f740ab976a0abc3c38a13178231d45c98b8d009620c40648193051e1ae432586db0c3e20543e08968814f2ed401b8b1d000e00dc0898b950a422f045da8bbf0c72137c5eb408197820c0c25084c28097042c5da4037822600dc5908521176a2f145df808100962eea040c3f9176d014e0f9819b063d012e42b860d044500de0898521176a2f1401b8a130096014c0f1837d06f626242cc876480a72f145da8037014e2ee400381130a422ef43ea860d10a22eea025c007176a284c0538bb90ae220f401b8e9b1e4635e42948e0700ce16bc254856b178a044c2908bc11fee031c57086c31776387c19b81b90dc240ac18283090b321f5450789b3177a3de433e88e112822f0c8048777177e3e3402580d701aa3edc2ea82a50bfa227454f831f0d3a150437d846b093e2e6c2f3863b117616cc561842f09aa014c39b404b97862f041658bb514262ee42b8883d015614845db8a2f00960f9452a8253106d012e5da867917822ee441e86c315c219f45e187770ae21b8450987cb0bca2d3c5a985ef0a821de446c82ff03e900de5dd8bc5006e02040258bb7176a0c341074081978a029c01b804b176e001c5da8bb9022614845de87d50c1a215c5dd404b976a044c2908bbf11ae0a1a01bce9b1e4635e429480a71c0e019c2d784a90ad6001c0f48b9b0c762ed45dc8571107a2f14089852117823fdc0638ae10d862eec70f83370dc20c24815816f1426056442b830d1f6e183406b80d50faa26cc50785d51ef219f446b85b305520c7c54f86fb0d3a127c0ed85e703a61d940568f81098a26a405784f3006e28f41408081009505660038bb51426029c5dc8571107a02ac5df8bc5178205bc08980c72056381c6bc8e1f06120cdc5dd8ae11fee3a6c791852900ce16bc254856b03d22e6c31d8e710a422edc6c7860b145e19242f48199136623447bc81db0b663cac0fb80ad02f60fac46b83cd05522a1c0ac883f0bde2a7c2a08b7b0fc217143c48f81106e02bc7db8611080e00da0bdc0a717722f0474d8f231af214a470380670b5e12a42b5800703d22e6c31d8bb70c923de42d98bb51c3e0c246c7819903b607dc0568f2b0c162344509883d136615c4089902b15c23fdc738852117863edc4d4804b147a02bc7c0873116f6225c54f855b071505be5da817b1779029e5e2865b014d04a625081ca814f2ed45e281130a422edc05388d7050e2efa053cbbb178a044c29080a705ce2512053cf8d176e2efc7fb8bc1176a252c6c78a13178a06ac74d81130a42001c7918d790a5239c434c82af0bd212dc2b5818105962dd45dd8e1f111609240b781290b5e1a740f481db17363cac31d865f0cc605648158fb7014d06065e28bc307d62f045da8007177e18e45db860b14261d9449f415997822ed430588d1142602041a988d70bca20fc5d7831b0ace0d8c48086730cf21804140888504ae2d3c5a982c700f2245a094c88b176a2edc4a58d8f1d3635e45f28e0911961f0c3da8a8f06f1044e5da81131426235c2a28bbe82272ed408988cd177d044e5da8113177e235c515888f12b218445de84d9178a0f7c52b4113800e2ed45e08a1311ae16345db8113018e0cdc5dd830d178a147c16985bf177d04760d0812882272ed446b8a130b1a2edc32d8bc481f3161c5e040c981922ed207ac0af147903361658a2106ca1e3c2d040c98ada066c3d1836a81572ed42e180aa818f03345dc403797862f5c26c8ff7006d001e003851f178903160ac8ff681731d4461440af8e3a13c2056cf8d09cd02563b78870812309e4738408b8c1e2bda035c7fd110d00e65e18ab71679001e01c8007177a2e745df4007800e00e45da8a130c2e01ac26f8b1d17ad01ae5ca839912de2efa003cbbf000e2f140d582e7007201ac24a8bba80d7022c0d5807d0e922f0c5da84df17760c345db8a2f0122185c1868bb7145e04d402f85e9062a03e428980b716ea06ac173882106220974547817f063e001403581fb086e128446b87a8812303d46048b0b055a21e2045cb9d177901ae10387691002024403a806b018900e60038039177a2f141a68619177d00e60c68007015e2f0c26f8d790a5239740de8f231d3615ac19980ad1c12019c6238b9b0c762f1432d8d8f176a2edc4a5824b1e56197c331834d0c1a0de418a8fb71426)) (q (ReplayFast.packedGroup 6 0x13f438d82f9142d00c60048055178e1e3401e8bc3176e2efc4b78b6d145e17a401880370106030c4718a5914b6234c4ff8a23062a2f140db80351432024c11882590b6e11142f6403180aa2f1c5df8009176e28bc01e8bc3178a00d45e080390482235c29181371506264c0184039807a2f0c5e08449178a3fe40048bb7177e17a402a8bc716da043c34c8d8f04e639c425b8fb70932402c0db80351d36381c08385af0e522e6c01c8f3701ae0fe40aa8e1f1af62f5401d8af10156235c2f48a2f178e2db44b7878d1ef20e6c2e3806915ae263441b896513c608bc5ef40ab9e4607b201cc00900aa2f1c5db8bbf16da17a43c68bc511ae055401c8523025a04dc074822f015500e65e0803d17862f141eb881d12ae0d7401c40ab8f8a1f82005c62f001500ee6c78e07020e2ee43d2803a81072f1c3c6896f018600dc1f2881c80ff363c7038bd505ee002a036c6f3025101a64b1890a807b00245db8bbf0bd201545e3896f16d60ea201dcd8f020e158c5db403980aa2f1c3c68bc5036e00d4174809309de21ec16d8a8b062a0f8c0ad8b5904da05fc2bb400b9b1e2edc2a6842b01f500265e28009006a237a004cbc5001201545e3878d177e00d443a80371782121c09684f312de148c5b680cb061a24a408880ab1c3e1a64738800b006a3a6c791856b178a002402a8bc70f1a2efc43a80371782121c29180ad1ef204b42798ff9026e25bc5b680cb061a24a40888fb70a2e147417688ed028a297c01c83771af62b9c6c88c37025606645cd8af10c7607dc319803b01960c345e281b7094205d406e849f15f2020c3548069007a01b201dcf371456163c46b889b0ed600ec29f8b6700fd02ae5e180c902e608f446b802514562fea03fd0090311002602a8bc70f1a2efc065830d178a06dc01a81c71c0e266470f86991ce2002c02a8bc70f1a2efc5b6896f01960c345e280351d363c8c2b5807f1e6e28ac2c788d70e7204540568137015613843b58f7907ca3fe40048bc32016112407f85af0e522e6c1748247150a0b647db811903d607b42198186838f2f0401b85b681ff055c0338d91045235ea004cbc712de036400480fe822b00d4065830d178a06dc29185b680ff2f1425081b702ea01545e3878d177e2db44b780cb061a00d451588d7022a2f0c1eb81c70a4600dc270876b00fe07d20e3c30d178a06dc06580350b6d04565e3896f178a071c1008523022a11ca0fac2e9150a07ac16c4039978e25bc1578038838f2f1c4b78a2b0012094435281c701fd07ce5e3896f0012097a08ac96f1456094429d811481872f1c5b680c283db2f1458186af1136163c0c441eb81260954028898e83d3234c0ff41dd9412166a0c4c19313522e0c07a810483073cdc0c18b85015e064c0c441db913613b45d9418993520622082c83b0a3604120c4c74b031103e628a80f88313056451e81dd0d3d04160268189020903e60f481db2012112407c41db882a076a0f4ca330e9e0564200843b03c701340c680c5111107760e5843a83b70564026859483af3e5c2788a3d0852265c20a8a330301074e57889490379073e51e81cb907601320d3c9a9147a069a062c0c51ff107161dd848c834f20ec28d81a6837b063c0eb86d70bf5066e7c6811d015e3e5c21341499e6e2e140cd412b8a52029c2d7812b114a05220a9c6f3059d053e0a7888302a5060e79b8182837311248048888835b20ec3a7816f07b6105c026818d203a22341d08888830301340c0820c834f01340c083b88337163c3ca4199814e0bc20c9cf8d02a505165e3813f0289029629480a51775055e5dd827302ad063681287de8313408c23a4181a046107a026d0230fbd0126026804882f73cb432f416fa056108a0acd02b08fd054e34884e682a316cc273414f8d221cfa0a4c27108d504ae34e846a8253129c349411d97223e0a089c4f314fa1062050c67b0141023e0478bb68077006401d410b84fe2eea044c8dd011103ee0a98bba81b30a5c5df40cd814e387c31786b1019a2eea06bc413076d035613a83b6819b227c45280d8819304745dd40c788da085a061cbc70f1a0912056cbc716921e3409540ab978e2db43c6804a81432edc1f8888d0141029e1248bba812b0fb440e40819732233203fca130b3501765e38b450ebe12c2029cbc714a22902003cbbf176a014c0038783046a2f1a025cbc700961a6a029c007046a2f1c5da8bbb178a091c5e383f9176d00de5e3896f16da29dc628812c800f2ed401b8007178e1e0c5df404b9962199a01bc007177e2ed401b8bbb178e25bc1118a13178e18345e2885714ee166a01ccbc7034e03fa01bc007177e2f1c5da8bb70c1625bc11140078226148401b8007172a2f145df8bb5173a2ef458e81e2800f044c01b8c75172a2ed45098bc1000e2efc31c852100721d9426f84c48073001c5da8bc1006e044c5e28c751426012c36083e507d62f0c55b861f0eca13743138038809700dc0898521000e2ed45ca8c75178a012c5df8053163a078a029cbb5142620c45de85cf0faa25640c98bb904f6113a025c007006e2ed45098bc1022631d45c98b8d014e2f0c0258bbf1776030c02e8007176a2f0401b883102262f145dd83030a422efc0538053178631d450984a100fe35e42948bbb1c3e02942d784a9000e044c29080371f6e2efc05380531782) (ReplayFast.packedGroup 6 0x5a617481b7074e27da0a6c2f90c460b5a096c00711162ee40968169178e0534012894f090505364458bb9029a10b20b4c51f046a2fd45db80770de904b60db812d02d22f1c28f823514ae0fd41fb8bfd151505a60b489631412235c500416994562efa096c4f3025a08dc11a8bc712c605a2096c4f3036e38c4719888b17722af437d8bfd177e2564236816b05d206dc17c894d0a72147c0968bb70cd617a45e3879f18e606a4469828b138105ae05a8bb7145e1a920b4c1ad0ccd04c606780d4816b0ba405a4129977a065c11a888b08660ba454485ed04ce05a43dd88a3026205ac18783fb0a1103e617482df00ee2312079c28503fd02e60cb81e10de63974139833302ae311c5cd817b025209d433781931ef2054c0578a3d085200e480580f9017203cc2e94059832e39746c78157107205dc2fd888b00fd005600381170022005453b8bbb094206dc02c85d50a0501665dc8bbd17762ff40db8017002200545e38b430bbe065401e83e5117e2f0c11b8b1303ae016208bc011002a045c5e385d5002e29dc0d581db178203542028bba822f001c53b81fd14ee07ac23e843703da076c5e081f5146a235c0e18a51177e31fc5b488bb022e1ddc36a8aae83fb2f0c61f8bba83eb29dc00b8015035610145dd41ed94ee2e545db89c9177507ae5ca81eb002200545328bc3195a08020f5ca77176e27245dd41db87c2231a0adc5fb15e205d429a414b801a005450241058f2a2f0c80485870311016651580cb00fa0be45db8a19026a17a42c1805881ab035400340f581b21b5436d814a81ab2f1406a8bf5177503565dd8055800e08d402a8bb7146a2f1428f81b70116035403b85310bd22efa06ac51f146a08d42c4858301aa1e843ce879f16461ef4549894c81ab147c11a81b7146a01d4045815b01432efc4b785e901e9022e18a8855143101de17c8623129901d6174808b157d015602a8bbd00ea2eec5e28055177a001c11a851f129a18645df4075973a2efa02acbbb1b1e09cc0cb8e5d066608d45e281b7176e28d428f8f371f6e387c0ab8c4700ea3a6c06a8b9b00ee39c441c81eb07d6015415e8bf10bfa2efc308837b01b63c8c00388e30c4e17a4369900b0b1e12f45818a8905d22e9c545894d05920b146bd840f062a08e417c8a11073602847fb8c1300fe076c08241eb80ea08d45e281b7176e147c5e180db0ff60fd41fb8a8b000d01665ba895900b2218206dc611040101de03a8235178a147c55f800680eb2f1428f860f00ea036c03a881b10422edc3118235146a2f1428f8611177e01dc3078bc50a3e2bdc174800680ef17a41008a2300ee2f0a06dc0db15ee0ba400340db978a147c26f823514ba0c8402a8bc310422edc5df8879040101d646b8007176e28d431189fb142a18fc06d860f032e137c11a809305d20f4463885b500e907760db87d3128901d61d2805100ea2582005cd8f0015075e5e08ae10c79067e0cf8bb880db0be431182d8807301b401c41c7837e2ef45e3823105d2061c3a381dd177d06f65e38b4312d6292a074cbb70bd2112c2d480e8807b299401e40858136021413041978012001a051c0a3032d06e65b68bbe835b2db45df41a996da2efa076ca1301d9069e447876b01cd0666004823106a9065e0598260831b0ba446b80690e8e061e46b896314120b220c0ca77172a27220bec2270e4505de6c78bb71cba06f4578862f02eb13b461841738462018a061cae11272030a0adcb6d177d05560338839001239720a2c4b709521a6472e8332811b023409080ea826f136c343412b942a23c44758b708233185c5da4103979a2e0c08140c99fee2f0479b84d310ba28f444d8b831f2e265c28a817702de0324083404d809a06e40c6411582f62f3437981530207064c0578114818b0b3c5678a3d0852040c06281d6822b26a451e874b107605bc0268417020f100453b83da8207217451e81031f2e163c5c14105979a2e0c0c980af034d040e0d6883b203605dc0c040ff9e46054a07dcbdd178d03d611085aa81d31a0425540dd941207fa06bca2b1015032620b804d031a161c8058888818715bc48440ad9782121c0b181030b9502ae17c8a17176d020e09181210479017651588d7141225645004037978e147c174893f046a00da01ec03d178901565e384df046a2f5a01cc6f302a6064c01c403d892e157201dcb6d08b500e607a8034801300245dd403782fa0b5201acbc513520412004c2e900aa2f1c3c68009177a2d245e281b7006a258c504803900122ef402a8bc70f1a2d2401b812d177d00e65e18b6b18d629fc52f8a611392034c0ff8bb6806f00245de8a0900aa2f1c3c68bc5006a27245db85c70076228401b8ae106b22efc5b6805c806f00245de803b11422f1401a89c9176e171c24c8a0900aa2f1c4b181b71772090401c8069059201545e38bc5036e12640048bbd11422ee401a89c9176e171c12080390ba21f345a4896304861d5c1748b4d14121e345518b29129a00dc532825507ca152c0d4403b978a00d44e48bb705d22d340048bbd141201545e389630f1a2d240db8bc117b6090446b8bb905922a8c5df821b0fe20f5201ccbc511c60a3c58284550eb900de5de88a116922f1423d84e90b82065c58b85cc8063032c17c893d176d00265df8009176e01545e3803500622f140db830505d2)))) (q (q (ReplayFast.packedGroup 6 0x84c08341d19c3e065c0e8421b9c3e065c72e83ba801300240034213887601dc20b4015802a2f1a0dcc1b9178d031603b80c4819301dc064410380ee040a08ac077022905be03b816e821f043c5e3421184b62f1a107c7b1178d05c60b88bc6841b1d9c5e3420980ee2382103c979178d07f603b834083f301dc48241f5904e2f1a0f8c7db178d04460888bc683df01dc5eb41ed80ee17f20f5c23f178d07a644c8bc683cb01dc59241e194362f1a0eec0770dc9076e1fc8bc683af29145e341c592462f1a0e1ca17178d06fe3f88bc6835b0d9c5e341a980ee0d3a0c9c59b178d06362d18bc6830f01dc26641818f3e2f1a0bcc7a1178d05de4b18bc6829b29445e3413994b62f1a08fcb8f178d03ce5c58bc681af047c03bc077178902ae0548bea80ef035c07980ab00ed04265db8aa5177d03de5db8855063608241a18583167d02ae3ce81b9177e25bc044408b976e17743d587e280ef2efc5dd81b7046a03cc5db80d70372147c2f4896f145e02ac5918007011601dc51140ab977608d428f80070156253203cc079074903d6385859a81e72eec5fa800681132efc5db8623011102b60038bb905e602b206bc007177e0ba411a851f03ba2eea067c009000d031e47183d88183035c5df40b985b228640df85ec81432ee441a810881132edc0bc84e280ab2cb45ba80f480830bcc0d185f503c900ee00c8023004a0a4a00ac95d177d00065dd8007007629dc00a8089008208dc4a680cb05f22edc00087a10f3e26f45df4001800e022401d8a77008208dc4a680cf01a201540004089802a00044458bb9007620945ca8bc5178e05dc1ef83eb176e2f045e18a35011214b438a40418142005400083e511162ee43bf8007007629dc718823504622f1c5ca8b8b171e32b40d68bc50d9606dc4e48b43176e2f041f085ed008207c42db40a18002001c01d8a77129a03440678055000e033c068801500020f945e286a10baa06b45e08b43096101565e385d5178901067188e330f0a2d0c59b8bc117a6191c2be847314520cac4718868802b2f140db8bbd00020f944458bb9157a001c1748009007629dc21f8177176e005457b8aa30082001c5e2817711162ee455e803b14ee0ba400a8af7036e2edc5518b95035a2c4c51a80a080832f1c11a8a8904ce0f7c1f581e702ca20045e08bc310421df457085dd0d7d00567918e1f000e002472e81c507762f140bb8d8f02ae311c399888b1c6638c437d8433176e21947db8f7900022ee455e82e9007610fc06880cf05f21a8453285d517823fdc8048bc712fa2e54656871b1d3639c45cd8b1b107218ec578863300722efc0d282231af500065e28007000200545e38bf5176e235c0208015178e222c5dc8abd1c6638c437d816b000d01065de8139177d005601d8b95000300ec53b800705d22d340db8001001e00445458235178e06b4068823713922edc551888b17722af451a80a0800306dc4458bb9157a38cc71886fb000e0ba401d8a7700822f04000832504620b5446b80150002235c4458bb9007629dc00382e913922af47198e310df62edc1188cad035a06dc16a82f9011601544f2856080ab00ec656800700622efa00ac01502d62f1a00acbbd141218d407b8031177d0006003803b14ee06dc502800100822f044be8ff71392363c5db82e9169a060474d888b1772005465685df1e6e035402a8a0914d207a202ace331c621bec219800710ca10fc4458bb9157a2c6c7388f23001200ec53b8e1f1f6e0fe46bd81a50171005601d8a77000e06dc5028041178227240c08bc7110201543548015177d0106003803b14ee27245db82e9036e222c5dc8abd1c6638c437d8193140a01040f880c1036e064c003803b14ee281401d8a77000e0ba45a68235178e06b411b8041062a27245db888b17722af451a80a081830b5446b80c7000e00ec53b8cad0a0602f4060818d0e0a0b22063cbc701f6220426d8bbf0c222ef43a280c68083001c01d8a7713922edc17481b711162ee455e8e331c621bec16d82d7046a2f1c65681ad029a28d40c380f3177a2efc50a833d0bd201044a94193800e00ec53b8e31046209dc0f78a188303001c01d8a770026052a0bdc747178d05de003803b17ea05a60c08bc6807700ec5dd40fd846a03f45e3412d812600245dc82e7178210f4277817307ba06ba094c75f03f102ae06580aa81fb08dc0dc804a80f303f41e8403b978a2efc01d83e5011a01e411b823515962f1a03cc007177e235c01d8a2b00f22edc04683e5025a04a410b84bb133e188403b851f178e096c2654129836e25bc1b98bc71896147c1ef83f707ea04a2074c96f178d02360d68b75148e2f1a03ccbf5061a2f1c4b781b907ca05a434d403b977e28ac7198e310df6222c5dc8abd025a2ef4003816b178e06e47198e310df6222c5dc8abd025a2ef4003816b05d206dc01d830d00f20e9c5df8bc712de199c279804b1782235c065876b012610cc4478a2d011a11942418167052901e64458bb9157a04b45de80071c6638c437d816b178e2efc4b786a480772efc7198e310df6222c5dc8abd025a2ef4003816b178e25bc46b876b0f0a1dfc5db817705f206b4087803b11722a7c4eb89cf1402284403c85a701d224743634177977e25bc352416b977e06dc28f823517ea137c1298bb7145e01dc04587450ac1) (q (ReplayFast.packedGroup 6 0x17a400e88550c46009c01081d50b1e137c7bc8bc5001e3fdc0e8821b1c3e2eec72e8fb700f2007402d806300aa033c013802103aa06140128ac51ef22f140078ff703a2086c70f8bbb1cba3edc06d8f8d1786402c1f5849901c239c47918b1d0ad635ec0528067188e20e45cd863b03ee05440a4407980f228543ad84671e4625b44b88a77171a2e4c4f888730ad61ee44c381b101422f0c6bd83eb099e07bc052830911ce39c47c6823b188e20e40e987e3173600b431d815110ce26a41ce80c906722ffc4614063800e016c06782f300aa2ef404985e9003a215431184df178a2eec0c28063003a188c02a8bbd178a0acc0678239012628bc26f8bbb07d6126401980790136119c1df805f14ee19840f781a9046e077c27a80f6813700745e28bbb09320fac02a8bbd0566068c049862309be01e423383bf14ee07bc0d4823703be13d427d820503f5018e5e18b750596036c03c875b12e2072c091858902de1982019c8d700aa2ef45dd861106fa0dec3b2844d0e2e0f64019818880b72edc5e2816f177501565df8b9d003900fe06782f3177608b401f826b0ed100c609e813f003a387c05281571af609f46c8401d977608d40038bc50a3e253446b8031141200745df4031978a147c5dd8007036e004c11a894d01a2175450c82f917ea2edc0988bbd03da08845df86270c2228bc09a8921097500764ac8030801f001c00780fb178a2ef411a8062801f2eec02a805b001a2f1400786a9003a06ec0088a0b000d015600680d5030900de5df80d9036100765df802b01f62f141ef80cf177a001c01b80470126058c5dc818515c200a400e8bbb03760c8426d88d700aa28541e083bf01c61d6c32788ff02be16e44b68971144229d40a387b901362f145dd843709322924198409b8f3206c43568bc302fe1b340fd849d0146085410c83270bee0c7202ac0b311ae00ac07d8bc507be2ef40038037005200740178bbb03760c840b18bb900aa026c24c8bc30ee629dc1d181b081372f145dd81bb005e0074014800707be02cc23c805581f62ef40498bc509b606142068409073e184404d84b900aa11ca04dc0fb178a12042428185081e2ef4067809309b62eec2a880bb0c2604cc04d849906922f0c1d78b750bfd026e07d8bc5177a026c18e804f0a3211ca02acbbb030a10dc24c8a4900a902ce5e2851f03b9026e059809b03f507765dd8bc509420f7c0dd800f001a1572021c043000d058e07d8163177a087400340fb800e03ec5e241319776061411a851f026103ee1ef8bbb17fa08d428f80fb11ae25345df8611141200c2031c2e90a3e0f7c031414f829e052a0e2c429020d018e067809300c607720a4c85d029101f603e8e9a83672f141b98c43181102860c28bb915c2028435a8590836306142968364820f28cc3a781e3020d054660c815103aa07dc4d58af0835f16f408641a586ba045a098c131129901065dc8769008106865fa8201176d06160c28bbd03422f0426d80071412069411a8bc507be147c1118bbf0c222eec0f388d7006106960c28bbd173a2efa0c5c18b10cd0616003809317822f141ef8185006e147c11a817301a207720c2c185000e188c5db8bc517ea2eea0c2cbc1178a0f7c26d82230dea204c5dd81b11782001c0678093034208d403184db04c605941018bc507be18441bd837d089a2efc5fb81af0cfe235c58e86f50eca28ac3ad8a771886255c31381a5177e0af42818437149205b40d988f7030a1b820d8cbc1178a136c1ef8222835f11345e083df177e1844003809303422c7437a875b14ee1dcc0d2c03301cf00bc07341a185d2001a0bacbbf11da2edc22d821702ce2e220a0c1a51e46163c5ae40a784e60ccc623870702ea029a033c1971cba019a03fce711cba01fc0a040e18a2203841f341419b1e2edc38c8175034904ee1138a77128a2f12026cff917821454299804d020d0486090813b06e100ee116803a826f07dc10541238636261c4e1410b8246050428940bd9cba1a2473882e9046a042c5504015800e065c5e08bb90362005426d8137017900565e0823d177200540d08bc505fa01cc47181c4834329dc120401597822ee400a8a770481005611e8bb9000e00542568bb711ae06ba00ac23d17720684003823f176e02d45e081b10466005411b81b90cce13cc05e41af94121c3c4ac8bbe817b2ee45e08163000e2f1417e81af017a17ca11fc23d17822ee403488e305f908f65de812d1789073600381cd1781073e02e8bbe80ab2f0c02a8bbe80eb147c03a41cb845a25641b983911779056651e84431ff22f045e1900b089205620a5cf791f1a0542033ce071772019c184814a82e70ba40b94189942a284c11e4001976600042a6418389be024c03c416f97ea001a07bc4fb12ed022e04580f6829326a40a441598e960562045cbb710aa022c30d850682931d2c0a441598396041a0a5c83903a505260e7810682532f140a4818282072f3408181888027004c0a5410b85d200241414107820e05bc0ac4105820a2f12005c00b021501060208bb8807b00f45e24077837204a45e3403780ee00da11ec7b3176901d6113807480d301a45e3412d825a001a0b9c00902e503ee03b80fa8453002450f4223846a01dc52b422180ee1fea10fc471000d08760048a8881072f042438083049d084e4248aa2820f) (ReplayFast.packedGroup 6 0x2ec5e188d7173a018c5de8a150ec2020c40c82e91022208c542876300a21cd42f8867f04de1b740b2822504c6044c4f082270922033c2ed40b3800a2efc02a8a2b0d4902360468bbe807702cc5df4015802a02cc5df4015807618a43158041002a2f0c05d8bbe8077001407f803b14120e6207fc0ff01662efa07fcbbd025a2f1207dcf7901fe2e14057810d0336071207cc795029d03de00081ea80ef000403b40f380020412077c001038d03a600081bc81cb00040dc40e3800205a201cc001007100d6000803481c300040944069800201a206dc00103e62efa029c00100a5012e000804a81b3000408740d78002084206ac001041d033e00081708193000410640c78002081a062c00103e902f600081f08177000416640b780020442059c001190502ae0008380814b000428540a18002323204dc00114cd025e00081e881230004566408d80020782045c00103b5022600081d681030004422407d800205ea03dc001038501e600085ac80eb00043df4073800206fa035c0011901019e00081ac80c700040c9405f8002063202dc0010ca5015600080e8808b00040c04041800214f201fc00102f100ee0008176806f00040a64033800204e2018c001149900ae00086ca803b000434d40198002047a007c00101e5001600083fe8007199c000c001019e3974002801d0006001c00080cf1cba003c00e8055177a000c3088bbf181207e41008bc2801f2edc6c888ed019a2c746bd40059ce220e446b80030c222efc70f80a50dce055a001c00700aa2ef406780930002061472e800f15c2000c09e81430ad2001402a8bbd019e024c26f801d178a08b40fe82790696099c13282f517f1001673880311071000e003800300aa2ef4067809300022efc00284df003a2f1470f81851cba00645098d7b014a20e4738822d099e07f45e18627012214b41328a211c0e0c24080818f08b610b200ccbbf003229dc46b85be80330004067801d178a387c72e8019000e2f145fa8bba8033363c0ab88391ce208b406b80371785003e00080cf00aa2ef426f8bc51cba2ee41a888391ce208b40fe809104c9000e000801d019e397430b86231af62edc6c888ed0199000600e800f176e00045df8003030a14b400c801d001e2edc5df8623145e17a442a85890a6100665108200801f2f145dd8bf5000d000e02a8bbd003a2f145e183eb00022efc26f800f176e08d40d9862709fe00643cc802b003a2f0c007823500aa2ef45db8bbf178a0fac0d9862709fe00643cd8799000628bc2f488550a6218444ed86d0805707bc53b887305c5006600e8055177a137c5e2851f00d60222007c007178a2fd45dd400385f2018a000cbbf14562ee40028055177a137c00e8bc51776061400388d700021da4020800316ea0b2c45d800f0032001c5e28bf5177500665db835701b616244c38019086e118c230816d165a079449986db0115006602f801d178a2eec0d18bbf000a114c01f8096801f00145dd8769019e0bcc02a8bbd0472024c46b8bbf145600745e281a309be0fac24c800f11ae2efc5158055177a00743088033089a155417c8188801f003c042843100b60c740c38bb7008a29dc040855f01de1722007cbbf003a07ec4e381c880072ee45e1801d178a2eec11a851f00e6019a000cbb9019e001c17981d11cba086c1a88c4700060ff42098f230c762eec7048055177a137c5e2803b1ce200040078007178a2eec5fa8d8e801f01d40678055177a137c00382f3007639c472e8bbb1116387c5ea854d001e3fdc7db811b1ef23c8c09b80190b1e2efc002801d030a188c42a85e9005629dc11a8267053e019c5e190090b0e1df408a87910e3100ae00380cf05e600645df85e9003a21543118121001e3fdc7db89a900aa3de479181f710b2046c5de809311ae163c5e28bbb0346222c00284df1c3e06142da86f50b7e119c6bd89ed01da039405e80ab00f600ac7c686f3170e098406480c506ba076425082e1201101d65fa8bb680cf01545de80cf000e08e45df8a2b09be00cc0f7400180062f1470f8bbb019e39740008bd517ea363a02dc17f177e01545de84df003a2f145ba8431032207f2001c0051682016c003806717720bcc022801d000a2d045df8007021601545de8093000621f42768185114e235c0728a15118101ae30881ee80cf2f140028b4100062eec276800700aa2ef402d806717860fac0b5406781b2061400e852d000a2efc20580670286294c44884be80cf061400e852d000a102c0038b41000613b402a8bbd178a2eec18d832100ea2efc4588b7500aa2ef4049837d00ce01ac14c40758baa05aa035cbbf00aa2ef426f89d505560e9450a835880cf08ec5df8055177a14ec2f48369176d016e0038bc50cfe00144aa8bbb030a2b840204005977e0014515805b00fa018c00e8bc50a3e08d402a8bbd177618441be837b00ce2eec5e286110342001a033cbc3000e0fac10480c717ea0f344fb8791011100160038005142a01540c18bbc800b001c5dd801d178a06dc28f8235000a01545de84df0126183c5fa822901f2228c03a8bb715462efc05b85e900d601e403383cd0fc501e600e8821133616fa033cbb7000a00745e28bbb016e17a4046806b151d018e5dd801d178a06dc28f823501f2046202dcbbf00c6381c5dc8055177a033c003809300b6))) (q (q (ReplayFast.packedGroup 6 0x460038bbb01a2010c05f400d800e00045db808b1af62eec0028e9b1ce2003402c8e1e801b001c0028e9b0012397473880011b1e2edc0458d7b014e2e6c02a80030b1e03747bc8bcd1e4618ca005c00700022edc0458d7b1776001474d8e7100b2387a001c00700022edc310800b178201545dd800505f20ba400181e714ee039402580d700bd002e0038bbb000a0be4174800303ce29dc0008bb70c42187402a800b1786027c050400b800e2eec00282f905d2000c0f38a7700022edc30e805501ca002c04e8bc5008a01b400e8315045e019c5df400b800e2eec5e281b700122ef42778093000a0be4174800303ce29dc0008bb70c16187402a800d008a0a3c387812b001603b2006c007000a3a6c0048e5d1ce200046c78bb70c1635ec0538b9b04e605142098003177a080c703815502b619bc5dd82f905d2079c7bc844914ee188430e8fb700aa039402580791ff2402c7918633007201fc70f400b80a200545df816701b1000e0038001176e31cc17c805505d2039411b82310466002c00184f3001a238c3878069177a024c0d38445005e0c2a006c007000a3a6c0048e5d1ce200046c78bb70c1635ec0538b9b04e60514209861d046e188402a800b01fa2f0403c8bc317762f140db84991e4618ec224900b1ff23edc5728e0702aa056c319800d0016073a006cf79007201fc70f400b800e001474d80091cba39c40008d8f176e182c6bd80a7173609cc0a284131776387c02c866f14ee0be45e2821313d227d40078019046e188430e8fb701ca3c8c2c786330016001c0028e9b0012397473880011b1e2edc3058d7b014e2e6c5dd8e1f00b23c8c3198bc514ee08cc118823705f2065435484a117823fdc008801b001a008c03f86f28037001c53b8bbb046608c40ca8001176e2f1411b86a917820be410989e913ea003c00c830b036a011c327802d01aa2efa005cf3711361e540a7802500022edc7918f37178a0be410986210c3a0154072806b0056002c7fb8727005a03545df400b800e3edc0028e9b0012397473880011b1e2edc3058d7b014e2e6c5dd80590c66163c44d8273028a104c337861d0c42006c7bc82f905d22f1410981b701e62efc064806700e6034c36d900b0042040c10f800a804b2f040128f771ef204b40138007000a3a6c0048e5d1ce200046c78bb70c1635ec0538b9b1776016479186330b1e3cdc44d879505f22f1410986210c3a02bc5df811d00ce22d4020807f04822f0a013c15900b60104037818a804b001c7db80051d36002472e8e710002363c5db860b1af6029c5cd8bbb00b23c8c3198273028a104c3378f3711361e540a78ff913522f045e28c7300e202bc51e8159009a0ad408688b500fe09040e6900908ba040a011c0071ef2001474d80091cba39c40008d8f176e182c6bd80a7173609cc0a28413177601643378bc51f6e02542c780f280433edc07c89a90f2a402c5e18bc5000a3a6c5c18103015e406c80e8a3d08ae2b4c0d78106802306dc23980111781007e02a80e500ae00aa008c05501ca01d40188bc3045600aa000c007178a001406582e900020b641868bba8003001c00084f3178a015407282370006038c5dd4001800e00445e28001178603dc5dd80e301b500060038001003e00445e280cb00460f941eb8a6500422f02011c011178a0004013800700460024174803b141203140518024804f004407280010652030450488d7018624e443b8ac8804b001c5dc815d0356067a010c1c10041007e003800905d208cc0124011803e2f040028bc500222eea00fcbbd000a2f1400f80111775007e0038bc5003e038c5dd401f800e002400082e9012602c4051808502c2067414d801f004e0a745e282ef015208cc11b80050196015407280b70006107408989510cfe12044c480830b021dc4078857501d5009604380a8800300045e24021800e00c402a82e901ca00ac03e80808023001c06581b7061a0232000cbbb000200445df401b80aa039401880e9006600aa008c00701c60172000c00701960ba45de8093000211940768bbf002229dc0314011800e00145e289c9177500365e28bbd00aa03940d5843d012e045c0254001978a00040db8bba8003001c048800500aa00440038001178a00845df8091000a020c0128bbd0126032c02a82e901ca13bc177833f00c6235c5158a1501da069c0b38953024e049403285ff01be0ec40278bc3095e10841eb848f013201240064011978203f405a8bba801b143c0524001800e2efc0488bbd012600040038091000a015401f8007177e02445de833f00ee001c5de833f178a0bbc012800d002202440558383003614bc00280830126032c1c383b307560ec409780d90052120404d830d177501de4a98a1500c500fe5e080fd016a2eea000c0ad000e0c845de809300aa0394025803f00ee13cc00080f5178d02b65e084ef0e16018a04dc00700aa0ba407282d9011a02dc20d4029800e032c1748bd10b020c0407880290bf10246002800714ee2f144e48bba811b001c02a82e905ba16dc53b80fc8107001c065851d062616da03ec23700f9015602a8bbe80df26444c0802a80831b6c07b831a80772ee40d580ac800b00145dd4015815201ba002c007011a2edc01d8bc1002a01040728197000a2f145df8055013602441e983cf0166189430b862b0c52) (ReplayFast.packedGroup 4 0x2eec0008bb705d20092010ca3501ca0c54084401f8b6e0b6c068887b088a045c04a807f2012038200bc00700022edc0458d7b1776001474d8e7100b2387a005c007003a003c00c8a77002a3fdc0048bbb036e000c0028e9b1ce200046c78273028a2edc02a8e5d05d213cc2c780dd011607fc7bc8d7b140e029c5cd84130046001c0008bb700aa13cc00e8a77177606dc17480e5004e001c00e8a7709e6007c5dd8005036e004c0078019002a3fdc1748a65007a005c11887af1e4602e40058bbf000e001474d80091cba39c40008d8f176e022c6bd80a7173618cc1398145082618ec02a800303fe281c06e8f7917763edc2f480c900c2023c70f805f00fe014c0104027978600dc063802b017a017c0308bbe80473cdc1db8bbf0bd203240478e1f00b22a540118025817a018402f40239f6e014c8058919020500868058038803f001c5dd84a1036e0014068835f1626007a00ec00300022edc03d8bbe802b000c0008bb7003a001c00480c5002a00345dd81b70006001474d8fb71ce200046c78273028a2edc02a8e5d01ca29dc00981951e6e163c06e808b03fe2ef46bd8a1509de029c5cd8413076e052c5df80d908b605d4100816708162f0c8058e1f019a2bc4120807f028203ea00ec07b177d006e50285ed01cd0056003817301dd)) (q (ReplayFast.packedGroup 3 0x15400480dd17790026003801d0016007c0088fb7002a3fdc02a8001176e000c06e800d000a3a6c0048e5d1ce2363c0458d7b014e2e6c13981450826005c337814b03fe281c7bc800f00323c8c009800700022edc0458d7b000a3a6c004807f1c3d004e0a980af147a2efc2f4808f006a08048054011800e00145dd81b714ee004c00881a503320c2a00fcbbf000e001474d80091cba39c40008d8f176e022c6bd80a7173609cc0a28413076e3cdc02a800303fe281c06e8f7900160074007801914ee00547fb80c5177606dc7db82e90bd2023c70f8059152a007c00e8a7700022edc5dd800300aa06dc0648021000e) (ReplayFast.packedGroup 2 0x4003800505d2000c09d8bba8007001c00088d7000a2f1446f8bb700060be40448bbe8007001c000800505d22f140be8bba80032f140038bbb036e000c0008bb700aa00245e08a3501ba022c0ff86a5177a29dc04984ef02e6002c0038a15000a0ba4222801a801711cc24c8201178500260018001176e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008040000000000000000000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008040000000000000000000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008040000000000000000000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 174, 183, 205, 207, 219, 234] 0x4000800a000008040000000000000000000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
