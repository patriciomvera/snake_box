import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe61ac32863) (leaf 0x132834))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1942a845)) (.fork (leaf 0x1b627c4d893) (leaf 0x16b6cf29c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce38c63867)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd5da4346)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a432829) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb6d66234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeddd4254)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba354698c5)) (.fork (leaf 0xde1a433847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021f43a83d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12789e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc758723e)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2644b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xfc5f13e0)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca1d434865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x104151) (leaf 0xdcdb224a)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda1ac3282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbfd782ee)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1a626c49883) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf55e3258)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21a433865) (leaf 0x11762744c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c678cb)) (.fork (leaf 0x14227448821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394718a5)) (.fork (leaf 0xf61d439833) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xced96242)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xda19416825)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1025fd3f8)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd619c31823) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10b139) (leaf 0x1a233c2884f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd9dac248)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c698cb)) (.fork (leaf 0xf61bc3584b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbbd702de)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x5b036)) (.fork (leaf 0x14224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf15db256)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce19c23827) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1822844f891) (leaf 0x184f02602)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x10d1df)) (.fork (leaf 0x108a0f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcad8e240)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca19422825) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239454869)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdf5b736c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13c848))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc357f2fc)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744c895) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf95eb25a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10c145) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe9dcc252)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd259d338)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x13e2744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1318b2)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c6588f)) (.fork (leaf 0xe619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd7da8248)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb8d6a236)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12b826)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea35469855)) (.fork (leaf 0x1ce1a433847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822844f89d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xe35bf24e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120810)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfe5f525e)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e234467851)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23a472869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12681c)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b43584d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e80c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2644a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf75e725a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a433865) (leaf 0x13783e))) (.fork (.fork (leaf 0x102145) (leaf 0xb0d5a2b2)) (.fork (leaf 0x10e1a1) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe7dc838e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea39471865)) (.fork (leaf 0xf61cc29833) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff3fc)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 2 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe61ac31843) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b235c2c857)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1726dd2a0)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdbdb024a)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbdd742e6)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x6d05a)) (.fork (leaf 0x12e25449883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c8a8)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1c22844e899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe5dc4250)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x121892)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x130830)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 55 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1f61ec3585b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xe05b9370)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc35867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744a815) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef25c)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d21a433829) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb4d62234)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ea1d432855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd45a1246)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c658c7)) (.fork (leaf 0xd619431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x124818)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432849) (leaf 0x139842))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x15e27c4780f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17a2d4568a5)) (.fork (leaf 0x14227c4e899) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c678af)) (.fork (leaf 0x2022043c841) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe2dbe24e)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1be36c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc7d8830e)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda1341680d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfcdf23e2)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1a432845) (leaf 0x10de14266))) (.fork (.fork (leaf 0x10213d) (leaf 0x2023e440879)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1766e55c8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239c64869)) (.fork (leaf 0x1021e434839) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdd5b324a)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc0d7a2f2)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x610a212422843084)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d82a)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd219c32849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x19623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da394718c5)) (.fork (leaf 0xf61cc31853) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x122814)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 23 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe619c31843) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2844e895) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12589a)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1b634c6589b)) (.fork (leaf 0xf61ac3184b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbcd722e2)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x6704e)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf25dd256)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x128820)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437869) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x10d197) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xffdf83ee)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 7 7 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619430))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1be27c4b81f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1f61ec3985b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdfdb836e)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x10e1dd)) (.fork (leaf 0xe21bc3384f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12e8ac)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21e434867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11a804)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x10ea1b)) (.fork (leaf 0x15a2744680d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xeadce252)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x123816)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b62744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105e04262)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0xe61ac33863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x16eed629e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf61b43582b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x107147) (leaf 0xb9d6c236)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf05d9256)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x14227c4e821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5786f)) (.fork (leaf 0x18622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc9d8c240)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfedf63ea)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 54 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca1d432845) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x10c159) (leaf 0xf85e925a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee3646b857)) (.fork (leaf 0xe21a433829) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x107145) (leaf 0xb1d5c2b6)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1298a2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b472865)) (.fork (leaf 0xf21d439865) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xde1ac1782b)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x103e003fe)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1c61cc35863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43a869) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21b43582d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x73066)) (.fork (leaf 0x16625c49883) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce39471863)) (.fork (leaf 0xf61dc3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xcdd94242)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x101dfc260)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17d6f32a6)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x102a03) (leaf 0x145683504))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xe0dba372)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xc658523e)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x19222424809)) (.fork (leaf 0x13e2644b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf025c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5d64234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de39c71867)) (.fork (leaf 0x108175) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd55a3246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xba15426845)) (.fork (leaf 0x1762744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x107607262)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 6 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d1cb)) (.fork (leaf 0xd619431843) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xbe15c27847)) (.fork (leaf 0x17627c4d88b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd65a5348)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b806)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x85)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee5d5254)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa34c62895)) (.fork (leaf 0xde1a433827) (leaf 0x13583a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021fc3d86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe25bd24e)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfcdf225c)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c234467891)) (.fork (leaf 0xd219422825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x2023c440871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdcdb2362)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1da1b435865) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc05792f0)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1a62cc49883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf5de4258)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xf61dc39853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcf597242)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x15a29416825)) (.fork (leaf 0x1722844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x102dfe260)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1c61ac33863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744d895) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xee1cc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12581a)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xf61bc3582b) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbc5712e0)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf1ddc256)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xea15422815) (leaf 0xe45c1380)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x10c16f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcb58f240)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110619268))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4b81f) (leaf 0x179eec2a4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdfdb824c)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xe21bc3582f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc3d802fe)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x12e82c)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21a433829) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15a2744888d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xea5cd252)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762744d893) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x105603262)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 57 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de33c6584f)) (.fork (leaf 0xe619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd85a9248)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544c859)) (.fork (leaf 0xf61b43584b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101147) (leaf 0xb956b236)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12b8a6)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ce1dc37867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1de39c578a7)) (.fork (leaf 0x1c22844f89d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde19c2782f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x120890)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xba1540e815)) (.fork (leaf 0x1ae27c4b893) (leaf 0x160eba572))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xea19422825) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12689c)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xda1942682d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11e88c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21a433849) (leaf 0x1378be))) (.fork (.fork (leaf 0x103145) (leaf 0xb155b2b4)) (.fork (leaf 0x1c62ac51883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1962ac45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x129822)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x620bc1682b)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x103e00260)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe61ac31823) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238440861)) (.fork (leaf 0x1ba2844e81d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdbdb035e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d80a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x72064)) (.fork (leaf 0x13625c49883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf3de0258)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1422744c821) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcd593242)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1308b0)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10e1ed)) (.fork (leaf 0x1f61ec3583b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xe0dba24c)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11f88e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfb5ef3dc)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb5563234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd4da2246)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de344678cb)) (.fork (leaf 0x1c61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x124898)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23646a899)) (.fork (leaf 0x1d21a432829) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea35469895)) (.fork (leaf 0xd219c23827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da394568a5)) (.fork (leaf 0x14227c4e891) (leaf 0x180efa2a8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de39c6786f)) (.fork (leaf 0x20220430841) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe2dbe37a)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc8589310)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12f82e)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 59 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432825) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c54869)) (.fork (leaf 0x1021e42c839) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdd5b3364)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0xda1ac2682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc157b2f4)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x13a2644a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3646b857)) (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da39471865)) (.fork (leaf 0xf61cc31833) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x122894)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xde19c17827)) (.fork (leaf 0x1b22e44c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1035ff260)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe619c31823) (leaf 0x133836))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdb5af24a)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac2582b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xbd5732e4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x6a054)) (.fork (leaf 0x1a22c448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12c828)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822844e899) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1288a0)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437851) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde14427847) (leaf 0x121812)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10815d) (leaf 0x1005f93f0)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b635469853)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb215429845) (leaf 0xe05b924c)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3382f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc4d82302)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433849) (leaf 0x138840))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4561234)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2444788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x123896)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd95ab248)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61bc35863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xba56d236)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x1a224447889) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf0dda256)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba35462855)) (.fork (leaf 0x1ce1bc33827) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1622bc568ab)) (.fork (leaf 0x14227c4c821) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023c4778d1)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xca58d240)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f725e)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc3585b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdf5b724c)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21bc35867) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f23c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf8dea25a)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x109145) (leaf 0xb255d2b8)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x15a2444688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe95cb252)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da39462865)) (.fork (leaf 0xf21d439855) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xd1d9c336)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x131832)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1a432845) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x1ba2744a81d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1021e43a859) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xdc5b1360)) (leaf 0x1ea2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbf57723a)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x7506a)) (.fork (leaf 0x1a625c49883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf4de2258)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da3a4728e3)) (.fork (leaf 0xf61d439853) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xce595242)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x14227c1081f)) (.fork (leaf 0x1722644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1025fd260)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x10d1d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x104a07) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12781e)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1de1bc35867) (leaf 0x13d84a))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2644b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfbdf03de)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a432849) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023e478881)) (.fork (leaf 0x19e27c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xed5d3254)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee39c71867)) (.fork (leaf 0x10a175) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd5da4246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xda19426845)) (.fork (leaf 0x17627c4d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10760740c)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91e0d18c8e8487068c64642418346322a11fc1a31911064e0c98ba2847b064c5d0423b83262e7a11cc193173908de0c98b9a832f065c5ca4235832e2e4a118c197172108ae0cb8b8e844f065c5c6419983322dda112c19916e9088e0cc8b72843f06645b8421783322dba108c00b16cd083e0d58b0e83df06ac58641eb83562c2a0f4c1ab1611079e08b8aec834b069456e41e5834a2b6a0d3c1a7159d06be0d38acc83372afc0cdc1af0337066c55841e3835e2ab20f0c98104cd077e1e081df915a26620edc26503b71f544cd41cd9316073604b81cd87c603ea0e5c995039712ec0e5c28305e506e632881b98ca626b20dbc173036f16bc0dbc8350b4906ce07f898a835b328c0d6cca503530a144ca41a3990a068e0008c8683432b940d0cae7033b16e44c7409b8ba2026e04d899083332dac0ccc17516d9065e5c481979716054634781518d2205464c8815182a226720cacb79032b278c5bd4193972e064e0be8b98818b17f4062c0c5132503c65ab80f196aa03c659480f193ba2caa077cb3f01df03bc5a0400b801603c65a880f1967e03c65a080f1824203c600580f1833e03c60d580f196a203c6078819395fe064e58781939642064e00581938356064e08b819396a2064e078819396a6064e59b81939672064e59481939656064e58e8193961a064e0d98afc82432c4c090c9db162903c65a080f1967e03c657a80f193a62bda005c1b7001703c4005c1ab00172c44005c19f00172c0c005c1a900172bcc005c1a500172b8c005c12100170654005c19700170664005c19d0017064c005c00b034339d40d0ce7314e5002e0058a808327064c547419d83422a620ccc19d154d065e0cc8ab6832b0654563412183462b52078c1ab01e3067c078c11701e30694078c1a701e32c94078cb2701e32c4c078cb1501e32c3c078caff01e32c04078caf501e32bdc078caef01e32b74078cacf01e303c4090c19b0243065c090caaf02432ac4090caab02432a7c090c121153903c655f80f1957203c655d80f181e206b20dbc1ab036f067c0dbc117036f2cec0dbcb3d036f2ca40dbcb2b036f06c40dbcb21036f2c3c0dbcb0103672bb40d9cae50367273457341b1965606c659481b1962606c64ec8b14835f06bc0d8ca9b036305c454e41af832e2a7a0d6c62f131506ae58281ab82ee2c1a0cfc117033f06a457841178356045e0d68117833e045e0cd8117832e045e56081179586045e55d8117955e045e55881179556045e54f8117822e2a720d6c1a715a106ae0d28ade835306a40d5c1a70357068c56941a9834a2b820d3cac9034f000c56541a595ae06960b98ad8834706540d1c19f158906560cc8195832a2ad20ccc19d03330664552419d834206760ce8a96834306840d1c1a3034b39cc0d2ce7114e1068e0058a7e8343064c546419f832a067e0cd8ab2832b06640cac195154506660ce819983322a520cec19d033f067c0d0ce71034339bc537419f801629f20cec1931515066e0ca819b832e2a820cac199032b065454941998332066e0cd819d9cde06767368a6c8337002c53d419983262a220cbc195032f2a440cbc197033306640cdce6b033739a45344199801629da0cbc193150906560ca8197832e066673681999cd629aa0cbc00b14f106565438193930a2a0a005c98114e90026004800b9452002a0c8c0090323289c00541838012060e512800a830300240c0ca23001505fe004817f9436002a003c009000f27ec0054005800a001e4de800682fb00140bec9bb000d05de00281779372001a001c005000726dc00340018002000e4da800282eb00040bac9b3000505ce00081739362000a0b8c00102e326bc001416f930e05be4c189a882d326140b4c981134d05864c18161930e26920afc98102bf26144d1415d92f6002a0adc8d3001505663f9800682af1f1400141558f82000a0a9c7bd0005053e3dc800a82971a6400341498bca001a0a2c5e3000d050e2ce8002826f166400141318b22001a097c58d000d04b62c58006825715ac00141298ad2000a093c565000504862b08002822f157c0014115800e04562ae8004820b001c082c55b000903e600380f98ab2001207bc00701ef155c00240f5800e03d62aa800481e7001c079c5530009035600180d58aa20002067c003019f153400040cd800603362a580008197000c065c549000103262a180088187149c00440c18a460022057c521001102b628f80088157147400440a989ae0022053c4d500110296150800481470a7c00240a1853a001204fc2990009027614b800481130a54002408785260012041c29100090206147800480ff0924000407984860022038c15f000901be0ae800480db056c002406b82b20012033c157000901960aa800480c7054c00240618256000202fc0af00090176053800480b7029400240598142001202bc09f0009014e0388000809f01bc000404d80da0002024c0670009011e0328004805b018c002402b80c20012014c05f0009009e02e8004804b015c0024023804e0002010c0050043008c003401f800a007e0108006803b001400ec01f000d006e002801b803a001a00cc0050033006c0034017800a005e00c8006802b000400ac0170005004e0008013802a000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (q (ReplayFast.packedGroup 6 0xf6e1ec81a682432ca4090cb2f024304840d343d996260f6605c8b1487af351c1ebc2f51a910f564c983d58eea0f56529877887a70ad41e9c2b702bd0f3e4c483cf8f0e0f3e2db828c87932f641e4c6f717b50f16202815e820304044c5438d871a2af20f5c1eb16910d361a68e3687870d3471a43c183d62d2a0d0c1a115d10da61b48af8809300f4024c04905990ef64c783bd8b6a0ef64c783bd8eb21caa1dcc4c9077312d44d543b799ee0ede1848cf8876b30b41dac75d185d0ece6a383b390fa35221d8c999076322641d8c15306210ebe16583af813a0b321d6c705075b071c1d6c16f075700140b443a998d60ea60d88c68874f30ec1d3cc3d074f30b41d3cc2f074f30841d3c9f918310e9644189ac87371d244c8439593120e56071839593ae03821c9c7a90ee50be630387728467131c4ca422f85061172108c2d30423270416741ef90f207be43a89ac83cf16dc0f3c5bb03af26240ebc0eb03af270407341b18f5a06c64c981b1845e06c611981b1932206c63da898a835707640d5c1d702bd067e34686e483330ea40ccc87d132d065e17c8994832b266c0cac401032b127c21a419388ae267208bc1710ad903be41a80ef90660582076c38f01db0e2c4d540c79332031e44d80c794c6225a005c19500170e4c005c1930017065c005c1a500172e1c005c199001707bc005c1e70017002c063c117018f067c063c1ab018f2d9c063cb55018f2da4063cb13018f06c4063c0ed018f2c54063cb13018f2d5c063cb55018f2b94063cae7018f031c077c613131103b657680ed960203b607780ed962a03b658980ed96ae03b65aa80ed95ea03b657b80ed81da0846315898a81df2c3c077cafd01df2c34077cb2301df2cdc077c0ef1699079e0f38211963a0846108839581e22cca0f7c21103df03c40f7c1ef072b2cdc1cacb4f072b002c5b4439382da2ec20cacbc5032b2f0c0cac393032b06545da4393834a0e4e5c18393846a0e4e11e822582da2eba0d2c225034b0e4c0d2c1eb034b2d3c0d2c1a5072b07bc59c439396ca0e4e0f5839396920e4e59f839396820e4e5b1839396ae0e4e4ef8b5483d706940f5cb3503d72ccc0f5c1b1034f066c58c41a5833606960f38b1e833707ac0cdc39303370e540cdc1a50337069c0cdc38d03350e560d08aea87270da457d438d871a0e4e4c5839395760e4e2c28ab8871b2ae41c6c05515750dee63b837b800e31e21bbccb106ef00146594373997e0dce15c8cc086e336041b8c2bb1b050dbe6fe836f895a37fa1a6c9a1069b38c41a6c34d1c5d064672b819183223962107ce5f041f002473041ef83ce07be59181ef841e07be1b481ef833e2bfa0f3c1ef03cf0dbc0f3c1a103cd0dbe1b48afc83432b940d0c98f03432b9c0d0c1a106df01f44c4416d974a05b65d3816d82da267a0f8c1f113210db633d872686d32bd41b4c09915ed0d9e5aa836796ae0d9e33083678cb605ba1b2c5710c410d8e0bb816886c309f41b0c2b504990d7e34186ea86bb37641aec47d1bb50d6e42b8996869f351c1a7cd49069f0b841a7c889132d07ee0fd8990869b13dc1a6c33913350d2e4ca834b84960d2e0b4834b80960a62043c37d010f021c1c14347932a0d1e1f1833f80a20bca19ac837066b0cd44cc433992be263a191c64702dd0c8624d8321894a26aa18fc62713110c760a681f08637119418dc46702d10c6620d83198832057a18bc995062f0bf415d42b9933e0ae615c8994862b265c18ac85d062b296c42f431384960b32188c859132d0c3e44e8998861b3764186c91d1bb50aae19382aa80ab01544ca420d985a08361068c2e8617198c185c66513590b0629882c185820c2e3c6899285f714cc17dc52f05f714c417dc99905f7264c17dc5fb05f71e3417dc6a105f71eb43bb42f79c720bde28d8e3a85eb220417ac87f02dd0bc617b899485df2f7c5fa41038206262a176c99305db1a843be42eb90c2265a172c4831355060670a81818302385a171c7e7120d0b866a382e18726352207fcdd901ff376c07fc92501ff249c0b7409b9316026e4e780fe8133026404dc09b13150b7668d8d2e85b3363c16cc17f1b210afe71f82be858b1d444c842c18a620b0629982c193260b062f682c18d420a6a14fc29f1c950afe14f8e48857b245c15ec91513590aee1f28994856324344ce42af8c7a0abe516863e855713d427542a38e2619b214ec96905390a866ec82a188d2376a14fce43053f060c722429d8d1a1d22101cc2d0407080c617415982b2265a14dc7a90eed0a664ca8299852e0a6650282f6852f0bec4ca4295830614a2149c4eb13410a461558291854a057a03ec07d052316ec4cb428785660a1a147c391051f0e340b4428d8c4a2622145c877051505660ac828d90ba0a2e43d816e851318a44c44287855a057a142c991050b1444142c09103e109ee377827b94961ba2135c40d04d72674135c40104d71074135c99b04d7257413542738b7609ce2db8273931209ce0758271820e09c6084816884d71f4c135c91911e909a6417826990620582133c33304cf0cc40af4265932209960fd826593d207da0acc99702b321640acc15910b9097e4c4825f8796097e03b80e284b30cb412cc32b02bd094e1f0825387d6094e4cc8251905a2272125c30104970c1c0b442499cce39da0d1c1a31921) (ReplayFast.packedGroup 6 0x33a20d6c1ad03cb0794115c22b047f08fc64d41ad835a334a0f2c38d03cb07941d6c49918c10e361b7838d892a312a1b7c29106df123461a4291846e0a462458c1e846f08dc148c38d181108de113823786de2fda113c16d044f08dc5f0416d805e05b61138bcc805f085c017c16d17750036007800d801a00be0b8802f80a200be148802e86d30aec467434d8dfa0d360df83ac85471ab4151c8db054705d4151c689054719cc151426f92ea1e6a136c9750cd109261f6826e846b1344136419b833608d20d7c19b035f2d140d7c1af04930da45ae42178336085e10b824984922d1a0c0c181069912960c084a486e30dc425245019bae37a227bcdd51bd113ce6eb8de689d737546f344e19b56370226ecdab1b7d136e6b6824289b335146ad44d79a86356a26acd451ab1134e6a18d58899f346c69844cd99e63422265ccf51a11132667a8d0a898f08ec66e41a398aa068a261cc57034512fe6158c3e896f30a461f44b598563102259cbfd182512b65ff8c148017002c5f6423d80162faa11acb45042d066e11a819b83362c6a11acb17166106467268190844b3934729412182422f520f1c12117a5002e090800b80162f5a0d2c1e3177904862568121844a048611e8121846a048609081a5834a2e12256c1e3178112a60f18bbe8323393c0c8429f9c820a7a1a6ce2d06991296715834c8787389c1e141819bf606021b8cdf90301091e6fa8246848735fc12142419afa090216ccd7b05b30b641b8c3711b110b6616c8d968947344424eccfb075333941bbc1ad199d08ee650823a8473327c11c4231993a08c21b9cc99045506b611f81ad86e606b61bb81ad992e06b60d68ca686ef0ddc65a437386e6330a0d1cc670345087e632821e83d3318c0f4437b98be079211fc499047f08fc1bdc37b075331741d4c3a918d90dee1bd8c7a8933311c24acc31091b306c245cc05071b2fcc1b7cbdd046f2f24113c16d176d085e5ad81ae82db0da40b6c16d042f08dc10bc227042f2df410bcb59042d05b60b68ba886d32d0c124cb171659068655581a0841f2aa40d0419184920646107819183223972107c20f1cc90926124836986d20dbe0c88e5a86d3083c731418183020da6709836986de381a0c0c1811c3d091e12383699c220da61b78e04848f060470e42438486091e1b88d8c84870b646cd42418482090e1b88d8a84830b646cc423b847609061208243835a32ba120c377197908ee1b98cca847308e411dc23b048306b4656423b86ee32ea11cc373199108c61188239847208ee0d68caa84730ddc65c423186e6331a115c22b046308c411cc1ad195108c61bb8cb684570dcc66241a3834608ae1158231875231d2115c37b1905087e123821f843e08ae1d48c72843f0dec64041e9848607a60f4821f875231c20f4c37b18fd079612081e583ca07a61d48c6e83cb0dec63e41e383c6079611d81e5824207965c0823083c705b45d641af835e078e11c81e38456078e10f8b7e835f05b45d541a183d206861b481a1834206be0f281af835e078e0f1838c882719fc4c744078826101e4ce8407880e122e46e899a89073824241c2331c1511f66b9847d9ae211f623e84839ae2120e1e68d7288fb077c4cb43a59a8e0e966a483a5869e0e921afc6f106bd11ee4c9847b8f520be21fec99d07fb143c117436180020d82039c17300e702cc039c09100e50aae15589a0849b0004126c257049b0ff412644778dfa11de0df847796ae11de5aa84778c9e11de3268477875a11de0918988836f18340dbc715036d11d61c3847593a20e02144c9890513188c144ca330511026e04d8102816305dc058445388a62672238c74f132111be3a6899088d71d2c4c84465800e1eea231c0010f91117647a899a88b724244ce44599222267222bc90b1339115600287f88893241c4ce4447921e2672073c0e713110eee1dd8998888b18844c444438ef2264a220c775132510f642f89968877216c4cb44398002093221bc85d132d10d644c89988867226c4cc43f7886a266a099c175026505fe0bf83f6885f05cc03940e181c22622075c0eb1311038e071898881cb03944c440e981d22622214c171005d109e21e899a884310e44cd441d886e266a205c43b1335101622a899c87ff11744ce43f588b626721f9c459133901a6001806887e312644cf41f583ea26420fbc1f7132107ce0f98990848b001c12241f983f226421f7c8fb13350bf617e899485e70bcc4ca4009801225f21f5c77b132503f607e898a81f703ec4c543e98c7a262a1f3c1730b490f96320898a87bf18e44c543db8efa264a1ecc63b13150f063bb899284471dcc4c941a788d6069e23889aa8243088c090c121034f2d7c0d3cb61034f2d5c0d3cb55034f03c40d3c3c1034f04840d3cb5f034f03c40d3cb55034f2d5c0d3cb61034f19340d3c98b034f2d040d3cb45034f2cbc0d3c1a707b32c4c1ecc0c516290f064c483c1821e0f064c583c1967e0f065a283c1965e0f060d381eb962607ae58a80bf8c1602fe05f899882430f04090c1eb02432d04090cb3f024304841ecc1eb07b32cfc1ecc3db07b30f041ecc3d907bf069c1efcb3107bf2c5c1efc1e907bf0da41efc1a107bf07941efc1af07bf0e341efc1e307bf2aa41efc9c315550f6e0f583db967e0f6e1e083db93120f6e59583db965e))) (q (ReplayFast.packedGroup 6 0x7c22b0c7a30a2911e62fd84798c0e11e62b0898888271e8c28d41d18f0a07463c58188827b050409ec165026502fe09e80bf8826266a05cc0b9017f02fc4c541c788f2071e0e8899080b7038c02dc05b01c906fe5ec81bf97b606fe0df81c7838e05a22c1c3e30b07025c1be43238c8a0c8a036c18700db01b40c4457b84b60b4a299c10b0a6704344d54325864a14ce140853289b703c426dc21709b7043c59f44a9859212a650582d08537181c14d417d82fa05ba241c9970907160c21d43778bda0f6a113c483044f2f1c113c989044f15ec113cb2b044f0ddc113c2ef044f162c113447d88fa136a16cc47d05b10dce24184a8835b15641b941a1890606862ac81a1834206b60d68cec84631564118436f89060dbe0d0836f86de313a11cc5590471131e2ac84c683c7120c0f141a589060692017c1a1005f120c017412189060482245c48309170684245429189060a460d0829083cb06840f2c48303cb15640f2c1e51a2516fe0d085bf89060dda1c6c483071b06841c6459183421646241859186de3122259c48309670684113416d890605b60d0816c842f120c10bc1a1042d03c624180f1834203c211bc483046f068411bc237184512b600584b286e3002c256422b890608ae2ac822b834208aa107c20f06e106061078180894b083c2524247841e091a270c59109c113762c884dc848311f4120424388fa090e6b782428b7b16446d345bb8b2236a22dcc5f30b7317dc0b043938726264a2d6c9ef07e116ae1d385ab9802302a2c3c7690b0f1d9c0b741b3857606ce46081b3932a06ce141837c82ff262c0bfc3e302ff04040bfc1b302ff024c0bfc05102bd03a62ce80e982fe26aa073c0e901cf26fc073439f9156161a1cbc397073f0e7c4d5407d80fa263a2d2cb570b4b19345aa41eb962607ae58a81eb83d616962f889888b47378c2d1cde50b470c342d1cdc51b99168645585a18bf210d22cfc2cd0b3b0c0c2cec3051355166e4cf859b894e166e0b183f08b3326542ccc3b71a09165e2c8859788fa165e6d785979336165e6718597932a165e66b859799d6165e68385979a32165e69585979a7e165e6aa85979ad2165e12085979b52165e6dd85978b26165e6db85979b4e165e16c85979aca165e6a885979a76165e69385979a2e16561db8d008b27083c2c9cdd30b27066c2c9c5010b2712942c9c24708d70a7c235c3c308d70afc2c7439b88d60e6e52a839a88f31c444c7423d923a08f623c899c8017120c005c23d0017002c2c9cbc70369002e0f1800a8b23267c2c8cd9d0b23101c6cf448396f2120e241859196f216465bd813c8907266c241c41316f5083e241899e8343083c0d0c0430341163e72a81908b1b18042c6c5c907cd162e1e48bb48b1326742c4c2830b1312ec229410f96ae043e0878b5487bf18041efc60502c100ce0288033806610a2096c3e9025b04b41ef41db932e076e0ed85878b6e0c422c1ca3305d5160613f8438879b0f342c0c8b1132d15fe2e78752835f1bc40b7419b9bc6066e6f2819b8542066e6e18dcc81e3066c078c0f1035d15ee107857b808206822bacd010ae73354675456f97b215be3848bda8adb37642b6c9311bb506d65ec81b5836a2f6a2b5cd470ad70e8c6a445698a2e15a6141856986fa15a650c8388832726740c9c1930ad328141fa419f9b6e3732097c19f025f1a34097456797b2159e3828bda8acb300c605414b9322052e340814b8dda052e0a582c48ac726442b1c6810ac711c42b1c14b0dd91586084898a8163022c058455f97b2157e37e8bda8abb30b42aec767185d04be09786ec8a9326442a4c7570a9104965ab812596aa04960918125824a05a22adcd3f1aa910be03a842e8ab3324c2acc2631929029e05389aa833306640b445578eb205ba2aacc0b18410f961f2855594720f622a9c98b0aa719142a9c5c507d115464c485518b6e15463c884448673258419cc339132d11be4c4846f8c8a11be2d8828c85db11bc4c840bd8f0a0bb205dc0bb017b02f40af426383b6098e1318996857b229c15ec8af0579153e253854f807e0b2a2a6c1f50a9b27940fb454b82c2152e2a281168a931a14238418f8312063e4f0818e8a8f1ac42a3c1670445151635785458d5a05822a1c16502bd150635485418d4e058229fc2cd0a7f27fc168453d91b214f646d816088df170c237c75908df0b14237ca4d08dd100e48c8403923605ba0cec19d13110f1620183c48a67095421c452983aa14a60e9815e806f00dc27c45278436149e11084428a4b105c292c41502bd13e613084f989560b2a19cc33909f313e44cd45238bfe0f9a290c8ad0a430f344cb451f915a147e455851f9312147e253851f807e0b320aac1550a3f055c224451d9aaa14766ab851d85c2147669d851d9a3a349a28dc9930a371a8428dc78507d514564c985158d5e1456307822281d72624075c0eb0a2b272c0724509893e142615483f08a0f2674283c5170a0f0534229422b845634f2268cd231a79128e6918d36893b33f4689449999a2339a1bdccd119d90dce1bd8372892b30cc624448d9866313a245c23718390fb66038c1c875b301c6114227844e2fd2017c02f17a10ea65dc8bd086ef00bc5e5423f97722f2a115c22b047f128c692422b83ca08ae24e8d1483cb0794115c3a919fd07960d681e586ee) (q (ReplayFast.packedGroup 6 0x1c4c337c71502c119b6297899886b7265c1adc35b0cdb298c21d4217842e19b6078866d8b4a2d02223c2b1088f297c22340478052011e02382ce863f041c18fc113063d05f61ce817d910a05f201cc047007119ae141866b8a2e160a334c9930cd31e1c1ea466583d2199661b8c4c8cc704fc0fa466185b236da261c8ab0985197e09c83f6898716dc43141e98ab207a20d6c5590359087e2ac821e88a7156426141a38ab2068a0f2c55903c905f60be816881d72674075c28301d70ff4075c06b08a500e64c48039807203aa32ec99f0cbb10341f8465b933e196e1fc865b89420fc232cc06702d1195e67885988b1f349c2c7cd410b1f13642c7c4dd0b1f13ac2c7c20f0b1f0a7c2c7c58f0caf0afc32bc3c30caf091c32bcde30caf374432bc5e90caf18ac32bcd550caf14742b2c3b31a65158e61d8563874e158e1da8564880f101c4cf414b9322052e0a585639476158a32acbd90cab1c2c5ed455d8aba263a329cc390ca730041f64413933a104e224841394ce116a05ec70d017b264c05ec7a3017b104c05eca43017919463d886518d1a1d4a234cdd908d3376c234c92708d10566290854e81b305644cb40d781ae036606c82ca8c9f12ec22f45e1933617860ca85e1893e01be037842682b317840ac44e1932e138643b84e08c9b08b40f8464b82a207e20cbc995032f0bf40cbc9c9032d19261e885ea8ab3316c2acc22118b104862ac8121824219263238bce824304845f3464797b2191e5ed864793e62f1a194cd0f06533434194c3290c8f2684323c335132d11a66ec846988d2376a320c64f0c8319540b7463f932618fe3d1863f8d62088a13ac275087118f624f863d84ae0b2a31dc16b0065182e4c4860b8796182e01f83948c131c5c4c745f3976a17ce1d485f397c617ce5f285f3836a17ce5e3823e8b77265c2ddc1df086d0d764cc835d81de0d722cfc2d90b0b35442c2cd530b0b0ecc2c2cd33094501562c2805580aa262a270c7d3090512fe15d85f2896b12fc25ac4b509c330b4270cc2f09c33094270cc1909c327e460b447d878211f629a89a086430c842cf424388fa1382118c24309c107a60f4823083c7078c5f3455982422fa2270c5bb09c108ee2dd8dbc847308e411dc559047708ec66f45ff8472336a2fec23919b109066b582408a4b02e4292c60b131508864c782218f2e08861108988853302e414cc609131506a614c81a881eb03d42ff401380261492058c01f016104f609a813c86ef264c1bbc7a906ed00ce05a80328b4316844cc4581817a264a291c7150a4716bc29145098a12267a27dc33909f5105615a8580881f10542fe4325855a0c96207832488d3121c23445ad8b5a267a0f0c26303c10ea61b983a88c73266431cc8ab0c7317bc187453b8a76267a080c98b0203022c08042518e1e09421cdc39b132118de20786378822057a317c40d1339160620785808c5735a412045ff8bfe266a292c5250b0117fe20185ff8cf21172128c5af0bfd03164cc80c59156094205cc0b9018b03144c444dd88fa1372314c30d1339189e0b686278966189e1778627836a2f1a312c4a70c4b1674166462391560c3a2decd5105b316f416ccd6505b1188630f82228a9b15344c840e98bd603a218fc989063f0a3418fca2b063d06be37981ae8c3f1c6c30fc71902c1187600f861d803a18765ab861d96aa1876092861d822618764c4861d8b4a262a2d1c99b0b4736b42d1cdb70b47374c2d1c5010b47083c2d1c29f0b47163c2d1c2bf0b470f0c2d1c5a3048d186e1e0861b94b2110230cc8370c330c9c4cb4537933e14de25385368c2f264c30bc3c10c2f110430bc1b10c2f29640fb45378d620fc229ac5370a6b14d430bc9930c2f25cc4cc4615932618561118615947a0faa19cc339131d119e4ce846788ce18560a381928c27262c309c22d0201039e07389888c232644308cc170c230ed4302cc21186d136e4c484db9656136a1cfc39f132d180e1068603840626aa058c27101610226229808981120fd214ec29d1321180641c8601907605822ffc83b0bff17341f345fd865617f612a85fd854a16020d3c10b034f04340d3c1a704e117de06b85f781b217de1d78270874f30f41d3c3a70bef305c61045f3932a17ce15481ca8be326542f8c1970be3280c17842af855e262a08bc6a3022f15c408b435d915610d214dc29b13250b966ec82e59bb60b961ae82e48b0f30b42c3c587185d0b3616782cd93fa0b320e2c49f062507060e081c5838a26aa2e9c0b30ba702d40af446988d2174e24285d3933a174e0b485d3924a174a2f5c3c7135501261d78049809205a22f4c5bb1b75179e04b83808bcb1e142f2c78b0bc705942b045e18b6605ba2efc60f0bbf18340b040fb81f6177e4eb80fc8baf264c2ebc60f0bad0e061c1838194060e022ebc0cf0baf032c2ebc5d713250fbe1f7899a88af267422bc45908af292c22b45dd812e0e0a2edc04b0135175612582ce833b1e1c0cec5b7088901f603e819c8ac3129c2ea42978ac2264a0d4c2f103530a5c0d4c233035306a422445d9809605a22ebc7850baf150422043ef88ba0fbe52383ee8bab00fc0c3431385520c4a2e9c00302dd118e3f3846283f326440fcc1f90ba7273c0fa45d18796153a2e1c1b10b871e8c2e1c5c313211726350829a8827104c4c945c3812e) (ReplayFast.packedGroup 6 0xedc22dc4cb08b7338c22dccef08b7341422dc3cd08b7133c22dc4ab08b734cc22dcc1708b7184422dcc4d08b707a422dc57508b71aa422dcd2d08b71bc422dcd3f08b7376422dcddb08b7136422dc51d08b7121422dc48708b7137422dc62b08b7011c22dc5e908b702e422dc55908b70fb422dcdb708b7125422d47299a8e1ca66a4872987321ca61d089aa8a3300fc28c447785de11de05c847788ee2f62393cc51043d1c9638687258f0e110a38fcbe308511c66594871993121c665da871985de1c6605c87198abe0d9a2bdc3010af51c5e19987168e1f0234387c3a306fd19c61a68bda8b5f0ccc338458d8b5e1632371cd010d5106e60dc84028b3316742cc45eb933217ae15d85eb85b617ae18785eb8a421b8a2ccc5eb0dc51636387858c8b2b351c2cacd490b2b1b242cac3a10b2b0e640e043299b5e0ca62cc8329879a0ca669583299a660ca669f832989b20ca626e83299b860ca64ce83298b2a0ca619487198d521c666a387199a921c662b587198de21c6644584688e2f024c1be45a38b46376a388c2ef18191c2e477870b91da0c4224ec2ef07d905f66a3817d9a9205f62b5817c88b706b422dc2d908b7126422dc49d08b51a8e66b8cea82fb222c0be41f58d4607d2384c3ed0d011bfe68086ff8d52349a37ecbd90dfb2f6c37ec1bf0dfb05dc35c46a7981a1a9a235c5e908d7388c23546a7982e1a9e30886a798421a9a378cd330de334b437846f7989a07a237ac2ef0deb3034610403d807a1bd618382ce8de334fc378c4d90de31474378c4dd0de318ac378c4eb0de317a4235cdd108d7378c235c24708d5047608e89aa8ddf09f421c46e98aea1aa2371c2d30dc72714168438d871a06b22d1c4850b47121c0b4445b9a52116e69d845b8b0a116e2d18d50878726741e1c6850787249c22d40358786057a006c035001903ee04b80fa8dc31494370c6070dc3026c370c98b0dc309c4370c0d700d91b7e0b086dd8b96148a36dc7a90db70e4c36dca5707811b6624c849c8daf06c4372436d931e0db64ae836c8d2f30b434bc697185d1b564ce86d58fc21b52004c7ab00111b56492845a8d9f264c367c66f0cd104c65e386ce814304c41464083810602822bacce30aeb26542bacccd0aeb0edc2ba46d191561112367c5bf0d7d1b2e34b81688d9315ac364c1690d83351c360c39d1a911afe17786bf8b1602e22cacce30b2b26542caccd70b2b33ac2ca46bd9196002209ac13f02690286050837e8d771f3c18846b98dfa1ae6382816e8d6f30b461b404582ee05ba018c03100891ace16f80fc8d57351c355c3991a911a564908695924626b2313c7cf073d168e1708d1c808f2d54023c61d008f011c0b444498e7a112639d84488787099c1b040d381a6153a15fc3c3057d165e260859c89e313b4278c4f11355163e416858f918218e226dc69509b50bde17b858e81731a5405cc0b90c4d164e17b85a28ab30bdc2c9432985ee0ca61948596844f02e4113c695044d1276194849c83431a540d0c0b9034315640d0436f81720dbe34a836e899f0ca426742dd86520b72017c0b9005d122e05c848b8d2a122a148c0b905231a5414845bf817216fa1c6c0b9071b1a541c645918172164634a8590896702e4259c695096503c605c80f085df1a5417742378d2a08de05c8236895b1a54256400b8d2a002e00586ab97fa3052115c32904571a54115c0b904571564115429f85ee0a7a15fc2f7057d1aa61948d168cfb1a545fd44298d2a2fe21e6c3291a310a261e682d2826716dc099c787026704cc144c131088904ce3c38133879e04ce0998288808b011421443cd879a19f2341c99d0d071a0c354c91b088d155e0e38557839e0f52210c7570aad04ce0218133879a0b2a080c139026502ae11480ab82220402053c421014f029c055c3f7015702ac21041e58d2a079619481e58172079667181e488d70bdc235c4a508d5167e17b859f9b5a167e268859f9aae167e315859f8bd2167e2cf85a28d4f30e4353cc0307d90bfe01282fe8d4b0fb4246c48d03d11a8e0a886e48d3f0154372469d807e1a6e09c85198956061a052c0a50a3301c40b44141828204d609a8132859312ac16442f785ee146628c869b933a1a6e71c869b92d638ea17bc2f71321146671c85198a3238ea1b8c69506e32fec1b84699984e0e9a34bc75d0d2f082c4c84437932e10de4168437915610da34acbef0d2b071c5f845ab932216ae60c85ab984a16aa326c9930c9b0f04326c64d0d2900b601681688cc3354433040b7933202de1df80b68d2b1ea44c54693807a1a4e18382cc8d2300f4189468f8bd23742345c9a10d171004344c9a10d13144c155468780860b2a326c5c30c9b19341e041959336065613081948a8705ac2a14681892a06b20e2c169038b00ec0e2467f933619fe130867f89ea109a33ec043088919e613082d2870b0e1433cc9d5070d136e05c84db837e136e30e862687c330b41f0c207185d0eee10583bb98020eee61783bb9816181210bc989042f01ec10bc3cb01cd02de4cc80b787c202de05b83ba82db02e40b6c98b02db2d040b6c10f02d907ae05c81eb842e136a05ccb1301732c5405cc1eb017302e44c54609981a18266108652838f071c304c6091325193604b864c8cef17f467746758a66026a339c52f133119c604a837c8cdf)))) (q (q (ReplayFast.packedGroup 6 0x132c053ccef014f05a4053c2dd014f1654053cd05014f05dc053c4d3014f19f4053c4dd014f34fc053cd55014f18ac053c5e9014f1564053cdd1014f36dc053c501014f0b64053c20f014f3544053c225014f34ec053c191014f349c053c2bf014f1b8c053c247014f33ac053cde3014f3354053c0ff014f1bdc053c5670e65024e0498102811b10744cd40479802011e4cc8047931e011e1da80479b86011e4ce80479aba011e4ca8047807e011e10880478c0e011e5a080479316011e29280479b5e011e4cd804785b6011e16f80478602011e05380478dc2011e081804786e2011e04c86f0801b267c006c00d008f13144ca400d932a00364cf800d896200365da800d834a0036090800d8016003629a800d8a5e0036298800d931e00364c9800d8e1a003635c800d965600360f5800d875200365e3800d847e0036214800d9822003625a800d9332003614b800d8ca600364ce800d85460036346800d8f460036248800d931200360ac800d876a0036186800d9b860036711800d988600366f6800d9aba0036295800d891e0036119800d89120036249800d81920036666800d842200362e8800d876e003601f800d853e003616d800d85be003616b800d8602003668e800d99c60036266800d85ba00360068047876e011e5da8047834a011e09080478016011e595804783d6011e1d48047978e011e11f80478852011e6088047896a011e6668047853e011e26680479a3a011e16e80479312011e10880478602011e01f8047807a011e15180478d1a011e3d180478e1a011e4ae8047861a011e29a80478a4a011e30380478bbe011e37080479316011e5a080478f9e011e60b8047821e011e188804785d6011e6128047844e011e2b180478d4e011e39380478dee011e2fe804799aa011e32b804799d6011e33e80478dc6011e1398047843a011e06b80478b32011e08180478132011e14e80478736011e4b5804785ee011e1d08047811a011e1c380479b5a011e0b4804789be011e09d8047890210fa006c435001b149c006c06d001b092c006c047001b15ac006cc01001b302c006cc27001b0e9c006c727001b17f4006ccef001b3414006c67d001b1354006c155001b34cc006cd3f001b3554006c62b001b090c006c4eb001b083c006c225001b0644006c2bf001b091c006cde3001b3744006c5e9001b08ec006cdad001b0b64006c69d001b3544006cd3b001b349c006c6e3001b33ac006ccd5001b1bdc006c611001b30dc006c513001b0eb4006c5af001b1afc006c035001b003459f4155933a05564b4815584a205560aa816084e701b413946b993261ae64cc86b98bf619a2034c04b00d1194e4cf86538976265222dcd411aa9070e5ec81c383862f6a122c1bb0489001660c80059322001622d8005800a194a079c0970ad1036607c80d981e60362338c67117b1133e5ec84cf8d722f6a229c55f08a706fc229c56708a705dc1b7423988a608e20d1c1a30471131e22984c6853f068c2634225853e08921e6c3cd099d1c6e1e68d2c8cfb0f3469541e383c619f2090c1210cf9087e629821e88532f94214464d8c9a264236dc73713251b2e392899285f30be44c945db8db6264a07ac0f901e9004e008801281630074058458f84421e622c6c2b9100102de05b899889e31b2c4c9447f906a1632006c0b50019111e2c789988823111c4ce40bd817a264a09ec4110279029602f80a4835b1cb40d6441d82161076086841d8a661076053841d89e2107623f841c8b9b26442e6c71b0b9b17342edc7a3053915e64c585798212176a1ecc57907b113965ab84e596aa139627281248d2b1a546ed45918b2206b205bc2a7016f285c05b4289851226222d1c5a31bb11ce662186f68de32644378c9690de31e8c378400992c6002239bc7a30e6f1c34111428985120b3a38ccc37091902ae055898a87770eec304436f85160dbe201836f8e3205ba0f4c36f03d106760ce89888beb17d439bc5f902c11cd643d843c8e6730dc398c2ef07591cbe4ae84c28e5b30042c8457d8afa1b92395c56706c5172e4338436855f172c15747198fc21c663e984548e2f264438bc9690e2f173c38bc7b10de31a341cd46d992061b6647f839a831b063436cc9bf031517ce2f984288d53340c35446cb8bda1b2e3d287248777121c61b400585de001600283bb877606fa316cb570c5b04645aa447785de11de23b8bda884f0f8c38b441d93361076213841d93c210720e0c1c102d1047619c811d89ea0c42053c99b014f042c053c10d014f029c138411b96aa046e08d811c890f0ed460c4477976a11da1b1cdd906c7376c1b1c0ff06c7121c1b1c48506c51396002864086d3144c1b4c37d06d3266c1b4c4e506d3137c1b4c65f04cd03ee07d898a840f30b4103cc2f040f081c365415d82b605760ae83698c5a0da222dcc1908b730dc22dc65308b7116c2c3420b985a082e617820b84161b66103824a85f31e9417c457584763742222c0430889136e59484db976a136e38c84db85de136e00284da892b333424ac995092b338c24ac3b70db1116e2b382ee8143028422240a78276029a1b8cccd06e32ed41b8c1a506e304841b8c37108b719f422dcc0f08b712d422dc1a308b7131c22dc0f108b717cc22dc42908b7302c22dc69908b7314422dc21f08b717f422dc99508b7) (q (ReplayFast.packedGroup 6 0xce6ae8033892600ce29a8033897600ce2628033807a00ce1db803385b600ce16f803385ae00ce1808033933a00ce6e18033978e00ce6718033899a00ce3708033979e00ce677803385ba00ce18780339a0a00ce33e803381a600ce1088033815200ce2a7803385be00ce16d8033807e00ce4cd8033918200ce4c58033811a00ce01980d18136034605980d181a2035e34d803481a7034c06bcb3f01af03c406bc23f01af10a406bcc0b01af308406bcc3701af1bdc06bccd501af0ca406bcceb01af1a0406bc6e301af0fb406bc2f701af1cac17740d38066034e04b836881872ed4061c1a501870484061c00b0187267c061c48f01871224061c0a701873004061cc0f018712d4061c5310187310c061cccd01870a7c061c00d01873064061cc250187263c061cdaf0187266c061c9910187264c061cded018714bc061cd5d01872664061c491018714d4061c98901872ca4061c8ab018717ec061c6b901871e1c061c5b7018707ac061c9950187338c061ce23018710d4061c19d018704cc061c1c701871c4c061c71501870a24061c3a9018712ec061c4c5018700f4061c3b70187049c061c1610187082c061c99d0187370c061cbc701871334061c153018730ec061c363018708fc061c11d01871c9c061c42901871784061c5fd0187302c061c24b018733bc061cc21018715ac061cd05018730dc061c3cd01871bdc061ccd5018733ac061c6e301871c6c061c4d501871374061c4eb0187083c061c22501870644061c2bf0187091c061cde301873744061c5e9018718ac061cd5501873504061cd2701871a2468e40a79c46029e05380c39b86030e4ce80c3861a030e06b80c3931e030e4ae80c3999a030e4cf80c38a62030e62180c3801a030e60c80c3976a030e0d280c38242030e00580c38192030e29580c38922030e24480c38422030e05480c39322030e2a780c3878e030e30180c3896e030e14f80c38ba2030e68e80c3807e030e29780c39332030e0ac80c39326030e6f680c39aba030e24780c38926030e29a80c3932a030e67180c3898a030e01e80c3876e030e16d80c385be030e16b80c38602030e5e380c3899a030e37080c3979e030e16e80c3861e030e06180d38ba2034e2a780d39332034e0ac80d39326034e06980db81b6055635c81558b6e055604d81558e2a05561d8815481872cac061c1eb018708fc061c42901873044061c5ab01871c9c061c5fd018733bc061cd05018719f4061c0c3031326540c4c3b70313338c0c4cccd03132ed40c4c1a5031304840c4cc11031316ac0c4c727031317f40c4ccef031334140c4c67d031330640c4c00b031312dc0c4c29f031313340c4c2dd031326740c4c30d0313370c0c4c3b3031323040c4c4d50313262c0c4cb410313043c0c4c0b9031318240c4c6f7031333540c4cceb03131b8c0c4cd27031335040c4cd55031318ac0c4c243031313ac0c4c20f031308940c4c19103130afc0c4c2470313378c0c4cdd1031308ec0c4c2d9031335440c4c4d1031312540c4c681031330041f640c39a66030e28980c39a7e030e26c80c3818606262ed818984e606264ae8189807e062610881898c6a062604b81898a4606261bf81898a8a06263e7818985d606263878189874206260c4824a84e72cfc139c47704e71824139c6f704e73354139cceb04e71b8c139cd2704e71474139cd3b04e718ac139c24304e713ac139c20f04e70894139c19104e70afc139c24704e7378c139cdd104e708ec139c2d904e73544139cd4704e73524139c6c904e70e840c4c5990313087403640c39322030e28980c38b5e030e29580c39316030e07d80c38066030e2c180c3812e030e11480c3806a030e27480c386fe030e2cc80c3872e030e06181898cc6092a0aac5450bb5035e05380d7933a035e00680d79322035e4cf80d78a62035e4c980d78a5e035e4cc80d78466035e24480d78922035e29a80d79312035e45580d78bf6035e4ca80d7886a035e2f580d7931e035e4ae80d78d72035e3c380d78b6e035e15180d78266035e0ce80d7879e035e38a80d78512035e09380d78086035e29e80d782c2035e16b80d78612035e16580d78f9e035e1d880d78676035e26180d78686035e0a480d7870a035e341836e814f267c053c4bb1329011e10e804780da011e2ca8188801b267c006c00d008f13144ca400d976a003629a800d933e0036297800d8a620036244800d801a011e4c780479326011e38680478d72011e595804783d6011e1d480479332011e24880479312011e0ac8047876a011e60080479b5e011e4cd80478ca6011e6e18047933a011e71180479886011e6f680479aba011e29580478466011e24980478192011e5e380478f46011e3468047852e011e11f80478852011e6058047814e011e4cf8047891e011e2448047801a011e29a80478a5e011e2988047931e011e4c980478e1a011e35c80479656011e62180478ca6011e24880479312011e71180479bda011e29580478926011e0648046814f1b6c053c435014f0f54053c527014f1ab4053c155014f2654053cce3014f34cc053cbb5014f0694053c121014f303c053cc27014f0e9c053c00b014f12d4053c727014f08e4053cccd014f0844053c5d1014f00f4053c03f014f0edc053c5fd014f0c04053cd1d014f0744053c06d014f) (ReplayFast.packedGroup 6 0x7363d181cd839a264212bc2570ddd09e63d186208043007c010c02104f3265413cc2a904f3092c13cc27907d312ec0cb4003876a000e2c380039322000e00183e987c205a21ebc6f307af15dc37543a793160e9e2e783a791820e9e3d283a78c0e0fa2022c56f008b01140df4399874e267214ec1cf042f263c10bcc010731041e4c48107820e085a0ccc3d70333000c0cc414b9322052e14e814b8b8e052e4b4814b8d1a052e0a5865f825e197e0b7865f8806197e3f089128c9b2644326cc170c9b0ed4352410182be04061e281008907129c241c03f075d119e21d84678906119e03e80e287f726741fdc51107f70fec23345038506140e1f18388874326241d0c27107430e840b44037856600da244c5030911141e4ce85078506141a2ddc1d30b7707541e9437f85060dfa165c5bb0597098c16540d3820a034e07c80d3821e034e069898a8c370aa434341e383c6186e5ec861b8242186e0d2861b976a186e4f88bda8967186c32641e983d2263a0aac155132508de2598236832726740c9c9910327051c0c9c1f9032701c40c944bd897a267a291c5231329126e154849a88c7118c4c9447788ee264a061c0c313250e6e356839a86170c2c4cb40099286002206cc10501b10a061408992898b0cb432f408581660212238c4c5133d0b164c882c5858a11c21b0c33106c1186e30d89928c770adc31d46b790621b720ccc1991a8d1a9e29789988d2b14bc4cf401b80361a5600b81be8d230084348c01d037d0dfe28b837e8b4f0a3c1dd402785fa009e01382f2831f169c0c74689893e16b20f7c93d03dd027604e8992825b04b40b74541932615062a0809c8cf3129c33cc03f0cf30f2c33cc3130cf30aa433cc06d0cf317441ffc2550a850fce4ce83f387fe0fce4f483f2833335240ccc56b0331105612a84148ce7129c166466384e2198e102853285030f04140ca5704450936140824c8cbf01dc19446579316195e1f180fc8ca7127c33c46438b5a0df621f899280230054008c01106fb099c1bec51306f919064c986418bda19a213ac16704eb1ac44c9424f849e09d231ac9890c6b00ec31ac10901c900a64cd802984c21782012c029004b009407e460982d21826125860984f2065a2cdc4a70b37005c2cdc0190d2111ee4c9847b885e11ea1d0c07b01cd00ce1d080328a170f4c28544c5898a166e154859a8c07017c0b4442f8d620fc2042c085085d17ae4cd85eb8942177632f899a816302c42eec2010bbb08244d545c5932617162a2847a897b12f42cd45258a4a26822d9c535134116be11085af8f0e182a2c1c5130b051666298899e86c310641b04589931216261e5805a8ac7302c2b1c5ab0ac7309c2b1428d93120a362db828d91560a32109c2210427071c109c21308810eee28b8388846f07ac11bc373046f2f3c11bc71f046f303411bc23707770eec4c743e78e2a0f9a0f4c29103d115f660c85908ab31a546ec4539931614e65a08539821e16fa0c7c5c107cd01ae038806b80d607ca016c18f005b01b4016451d85521472292c5110525148e1f181ca87ef14bc4cc406f80de0fda231c78d08c514764d0851d94421476262859a89a70b74269449b8936147618282108a1718ec0af411d91b204721b6c5b706d9140612584cb84021672261c1ff0b390946306825084d309a436f44b78b6a10ea075c99d01d7143c07544938f3a0faa247cded048d076e4ae81da891b173c246c28b091b1f84246c96910e5122628589aa890f2674243c50f0b1106e648a81b9922e06e204ec785013b19bc22040818102027604e83168903302c240c6050ded03ee4c580fb87c603ea0e0cc010383302c0e0c1c1131d10fe4b9843f887e266223bc78708c717ec2204459986e087a21fc539133d1076078841d83d610765a0841d89e22caa1d3c459074f293415842338466267a0b6c98902db2cac0b643a39a0a0f321cec681073b0ed44c7439b8d5e0e6e4cf839b81de19ca0aac0d702ab26240aac7a302ab08840aac1550737290c1f54399981618421c3c28b070f1c0c0f742259316089659f8476832308940c840d79326035e3c380d78bf6035a064c0c913250dde38286e684e709cc201407383aa01ce03e80728237046c5ab41e9891a07a624381e880670e7401942419aa209021b8c7a90af90da62ff8cee8687354c120432983aa01ca01ac31900690b1651d82c4861716cc39a42f78d1a0bde09782f78dda0bde068816e85132d5c144c30b16a909ce2d9827390f6218a10dc5130bb907061d683ba831301f41ca41558442055610d80d68127262c049c0b3012504ce0368168823b1f3c23140db8fce151206bc99301af1c3406bc7a307b5001600286b681a72d5c069c64116a9034637c80d18df626b2064c0f1019307ac064cb4101932cac061c78706ed029e078823e811b1714321403d9a0a19f2019c3a300670e640e0400d9c4600364ca800d999a00364cf800d8a620036621800d801a00ce60c8033976a00ce0d28033824200ce2478033891200ce0538033980200ce6078033984a00ce06480338a5600ce2488033818600ce1088033815200ce4c880338a9e00ce1e380338c0600ce61d80338e4e00ce2fe80338ba200ce68e8033807e00ce2978033933200ce0ac8033801600ce25a8033853e00ce6d78033933600ce4c980339bda))) (q (q (ReplayFast.packedGroup 6 0xfae32a84728757173c1d5c9690ca106f612e8210837716540ddc1bb037b06f43944367835a1252148c29106cd020e12e808381060b3a1cec49f073b17842ea409b80a2026a1b3c39d0af9096e30e825b8c5a096e1d583668203150c080413384b604ce253813287b70fac1edca4307b5121e34084878b22121e2ae858685db2644176c70d05db1e9417644818c322682227c6a9089f338c24c43ff838e0ffe334898e87ef10fc2c942af855e262a0a8c15107ef1a341b0c62f090d0c764c4831d8bf6067217ac99505eb114417ac44f05eb051c17ac24b032d0bbe14c82ef8432088a14ecd47053b220c6a4427d99c609f64ca827d876e133211fc1c9072d089e3d4822792e2089e4b1822792861af2112c991044b144418e4217932e085e006821784c60c4210acbc7042b0f240f641dd8ac61c9a0ecc6231331073e4c481cf8bf613fa0e0c4a708f506ae29781ab8a6a0c3a0b6ca210525059e4cf8167944211c2098c4af026312e44d540c982620fb202cc99100b3023c02cc05903ed030e0088528813f0f2c04fc4c5013f0ffc2a74015899200566718cee801f263c007c00f002b2cfc00ac0f1002b17cc00ac1c1002b2ed400ac015013f139c04fc471132900565e380158186005611f8015844a005659580158b320a72007cbb5001f071c007c00f002b2d0400ac0f1002b17cc00ac1c1002b0a7400ac015013f027c064c1b501930bbc064c16d019317ec064c0c902cf263c0b3c09f02cf003c0b3cb4102cf03c40b3c5f302cf07040b3c01502cf0a740b3cbb502cf06d40b3c2ef02cf05b40b3c7a302cf17ec0d540c9932203260e780c9931e032621f8668813f003c04fcb41013f03c404fc5f3013f070404fc29d013f2f1c04fc0c3013f2ed404fc23f013f136c04fc10f013f089c04fc599131d00564cf80158a5e2662007c00f002b0fdc4cf400f932a003e0b3800f8192003e595800f83d6003e2f9800f801e00564c7801598020056605801583b200564c48015839e00564cf80158a16005600880159886005637b801583ba00564fa8015802a027e4ce809f89ce027e1f1809f86c2027e198809f84fa027e1c4809f813e085610a821788e22f1a10ac8c1042b17cc10ac1c1042b2ed410ac0c3042b08fc10ac969042b173c10ac2ef042b006c10ac691042b157c10ac567042b1bf410ac28f042b0bd410ac7e1042b265c10ac82d10e5059e06481679656059e0f581678be6059e10b81678dee059e4fb8c42819303240b3c53502cf27dc0b3c4f1131d03264c880c9839e03264c780c9932603263c380c98bda03263d482b480230f8c008c097002309f400840c3931e030e5da80c38be6030e11f80c38902030e1a682ee802b030c00ac991002b073c00ac993002b263c00ac01501932ed4064c1c701931ac4064c0c902cf17cc0b3c1c102cf12040b3c34d02cf0bbc0b3c23f02cf2f1c0b3c163133d030e00a80c3976a030e0b380c39652030e0f580c38be6030e0e080c38b92030e0b380c39652030e0f580c38be6030e14e80c3838e030e00a80c3842a030e4c480c38d62030e061898e8b932d042e4c4db0b9308fc2e4cbc70b93058c4cf4167802a059e087816782ce267a20ec1eb047d059e0b3841d932610760b1841d8f461076358841d978e10765da841d838e107629a841d8a5e107631f841d8c2a10764cc841d8b921076303841d965610762f9841d847e10765a0841d8d7e070200ac98f002b005420ec0f1083b2d0420ec1eb083b2cac20ec41d0c9b2644326c1cf0c9b264c326c7870c9b17b4326c1c70c9b14d41ea441d802a107629a841d93ee10722ccc7a30b3314d42ccc9f70b3318442ccc69513310ad60e382b58a6a0ad64fb8442835716640d5c5350d9500562f9801589ce00564ca8015802a06ae4cf81ab856a06ae15b81aa802b267c00ac4bb0bdd003e0078015802a06aa308c5fb0d9518162fd86688bdf267c2f7c4a707e112064c88481983212060e78481980212066218480800b001437b4399933a0e662b38399899e0e6620183998fb60e6214ec993053b311414ec29d0ded06ae0d585ef8e7217be294821683db2f3c38f41dd83da07760ee85ef983217be616860483b307642f7c1d50bdf184439c41c1931e070660081c1838217be37b85ef8c9a17be0e78c428b9303c42e4c1eb0b932d042e4c5ef165515362e4899288cf265c233c2eb08cf077c23341f58a9a07d227fc6d113111086358865a805b0394016c05b0059092612484fe87b3265c1ecc82d05d50e9e6128c3a870704c4384405980b20e0e02f838283732f640dccbdb03731c040dcc7071359011632a804482df262c0b7c40302df06e41ec412d931604b62e7812d8f4a04b20a2c16f028b10840a2c5c70ea504b61d3812d918204b60a2812c8aff1e942bf4693880610422b7c3010add10ce219869394ca10d2343c67b0d850f961f2898a8b0f0f84272447387c211ce1d585868247048c239c07b01c111b61e5846d807e13e20d3c1a708db11b4239c4730a650d365ed834d97b20d36616834d985e0d3634b834d8ed20d3232fc4a70cbf0aa43494621895e03b22bbc9890aef08842bbc03f01c5000e34b80028adf096c1684461933a1186257846188c20fca00fc01f07410ff64ce83fd89760ff620683fc87d30c9c1f4c28f071107363d481cd8362) (ReplayFast.packedGroup 6 0x1364d0804d8a5a0136295804d880e013646d804d932a0136048804d8a0201362e4804d91b201364c9804d8bbe0136154804d8a2201362ca804d92020136481804d91fe013647e804d809a013e28e804f8d42013e027807f931601fe4c7807f813a01fe0b8807f87ae01fe2f7807f82ca01fe291807f8baa01fe02a807f905a01fe1af807f851601fe439807f850601fe04b8264809f264c027c6a1009f1ea4027c54d009f1ad4376404d933e01364d0804d8a5e0136203804d91b601364ca804d81220136280804d8b92013646c804d932601362ef804d855201362ca804d9206013647e804d976a0136026804f809e01fe03f8095933e02564d08095857602560e5809580aa025625385f280ff17f403fc0cb00ff06dc03fc83500ff06ac03fc63900ff163403fc8a900ff129c03fc53700ff12f403fc80300ff17cc03fc26f00ff28b403fc29b00ff053c376404f933e013e4c9804f8bbe013e203804f8bde013e4c5804f9342013e480804f9206013e47f804f91fa013e203804f82d6013e0b2804f84ce013e4d0804f932a013e0b5804f82ca013e2ea804f905a013e0b1804f8a22013e0b6804f81e6013e15d804f932a013e13a804f8a5a013e295804f8a22013e010804f85e2013e045804f812a013e17a804f8696013e2a1804f83f2013e13f85e0809b0694026c99f009b2684026c52f009b3574026c52d009b14ac026c407009b236c026c995009b0244026c501009b1724026c8d9009b264c026c5df009b0aa4026cc43009b3064026c511009b338c026c595009b37b4026ce23009b240c026c8fd009b1664026c3b7009b17bc026c537009b12f4026c16b009b0594026cbc7009b12fc026c98b009b2d04026c021009b03c4026c1a3009b0fb4026c4cd009b1c9c026c5cf009b1484026c8ab009b147c026cccd009b2624026cb2b009b0c14026c20b009b0c24026c677009b043c026c159009b027c026c373009b0e8c026cd1d009b3084026c03d009b1994026c6e9009b349c026cd41009b1364026c5d5009b0ecc026cd55009b18ac026c231009b114c026c989009b264c026c07f009b057c026c5d3009b0134027c04f054b039c152c58f054b0a944c7458f8cc6185a229c16d08a710b4229c59f08a71254229c4530359053e0a7858e8bfb16542fec99f0bfb26842fec9030bfb23f42fec4070bfb14f42fec1290bfb129c2f9c99f0be719742f9c1630be71ea42f9c42f0dc9099615d8265932a0996481826591fa099618b826585e6099602a82658dca09960d8826584ca17ce0f885f385ea17ce10085f3841216722f0c0710c9d0bc628882f189960bc60cb82f185e2178622885e180aa178636b81f089971444265c9950997263c265c281099706c4265c265099707c4265c0af0997132c17a40f390e603ce1f180f28bab099c33545cf886a173e21985cf890219aa25fc4bf0b9f1ea434f45c993421726298899e8a0314d44d04091934202464cb8091864e02421f6c3ed0b550cfe4ca833f87a60cfe19f815e83e708a40f9c20103e7022c0fb4091933e02464ca809185520246203809191b202464d080918b2a02464cf80918b4e02464c9809191b602462ef8091812207ce4c781f38a6a07ce14081f38d6217ba048c09103e726540f9c99f03e70aa42e44091933e02464cb80918b4e02464c980918f5202464c580919342024629680918a5602460d880918a2202464ca80918b2a024624b809183e602460ea8091812214060b68501850a1406132850189de14060a3850188a21406280819683e7267c0f9c49703e726840f9c99703e7101c0f9c5a703e7264c0f9c7a903e726540f9c98b03e706c40f9c51103e716540f9c54303e709fc0f945a78a6226820f9c99503e7148c0f9c3e303e7025c0f9c50303e7012c0f9c1f30b4f051c2d3c4510b4d07ce0f985cf814a117a2e4c5950b93101c2f745859326161635785da87ef36b41fbc4d107ef355c1fbc58507ed166629785998a6a031a1fbc62b07ed16564cf8595897626521fbc5e907ef0b641fb40f181e2165638f85958852165632380a68b2712642c9cbcf0b2710a42c9c2150b272ed4053459186e61646388859187922ed20eec4ad03b9068e1d681a387da068e25a81a38b56068a017c499005d161e683867c8afb341c38d43cd9a0e0f322bbcd050e3500562ff80148abb17fc67844ff8bfa0052278c5fd19e1087e61c821e89cf30e437b41e383c6303a26dc1e31821002e0f1800a8243048460743ed824230421d6c121001502e605c83ac875302e41f64373817230320f5c1eb075109e60f5837281e303c41d4423784f2264a0f4c23703d10db61b6898e899318444c942a58f0e15da12bc2a504ad05b60b689a0886710cc4cc411d905e047225cc6a1097306bc34344af999a12ba1f5cbcf07d70fac38f41dd896a07720d1c727034507760ee81a2895f12bc25cc29f0973310c25cc99f097314c44d044af895e12e65da84b9834a12e609084b9801612e625a84b99802303a257c4af0973048425cc373097303c425cc1eb09732d0425ccb2b097312e4264c99309931a84264c5ed09931ea4264c78d08f912e64d084b98a62267a257c00b095f3004257cc0f095f12d4257c29f095f310c257c9a1095f14c44cf449981e20dca239c99108e7305c239c3b5074d0fae34b83eb8036)) (q (ReplayFast.packedGroup 6 0x50c0b9c74302e7027c0b9c17102e702640b9c1b102e7058c0b9c15f02e7103c4cb40a5814a07e202ec09f00bb017c02ec53d00bb268402ec04100bb026402ec0cb00bb236c02ec99f00bb024402ec0f300bb236402ec99900bb14c402ec99300bb177c02ec14300bb1d0c02ec1b100bb053c02ec98900bb144402ec52d00bb14ac02ec4bb00bb07c402ec1f700b9050e4d081438a62050e4c981438a6a050e35781438502263a04fc9a1013f032c04fc05f013f14f404fc8d9013f236c04fc091013f266404fc99f013f14c404fc993013f177c04fc52d013f14d404fc52b013f12ec04fc0f3013f010404fc143013f268404fc095013f075404fc511013f266404fc99f013f14c404fc993013f177c04fc52d013f14d404fc52b013f12ec04fc099013f240c04fc8fd013f101c04fc2a9013f05cc04fc99f013f268404fc535013f14c404fc993013f0aa404fc1d5013f266404fc5df013f14b404fc52b013f12ec04fc099013f0cb404fc98f013f149404fc137013f06c404fc09f03130a140c4c45103131abc0db4173932e05ce4168173818a05ce23881738b4205ce0958173825205ce3728173836205ce3a18173850a05ce2288264828726240a1c2a902871abc0a1c173028707540a1c511028702640a1c1b102871d0c0a1c143050905ce140898e828701740fb4137932604de2a282808197017c065c53d01970244065c9a10197267c065c5310197264c065c9910197027c065c0cb026f1c344c740cb8a6a032e4cf80cb8a62032e28a8998813f267c04fc531013f1e8c4c940958a1e0256141842680bf236402fc8db00bf024402fc99900bf268402fc99f00bf14c402fc99300bf177c02fc53500bf032c02fc09f00bf017c04ac9a1012b267c04ac041012b026404ac173012b14c404ac143012b236404ac8db012b024404ac999012b264c04ac5df012b14d404ac09f012b088c04ac14f012b06c404ac441012b04dc04ac0f3012b101c04ac743012b058c04ac04f012b02540c4c4e90313263c0c4c787031326240c4c50b031309fc0c4c4390313098c0c4c9990313103c0c4c997031325740c4c86f06b502564d08095933e02560208095813202560798095812a06260b981898a6206260a1818991b2062646d8189812206264cc8189932606262ef81898a6a062604f8189844606260a78189880e062202fc23713210176228805d832e017617a805d860a0176181805d80ba017e02f80b0836f132c0cb40d190f203460688386831302640c4c22303131d0c0c4c1b1031314440c4c1f10313051c0c4c1f70313058c0c4c189036f26640dbc477131d06264c4818981f606260288189809606260af818984ce06262818189849e180a027c4bb009d058e0e98224829f06c40a7c531029f264c0a7c3d3029f1e8c0a7c991029f16ec112409f933e027e154809f9342027e4cf809f8a62027e4c9809f8976027e2038536812b267c04ac4bb012b03cc04ac091012b010404ac9a1012b236c04ac8d9012b101c04ac633012b18c404ac095013f264c04fc14f013f14d404fc09f02c714f40b1c14302c714dc111414f8552267a079c99f01e72654079c2a901e7262c079c09101e72664079c0f3029f14f40a7c995029f267c0a7c4bb029f01040a7c095029f050c0a7c407029f267c0a7c9a1029f14d40e040f3931603ce04a80f3812203ce46c80f391b6027e4d0809f9332027e1ef809f8a6a027e2c2898e812b267c04ac531134102464cf80918a5e2682040c5b901031e341b24041933e01064d0804180820206297899880830104040c08101231b644c74081808202064d08081933e02062988081932602063d189908083267c020c9a100830104040c5311325010602080818f4602064d080818a6a02064cf808191b2020646d80818bbe020602080819206020647e80818102024624b809182c602462a380918c3e024613a809186e2024637280919316024602a85228103267c040c99501031654040c2a90103101c2f7404f932a013e008804d850601361f1833e8083236c020c9a10083267c020c99500830244020c50100831724020c8d90083264c020c5df00830aa4020cc1900831654020cded0083388c020c901008323fc020c52f00830134020c1c7008313a4020c98f00832574020c1b7008314f4020c1710083175c020c52900832ed4020c00f008309fc020c07f0083004c020c599008317f4020c98b0083030c020c82d01e5004e4ca80138a52004e009804184c6010613f8041931e01060e38041932601062ef80418576010618b8041810201060138041840e01062ab80418cd201062e280418082013e110804f9312013e4c5804f911a013e448804f807e013e207804f8586013e0c483108083338c020cc4300833004020c1a500830484020c3a700831c9c020c369008312b4020c4b5008308e4020c27d008314a4020c98f0083071c020cd5d0083264c020c5df00832654020c557008319a4020c5c50083152c020c22100832624020cb2b0083262c020cb4100830104027c10f009f030c027c5cf009f0ea4027c3b3009f1484027c681009f18f4027c395009f1ba4027c495009f36b4027c357009f0edc027c577009f34a4027cd1d009f0e8c027c4d5009d01fe02a807f825201fe179807f85761662027cd41009f13741fb404d933e) (ReplayFast.packedGroup 6 0x34fc26b42ab9a7e355a153c3ad0969083e711820e854b388c252429b9c460afa020c041132d0a3e3c284b884df09bc4c940d190ea034205dc70d017502060408988850b0f6c4c941f383e626420b1c163132102e605c809981320dca017c02f0e3d09fe16e84d484fb0d4c2924275931209d6455831c8017002c13ac4b504eb30040f1426f8a8a0e4a022c0450d01093e127899484cb0db4132c0810cdd093e0b389a0849b130c12540c78576031e1ee80c6805b2624016c03f005b12ac016c02d049b0a9c126c3bf075d050620b8140847f262411fc999047f16dc11fc8ab047f02041ae423d811e08f61c88380844b3084112c373044b089438840bb8f02124a016c989005b0efc016c03f005b12ac016c69d005b02ec0164239999a044211bc5c1046f16a41f3422d864e08b614783808247048c4c442258d221392111c03f04470f2c111c261044711b4111ca09059108863988090843f113c693405d979e017210ac991042b25a42a44213898a142a0e0cc190381082e4cd820b92ba082e3e783ee83f30af40fcc76308c907c6371857c83d7122c38c40ed983203b661080ed81da087a088ccd50221070638881c0839f1c4439841118aba044206bc49d01ad03b6600849c819f00fc067c043039d00de4cd803784c200de01b80ec81030334040c0cf0101032e5e380cb8256032e2df80ca83ab16ac0eac56303ab02f460141cb8792072e38881cb8792072e62181cb931e072e05e81cb983207066108090837b0ecc0decd331a7506de4c981b78c0e176a0d9c1b103671e8c0fb419997b206665ed81998386066611f81be809b2654026c4bb0099065666a84f08317266c0c5c8d908b9019666b837a80c70194031c06303150626297899882e70ea40b9c49d02e71874338414f876e26520a1c099028708545da4137812e140a095cbc70b250116022849c8223161c088cce319d503f629889a081e7127c079c65301e70b34079c521088903b60af80ed878a17aa06bc7190ae5031618081bc80a71674167404f81da0e12013c301004f097416740238046009e029899c80470aa4011c99d0047264c011c023004f0f8c013c98b004f0f74013c999004f181c013c4bb004f1084013c43f004f176c4c74023933a008e141802387f2008e02780238046009e18d80278976009a015c02b05fd008e01180c581e603164cc80c5818a035e4c980d78c0e035e04780d7933a035e28b80d787f2035e25d80d78a0e035e4d080d781ae03f615c80fd856e03f62dd80fd84ce03f615580fd836603f62cc899681af264c06bc42101af10fc06bc5db131d03164ce805387f2014e25d805385521a22011c2a90047008c029c52d1341008e4ce80238506008e1fc802388c2008e011805380a603161cb80c58a562682055c1c70c2d014e4ce80538976014e28b8053811e014e4c5805387c6014e14180538712014e1fc80538a0e014e062805384ce2682011c98b00470f8c011c0ab00470444011c08f004708a4011c0fd0047008c029c99d00a70fe4029c4bb00a7141c029c05301af099c4d0405381e6014e4cc8053933a014e1fc80538976014e24f8053933a014e28b80538a0e014e2d680539326014e210805380a6035e126899c80a7174c029c15f00a72624029c05301af07cc06bc0d7131d03ce29789a081971c44065c58b06e503164c580c58976031614180c5856e0d1a052c0bf014b19ec052c99b014b13d40ca409f8362027e116847c813307ac04cc71f013310a404cc6470839017e11e805e81233004048c98f01231994048c4e701230ed4048cc190939010648d80418806010614580418b6a010203fc50500ff14342ce405f85b2017e0cc8d5080bb1c7c0da404f933a013e25d83f28083265c020c95d0875004e4ca8013933e004e25d801381e6004e04880139332004e02080138132004e4d0801391b6004e46c8013880e004e29880138a6a004e02f80138a7a004e0b880138196004e2888013813e004e009804f809e01763a1805d8e821452027c04f00bb14d402ec99f00bb14c402ec99300bb05c402ec99900bb177c02ec52d00bb14ac02ec05d00ff267c03fc2a900ff144403fc4bb00ff266403fc90300ff23f403fc40700ff20b403fc0c500ff11c403fc5a100ff04ac03fc12900ff0ffc03fc6e500ff099403fc1b100ff11440f8405d932e0176207805d82be0176294805d844a01760d8805d826e263a027c0c3009f1754027c3e3009f0a0c027c14d009f0dfc027c2a9009f009c027c0a50c9d004e04f80138196004e02f80138a7a004e0b8801391b2004e46d80138122004e4cc80139342004e4cf80138a62004e4c980138bbe004e29a80138976004e07980138082004e04c80139bda004e71180139206004e47e8013880e004e0a180138362004e0a780138e86004e0b180139832004e027801382be004e13f801380ba004e0e3801389d2004e21c8013931e004e13180138bae004e5da8013801e004e35780138f3e004e3d580138aae004e10980138f12004e0b98013905a004e4ae801380fe004e0cb801380260626163818985860626207818988e206260d58189872a06263758189914a062603e818981a210ea0b9c9a102e7267c0b9c53102e7264c0b9c0cb02e702440b9c99902e7017c0b9c53d02e701040b9c8db02e723640b9c5df02e7))))) (q (q (q (ReplayFast.packedGroup 6 0x31c1cbc1b1072f160c1cbc097072f0e5c1d7c119075f01641d7c2770cb10eb64cf83ad8a62264a1a8c35506a30d4430d41b5836a136a02ec05d09b50ea64cc83a98a5e267a1d1c999074714bc4cf41cf8ae602460e7809086f713441bdc34706f5002645f8008872f144c1cbc0970c2d035e2ad80d78556035e6a380d79a92035e2b580d79a76035e44580d78ce2035e06b86fe854f3004153438b96520e2e0a1838b98320e2e4c8838b93120e2e2aa838b8cca0e2e273838b87c20e2e12d80c8870f17e41c340cb978e032e59480cb883a032e0a180cb8382032e2af80cb978e032e59480cb883a032e0a180cb9832032e4c480cb800a032e0e080cb81960dca12bc40904af0cc412b437186e21bfa16cc36d05b315941c541b983720b6644384ce833f338c2b9405f8d1e017e27b805f841e017e0c8805f8536017e1c9805f872e017e6ed805f8ada017e02f819e83d31a3c16c400b9312002e00581e9931607a60f483a393260e8e2f683a3933a0e8e4d083a3933e0e8e20683a38a6a0e8e4ca83a389760e8e15483a38f520e8e29b83a38502263a16cc4f7054b0e4c152c2a505e507a64d081e98a62267a0d0c2e106d904560f481158522045666b81a081ef03dc08ac11505b106d613c81b5836a050a02ec12b00bb126402e43979bca123a152cde305490e4e6f1848e871b335c2ae420f9bda083a15bc3a3056d0e2e1e682b685bb0b7415b436d879a135204cc0990d31097638886988443113c694402f805e0882055c0ab1325071612e81c485cb25a41b642cf89760b9200ec2cf1321005e00b801c817702ec4c9402f805e1642038c38d0929002e4c4800b933a002e0058071933e01c64d08071881a01c61c58071932201c62d38071932601c64c780718a6a01c635380718bf601c64ca8071897601c61548071881e01c63c380718aae01c629580718bde01c629b80718cbe01c62a18071813e01c61968070871f12ec32e438b933e0e2e4d0838b93120e2e089898e83ff02540fec5430bdd01c64ce80718a2201c61f18071850601c604b8071871201c61f48071871601c61c78071828e01c60fe807183fe01c60388393877210121c3c387131108664cb821992ba1aea005c00b0433268410cc9890433263c10cc99f022714d4089c531022714bc089c35b133103b64cb80ed92ba03b6419862681971a4412d400b9342002e00580cb9326032e298899e80172684005c9910017002c065c99f01972674065c40d01972654065c09501970044065c4bb0197141c026400b8016265200fc7cf0d9d002e4d0800b82ce002e4d0800b8a6a002e4c8800b933a002e1db800b9832002e68e800b932e002e594800b9312002e5e3800b8286002e005801f85ea007e1c9801f9332007e6ae801f888e007e2fd801f905a007e455801f9682007e129801f886a007e671801f8572007e00f80cb9312032e1c980cb9332032e2fd80cb932e032e41680cb9342032e29a80cb9156032e21a80cb931e032e2db80cb92ba032e13a80cb8762032e09380cb8d9e032e298899e803f266c00fc98f003f0fec00fc4ab003f1e1c00fc5b7003f0a3400fc0cf003f333400fc027003f131c00fc34b003f133400fc61d003f022c00fc697003f044c00fc2dd003f16fc00fc0cb003f03b400fcc21003f19dc00fc03d003f007c10cc2190c25007e68e801f932e007e621801f8cca007e6f6801f8dd2007a1c9c9a1072714bc4cf41f5836607d21c8c5f5070d0b2e165843a870f15c42a8402f805e050a1c2c6370bdd0d966058365883a0d921c1c44d0707112c23a438189420e06218818686ff34cc1bfc2e10ab50df6594837d93120df64c5837d967e0df62d283a886f70b84120434d89761082076cc1901db3084076c45901db0d340764373813230821b8c1c10ae50db6386836d8eae0db6342857e86d30d3434041ad8d0206b61a681ac85ab30041c1422184420b561e482d5869a0b565da82d486cb3084002435d89de0d76282816c86b7264c1adc7a309910d4e25d8dc2868f0b8422d433f93160cfe460855285cb08cc341400785ca001e0038558863b0a0c18ec50f08bd0c6e3048994860314ec1be41819342060629a81819b5e06064cf81819bda0606297818183020c066ae866085a70c6c4cf42a782420a9a055c5fb01571e34055c0ab08c5097624f825d8552097612e82d386020b4a18dc4bb0cb504664c581198096046608c8656862f0b1c18bc4f7062f0c346e242a1854218a20a1c27902850bfe01f862485eb136c2d540458006011205cc98b01732d0405cc10f0171042e085859c85b3230416cc82d09190b5605c8664803f349c00fc99d003f266c00fc2a1003f36bc00fcdc5003f0b6400fcd33003f0ecc00fc4d5003f116c00f42cf98320b3e1f682cf87d60e9a15fc303057f0f1c16a4247867210da0cdc99f0337265428e41819b5e06060c0899a803f137400fc62b003f36bc00fc99b003f267400fcdc5003f0a84167401d803a007a0c0c2bf0303066c0c0c24703030a6c0c0c181032106d60da81ec85e70a6c0c842d9856e0b6669d82d989ba0b6615e82d885e334ec178c14f0dfd00be0da802e85b313ac16cc62b08d50b3e163846a83030604166c4f7059b0b1c166c2a11b850b266db82be847708ec27942c78bd213ca15fc5e91ba50af66a08d56856f) (q (ReplayFast.packedGroup 6 0x347c10cc6ff06f5016e31a805b80b60c6a10bcd33042f156c10bc2ab042f15ac10bc6c1042f34ec10bc1bf06e10836258820d89820836174820d85ce19d2063c0c7133d07ae4cd81eb84c207ae25381eb80ee07ae1ac81eb8bba0a1a0b1c4c102c712c40b1c20d03d500ee4cb803b807611a20afc16302bd00ee2d1803b8b6a00ee43d803b80760b2a101c723059507c60f8899e83ef0cf413e41e782460aba034c3e100d3081c034c27100d1034e60c80d381a6079e4c881e7978e079e1b4848681cb265c072c1e701cb03940fbc521043104260848069807601a6183806883e314c44d041eb840607ae1f081eb8d2e07ae32481c483bb34740eec11103bb15cc0eecd1d03bb0aac17840179656005e5e380179316005e5a08017821e005e00b81dd833a077633881ea82bb050c0aecbc702bb16fc0ae41ad978e06b606981ac839f03c400241bd84ba06f604c81bd8d2206f62af84e4833b2d040cec12b033b2f1c0cec53902bb0dcc0aec58b0de9034e5e380d3814e034e06480d381a605ca078c0f102bb157c37a415b933a056e25d822e829307c40a741218dfe053a08cc45b023306f415e40f1967e03c60788119844a262a022cdd9008b376c022c485008b249402240ff933e03fe29889a081e7267c079c2a901e72624079c17701e716c4079c24b01e503f600a80fd801603f64c480fd8f9e09ca00ac0151341031e15480c789760e12055cd4701573524055c34f01570a74055c3a50157222c055c885015724f417b407199c601c666680718ae601c637f80719a7601c61208071868601c62b580718d8201c62518071837e01c2041c989010722ac1c340819a76020615e80818c56020611880818b7a020611d80818aea0a92012cd33004b19dc012c03d004b0b74012c4dd004b13ac012c20f004b0644012c29b004b0e4c012c68f004b18ac012c55b004b0aac012c56b004b1b04012cd3b004b06fc012c1cf0dfd00561278015931e00561d18015933e00564c48015802a00963c880258a62009629a80258a5e009616080258226009617d8025932600964c58025932200962fd80258d4200962898025812e00962ab80258cd200961e080258156009625980258e2600963cf802580ce00960128081893e02063458081932e020645580818b6e020613a8081851a020607e8081847e02060508081861e020604080838086020e15c80838576020e0ad80838cde020e04180c7932a031e0ae80c782a6031e08c80c791a2031e21e80c782d2031e13680c78292031e18f8666804b0e8c012c99f004b14c4012c993004b0054012c98f004b266c012c0c7004b009407fc2a9132900964cf8025944200964c48025822600964c880258a2600961d180258a6200964c980258bf6009629a80258f2200962ab8025864e0096149802589de009635080258966009616080259316009604b802581560096033802585f6009629580258a5a00964ca802587c6009611e80258bce00961168025849a00961a08025868a009601282d081fb262407ec8ab01fb20cc07ec39101dd035e12681f6818f263c063c989018f1e44063c997018f03b4063c8ab018f16dc1324015931e00564cf8015931200560898015978e00565948015976a005620e8015933e005613c8015980200560908015828600562b18015931e00561d180159a6600560058015931200564c88015983200562aa8015818e00564cb80159a3e0056193801585c200564ca80158a62005629a80159442005629780159326005662180159aba00562fd80158f0e00560ee80158e4e005600280158aae005600a80d78d16035e26980d79336035e6d680d789ba035e18680d781ae03f633580fd9b8603f627580fd841e03f60c880fd853603f61c980fd8d1e03f631580fd8472156a06bcd3301af0b8406bcb2901af09e406bcc0101af048406bc14301af158c06bcc4301af1c9c06bc1dd01af005406bc4d301af137406bc99301af267c06bc2a901af0edc06bc4a701af2ed406bcbc701af263c06bc98901af262c06bcb3f01af0df406bc5a501af06dc06bc1ad01af10bc06bc38d01af12ec06bc03d01af370c06bc37f03d1031e60080c79652031e0a180c79832031e2aa80c7978e031e5da80c7883a031e4cf80c7894e031e13c80c78242031e2b180c7931e031e1d180c79a66031e00580c79312031e45580c78b6e031e4ca80c7876e031e15480c7875a031e2fd80c78f0e031e1e780c78142031e06380d7865e035e19980d78662035e19380d7866a035e6ae80d78a86035e68e80d781ae03f607e899e81af310c06bc1dd01af1c9c06bc00501af005406bc53501af288406bc3d501af0fc406bcce301af333406bc4bb01af003406bc21701af19dc06bc57301af08e406bcdc301af098c06bc95d01af1c7406bc2d901af10f406bcdaf01af30bc06bc4dd01af052406bc0d701ff03fc0f440c79312031e1d180c7875a031e2fd80c79156031e4c780c7833a031e1e780c78f0e031e4ca80c78b6e031e4c880c78a26031e4cf80c7894e031e29880c78a6a031e51080c78a5e031e2ab80c78526031e19c80c7818e0d46419835186a20ec20f4c62b03d10bce1c982f2818f14d4063c3d5018f1c54063c713018f2644063c557018f144c063c161018f1514063c585018f049c063c47d018f12cc063c98b018f) (ReplayFast.packedGroup 6 0x30632180c18a5a030629580c181be030604b80c187c603060ad80c1826e03062b480c18182038e16580e380fa038e19480e3806a038e13180e385d6038e0ef80e38a3e038e07183948243262c086c4a7021b14dc086c643036d038e10e859c81bf14ac06fc52d01bf129c06fc03f01bf257406fc99d01bf144406fc40d01bf20b406fc2a901bf07c406fc99301bf16dc06fc78701bf17ec06fc8ab01bf0d6c06fc02101bf10dc06fc55701bf094c06fc1db01bf21f406fc19301bf0d2c06fc49b01bf153c06fc2bf01bf037c05840bf988602fe02e80bf83aa02fe39380bf807a02fe33b8ce2816b1bfc0a740a98a8602a60fe80a987020032047c573011f3474047c45b024102264c980898f0a022635080898f520226303847c80f334cc0ee40318062267a028c1f100a3264c028c7a300a306c4028c09700a301440af4031932a00c60278031855200c62e8803186aa00c64d08031806201e60e380798a2605b2018c03f00630224018c3cb0063013c018c99500630aa4018c5d1006300c403cc22300f3166c03cc67300f3268403cc5b300f307c403cc99300f3262c03cc60700f31ea403cc58100f314ac03cc99b00f30a8c03cc95d00f30d5c03cc26300f3129c03cc03f00f30f2c03cc58500f3110c03cc52700f3151c03cc66900f31e2403cc1d100f3038403cc06d00f3061c03cc13300f3015c03cc079011f02fc047c177011f01fc047c22d011f089c047c8c1011f09a4047c16f031502264ca80898552022601f80898ce6022618280898606022602780898ba202261ab80898692022612a80898796022631d80899342022629580898a52022611280898a5a022617f80898a66022605880898452022610e80b480632654018c2a90063013c018c1f10063264c018c99d006312ec018c9a100631034018c5d1006314dc018c35500630c04018c525006306dc018c1c70063262c018c04f00632674018c9a100631314018c40d00631444018c3cb006307c4018c993006300c4044c2ad01130acc044c28701131244044c497011314a4044c14d01130504044c52501130224047c271011f0d64047c5af011f023c1ea4031934200c60278031933a00c626280318a5a00c620680318a2200c62958031807e00c61e5803183e200c64c980318ba200c624180318ce600c612a803186aa00c61a4803186ae00c62a1803182da00c62d7803183a600c6294803187aa00c62e98031806202a62fd80a981c602a607380a9874202a610e80a9821a02a60d380a9828e02a61fa80a98152048e09881238cc60a52047c299011f17ec073404f809e267a030cc19039d013e02780618cda2682027c995009f0aa4027c997009f0f2c027c1f1009f264c027c061009f00fc027c4a7009f166c027c5d1009f19cc027c305009f2684027c513009f14ac027c23d009f023c027c98b009f013c091c1f10247264c091c0610247265c091c99502470aa4091c5d10247023c091c98b0247181c091c7a902471a84091c78508f9013e180804f8a5a013e510804f836e013e358804f885e013e099804f85b6013e16b804f843a013a047c9a1011f144c047c63b011f179c047c4c5011f030c047c345011f0c64149408b9a76022e180808b8102022e186818080c304f4030c99500c30aa4030c99700c30f2c030c1f100c3264c030c9a100c30624030c22300c300fc030c4a700c3166c030c5d100c314ac030c99b00c319cc030c0610117262c045c60701172304045c22701170c04045c52d01172884045c1b701171ac4045c42f011708cc045c4bb01170b6c045c2d70117022c047c1c7011f0894047c2ff011f0874047c06d011f04cc047c513011f023c1f4408b83e2022e4c9808b8d62022e4c5808b8b0a022e3d4808b807e022e1e5808b8c82022e293808b8116048e099812383ce14f2045c1f10117264c045c6b10117262c045c7a9011700fc045c3cb01171904045c3d50117149c045c789011704cc045c1770117048c045c16f01170f94045c6d3082101864cb8061932a01861548061831201862e8806184aa018601f806183e201861e580619342018629580618b36018626280618c76018610980618a8601862948061844a018618080618a5a018617f80618452018610e8061826601862f1806180f6018604580618402018603081f78c1607de1ad81fa831307c40c4c9930313265c0c4c3cb031326540c4c2a9031326840c4c78503130c040c4c52d031314ac0c4ca21031315340c4c98b031313140c4c03f0313129c0c4c5d1031318ec0c4c673031309540c4c305031314a40c4c543031308940c4c2ff031314cc0c4c229031308740c4c0b50313022c0c4c3f103130b6c35940b5894e02d618980b5849a0912028c1f100a3264c028c051016b02d40e6413d831204f64ca813d933a04f625d813d932e04f620a813d855204f61e5813d83e204f64c9813d934204f6288813d881a04f6180813d8a5a04f6295813d807e04f6253813d8ba204f629b813d8ce604f60db813d860604f6182813d931604f6262813d8c7604f6285813d8a5204f609e81f782da07de0fb824b8626092e1a280b0831306244d0404983a20126036804880bf017c125c68f04973764125c3170549012603d80488483150c09942398d4608e61db86fe845f0d8c1c9422586ba268210cc9970433))) (q (q (ReplayFast.packedGroup 6 0x1166718045821a01162b980459b86011637f804588b60116315804583020116347804589a201161668045892a01161078045808a0bca057c1f1015f2654057c9a1015f14ac057c52d015f02f4057c63b015f00fc057c003015f127c057c2a9015f144c057c097015f095c057c529015f05b4057c4ed015f10b4057c053015f0844057c229015f07cc06b409d92ba02764c9809d8d420276416809d8b6e02762fd809d91560276270809d81da027606c809d88660276385809d813a02be093828e8007013c001c3b300072654001c2a900070edc001c0c1000700c4001cd1d000707c4001c993000712bc001cccd0007066c001cbc70007310c001c99b000736b4001c30d00072684001c003015f0c04057ca21015f14bc057cd5d015f038c057c04f015f07c4057c993015f2684057ca21015f14ac057c301015f20b4057c995015f0aa4057c031015f18ec057c0af01b7181c06dc8c101b71adc06dc1b701b706ac06dc54501b714dc06dc1df01b7056406dc51f01b7000406dc48301b70b6c06dc2d701b714a406dc1e101b708d406dc4fd01b7144c06dc09701b705b406dc38901b702b427d40af818202be02780af83e202be4c980af933602be4d080af8a5e02be6ae80af944202be29580af8a5a02be18080af800602be5da80af861a02be4ae80af9b5a02be41680af876602be4ca80af855202be01880af9a3a02be28980af815e036e29b80db8466036e25d80db801a036e13180db873e036e59580db81ee036e34680db92d2036e12880db81b6104a057c0c1015f013c057c1f1015f266c057c9a1015f2654057c003015f0c04057ca21015f14bc057c513015f3574057c52b015f14b4057cbb5015f0c34057c95d015f36b4057c82d015f0ecc057c031015f3474057c123015f0f8c057c097015f07c4057c993015f266c057c9a1015f144c057c63b015f066c057c2a3015f2574057c82d015f0aa4057c299015f1834057c60f015f177c057c53d015f0004057c7cf015f0474057c0f5015f14a4057c88f015f05b4057c311015f0f64057c07d015f21f4057c28b015f21b4057c329015f0e24057c1fd015f0834057c2d7015f0ba4057c233015f02bc096c1a9025b0734096c12f0c95048e36d812381ee048e59581238b6e0482071c98b01c72cfc071c06101c706dc071c44701c704ac071c2f501c7338c071c53701c72cac071c72701c71334071c4bb01c70074071c67701c7370c071c57301c70444071c6ff01c70db4071c45b01c504862e581d881ef07c407bc4af01ef0edc07bcce301ef133407bcccd01ef310c07bc19b01ef2d0407bc12b01ef2f1c07bc2f501ef1c9c07bc67701ef00f407bc27f01ef137407bcc1901ef029c07bc10f01ef067407bc00501ef15cc07bc6ff01ef116c07bc62b01ef0b1c07bc20f01ef064407bc29b01ef0e4c07bc68f01ef0b2407bcdc301ef16f407bc02101ef04dc07bc4d101ef06641b3406193160186303806181ee0186386806185ca018609683aa803b07c400ec19b003b2f1c00ecbb5003b2cfc00ec0a7003b04ac00ecc4300c1000e0f880039326000e35080038f0a000e00e80038602000a00ec98b003b1ea400ec60708f9000e4ca80038182000e027800383e2000e4c980039336000e4d080038a5e000e6ae8003821e000e0cd80038d42000e05e8003861a000e4ae80039b5a000e41680038766000e1548003876e000e01880039a3a000e2578003999a000e5e380039886000e0db80039682000e24c80038256000e02e8003803a000e05f80038e4e000e27f800384fe000e26e80038242000e4ca800387c6000e04b80038182000e027800383e2000e4c980039336000e4d080038a26000e29780039aba000e6d680038062000e68e80038336000e5e38003999a000e4168003876e000e3508003836e000e5a080038256000e05f80038766000e25780039886000e02e8003817a000e24c8003803a000e393800389fe000e13f800389ba000e60c80038cf6000e186800392ba000e15480038832000e20d8003881a000e13580039b86000e2758003841e000e0c880038536000e1c980038d1e000e315800388b6000e37f8003807e000e25380038a16000e19480039802000e03e80038aaa000e165800390fa000e1c4800384ee000e00181238cca067a090cce3024300fc090c4a702430434090cdc3024313ac090c20f02430644090c29b02430e4c090c68f024318ac090c45b02431bfc090c5730243072c090c5bf02432cac090c5b7024317ec090c2cb0243219c0ec410d8c760436253810d807e04361f1810d812e0436154810d89760436141810d8ad204362f7810d832e0436165810d82ca04360bc810d80fa04362db810d865204361ca810d858600d205ac0a7016b00bc05ac5730169038e26e81e8818303044cf40df83e2037e0cd80df978e037e29c80df9316037e08780df9682037e62180df980200ba060c99501832674060c1f10183264c060c2a9018312ec060c0c101bf19ac06fc98b01bf268406fc40d021903064ce80c1932a030625d80c1855203060f880c1932603064d080c1881a030609080c1932a030601180c1933a03064d080c18a22030620680c1809e030641680c1932a030625d80c18552030601880c1933603064ae80c1807e030625380c18c7603062f780c182ca) (ReplayFast.packedGroup 6 0x465108011836e00466ae8011811200461cd80118a6e00465da8011897600460068011814e00466e1801184c600466718011873e00462668011965600460de80118e4e00466008024800f000c003c995000f0aa4003c031000f013c003c1f1000f264c003c097000f0f8c003c00700232684008c51300230044019c21b0067021c019c63b0067030c019c16d006702b4019c04500670c04019c52b00672884019c1b700670e6c019c53700670034019c4fb006709240f04019803200ce2cd8033821200ce1e88032808b07c4022c089000f000c003c9a1000f144c003c995000f00c4003c0c1000f025c003c3e3000f19ac003cdc3000f086c003c52f000f3574003c087000f07c4003c19b000f2f1c003cb41000f0174003c12b000f266c003c30d000f36b4003c3b7000f3474003c4af000f3334003cc43000f0114003c995000f2684003c003000f00c4003c0c1000f025c003c3e3000f19ac003cdc3000f14bc003cd5d000f144c003c087000f07c4003c19b000f2f1c003cb41000f0174003c12b000f266c003c30d000f36b4003cd33000f0edc003cd1d000f12bc003cccd000f310c003c0bd000f0754003cc19000f1c9c003c4ff000f14b4003c52b000f02fc003c2dd000f1374003c4eb000f083c003c01d000f0a6c003c393000f1a3c003c62b000f156c003c00700a706ec029c06900a71994029cc010aa901165da8045814e011618080458a5a011629580458332011612e80458e4e011627f804599c60116600802480771a3c017c393005f0a6c00ec3010321001e03c8ce280072654001c2a900070edc001c0c1000700c4001cd1d0007013c001c1f10007264c001c4af00073334001c19b00072f1c001cc4300070ecc001c82d0007000c003c007003b262c00ecb3f003b018400ec7a9003b181c00ec8c1003b04ac00ec2f5003b268400ec727003b13fc00ec02f003b2ed400ec03f003b0c0400ec1ab003b14ac00ec52f003b06dc00ec447003b056400ec51f003b357400ec6b1003b338c00ecb2b003b19dc00ec01d0077300401dc03d007715cc01dc0d3007709fc01dc6ff0077125401dc45b0077134401dc62b007708c401dc18100770e0401dc0450077071c293402f932600be303802f8f5200be350802f8f0a11f2003c995000f000c003c49f000f0aa4003c0c5000f013c003c82d000f0ecc003c3b7000f0304003c031000f3474003c1f1000f264c003c4af000f3334003c19b000f2f1c003cc43000f00fc003c63b000f00bc003cbb5000f00ec003c607000f2304003c227000f2684003c401000f14bc003cd5d000f0c04003c1ab000f14b4003c52b000f06dc003c447000f077c003c8a9000f2294003c159000f147c003c6b1000f0d34003c537000f338c003cb2b000f18f4003c303000f0b6c003c2d7000f370c003c4cd000f050c003c1b5000f1074003c529000f001c029cc0100a7158c029c72700a719dc029c03d00a709fc029c04500a736bc029c4dd00a713ac029c20f00a70644029c29b00a70e4c029c68f00a718ac029c45b00a71bfc029c51300a7025c029c38900a715cc029c199012101164d08045807e01162168045870201160b68045843a01fa01dc04f007720b401dc031007707c401dc99300770c0401dc9a1007714bc01dc03b008b2cac022c5b7008b1e1c022c5fb008b0764022c557008b144c022c867008b091c0b6403b932a00ee0f8803b818200ee027803b905a00ee180803b934200ee297803b9aba00ee295803b8a5a00ee001803b880200ee0cd803b978e00ee5a0803b80ba00ee017803b976a00ee31d803b807e00ee087803b893e00ee154803b818a00ee1d9803b806200ee68e803b895e00ee666803b988600ee04c803b81be00ee393803b822200ee27f803b84fe00ee01d8045805e01160278045800601164168045934201164ca8045893e011615480458a56011629680458802011631d8045807e0116289804584ae0116294804582da01162768045885a011624d8045801a011602980458a6601162f7804583fa0116114804582ca0116059817e807736bc01dc4dd0077300401dc5130077025c01dc3e30077095c01dc529007705b401dc339007713b401dc04500770a4401dc0650077087c01dc45b007718ac01dc07300770ce401dc9a10077100401dc49f0077376401dc03b015f107c057c085015f00340fe4073858e01ce1078073832201ce14d8073872601ce34780739b8601ce25d80738ad201ce0fe807380e60b2a022c3e3008b2f64022cbdb008b1a44022c1c3008b0664022c1c9008b09c4074402f83e200be4c9802f8d4200be3c2802f805e01163d480458c0e11f2017c995005f07c4017c993005f013c017c9a1005f14bc017c63b005f000c017c82d005f00c4017c301005f144c017c257005f14a4017c16d005f0ce4017c02f008b2cac022c5b7008b17ec090402f83e200be0cd802f809e00be060802f934200be289802f932a00be31d802f800600be12b802f8a5200be0b6802f867200be200802f980200be297802f9aba00be018802f9a3a00be666802f895e00be621802f978e00be5a0802f80ba00be095802f83aa00be393802f89fe00be1d9802f905a00be1db802f821e00be180802f817e00be13f802f815e00be6d7802f89ba00be05e802f983200be29c802f805e)) (q (ReplayFast.packedGroup 6 0x14bc008cd5d0023043c008c4a700232ed4008c3b700231c34008c3b50023305c008c35b0023001c008cb2b00230a64008cc010023004401ac107006b005c01ac0c9006b338c01ac155006b06fc01ac111006b065401ac681006b15cc01ac6b1006b079401ac239006b068401ac219006b134401ac4dd006b017c01ac38f1b85003e699800f801e00d617080359b8600d61808034809f07c4027c993009f000c027c991009f02f4027c995009f1e8c027c70d009f0a14027c155009f16bc027c07b009f01dc33c4035821e00d60f88035932600d60cd8035932200d605e8035933e00d62538035976a00d61da8035982e00d62578035999a00d65e38035988600d61ad8035800e00d65958035853200d63038035836a00d60ce8035980200d60838035968200d6239803588b200d63328035819200d60df803589fe00d608880358d0200d608a803589a600d610f808080432684010c1f10043264c010c99d00432654010c00300432644010c30100431c34010c7a30043267c010c2a9004312ec010c40d004314dc010c2ef0043044c010c4a700431974010c16b004300fc010c15500430594010c47b0043262c010c52d004314ac010c021006b0ff401ac3e3006b0a0c01ac0eb006b069c01ac2fd006b0d2c01ac05b006b075c01ac2c3006b01d401a40498dfe053a01bc215006f20b401bc2c5006f0a2c01bc721040500be164802e801325c40044029933600a64cf8029880200a64c88029807e00a624f8029879600a627c802984c200a627a802983d600a633f8029855a00a62548029805200de01b80498146012613880498166012608980e6807308c4019c575005f08ec017400f933e003e192800f881a003e0f8800f9326003e001800f9322003e05e800f8a56003e386800f801e00ce14c80338bf600ce0088033843a00ce0aa80338a6e00ce29680338c420e0a018c4dd006318ac018c4eb00631a3c017c20f005d004601f80118ba20046339801184be004601c80118b120902007c99f001f129c007c301000f0f2c003c1f1000f264c003c0bd000f00fc003c7a3000f1c34003c35b000f149c003c443000f18fc003c0490c15000e4cf80039342000e00180078a5e2662001c99f00070304001c03100073474001c04f000707c4001c993000712bc001cccd0007066c001cbc70007310c001c99500070edc001c2a90007000c003cd33000f001c007c49f001f00fc007c9a1001f1004007c513001f3004007c1e3001f0044007c7a9001f181c007c089001f2ed4007c00f006707c4019c9930067000c019c04f00672654019c00700672684019c51300671004019c01100670224019c03f00670aa4019c583006718ec019c0c3006705b4019c301006714b4019c4ed006706dc019c6b100670e6c019c537006712c4019c00d00670b5c019c42b006714fc019c51900670874324400f967e003e095800f814e003e2b1800f8e4e003e27f800f8602003e296800f8a56003e297800f836e003e6ae800f8d62003e1a6800f8736003e29b800f9b86003e006800f99c6003e33b800f807a003e15b800f8066003e0b6800f856a003e007805383a2014e2b9805380f2014e0dd80538dfe014e31580538462022a019c42d0067107c022401183e200464c98011833600465e38011809e00464ca8011800600460038011934200462008011980200460f180118a2600461548011876e004601880119a3a00462578011999a00466218011931600465a080118cd6004629780118c7600460618011825600466e180119aba00460b680118ac6004618080118e4e004627f8011802200ce3508033873600ce29b8033976a00ce0068033814e00ce2168033883e00ce671804480232654008c0030023001c008c49f00230aa4008c0c50023013c008c0c100232684008c5130023262c008c63b0023030c008c03300233334008c1f10023264c008c4af0023310c008c19b00232f1c008c40100233004008c1e300232d04008c12b0023158c008c727002313fc008c5e70023095c008c52d002314ac008c199002305b4008c4ed00230ce4008c301002314bc008cd5d002319ac008cdc30023160c008c3e30023043c008c03f002334cc008c03100233474008c0530023262c008c63b0023030c008c5130023179c008c583002300fc008c2a9002307c4008c9930023066c008c0bd0023004402cc51b00b30a0402cc71300b30a6402cc60f00b3083402cc1fd00b30ca402cc07d00b30164033c98b00cf0f8c033c88500cf222c033c1af00cf09ec033c05500cf024c033c10b0be1016607782ca80a72ed4029c0a700a70244029c11100a70b74029c28100a70a64029c5fb00a715e4029c20d00a72cac029c1fd00a70a44029c32900a70214029c06500a7087c029c5a300a705a4029c08100a704ec029c6ab00a706ec029c18500a70874029c0dd064101166d780459bb20092019c1f10067264c019c7a30023262c008c3e30023025c008c1f10023264c008c1b1002306cc008c5c3002303ec008c0590023019c2ec40078006001e4ca80078552001e1db80078182001e01880079a3a001e027800783e2001e4c98007895e001e66680078336001e5e380079886001e4cd80079b5a001e4ae8007861a001e00380119316004659f80118256004602e80119342004618080118a5e) (ReplayFast.packedGroup 6 0x338c00bcdc3002f300400bcd5d002f06ec00bc573002f01e400bc071002f137400bc6ff011500460f88011932600460018011800e004601080119316004638b8011932200463038011932a00464cf80118552004601f8011932e004632f80118ce600462e880118606004618280118602003e0f8800f9326003e05e800f8a56003e1e5800f894e003e01f800f8f46003e386800f86b6003e2a3800f8a4e003e036800f8266003e03d800f81c2003e08f800f80ae003e244822c800f0c04003c1f1000f264c003c003000f2644003c19b000f02f4003c99f000f2654003c2a9000f0084003c00f000f14bc003cd5d000f129c003c03f000f0edc003c3b5000f305c003c4af000f3334003cbc7000f310c003c35b000f2cac003c143000f06d4003c473000f1c9c003c4ff000f001c008cd1d0023004400bc99b002f36bc00bc401002f005c017c6b1005f0d34017c537005f370c017c52b005f14b4017c4b1005f3004017c555005f1994017c111005f00bc01ac1f1006b310c01ac003006b264c01ac19b006b2f1c01ac1b5006b11cc01ac727006b333401ac991006b0ed401acc17006b050c01ac555006b199401ac111006b36bc01ac4af006b13fc01acbb5006b107401ac717006b1bc401ac3b3006b171c01acb41006b09fc01ac173006b137401ac681006b019401ac21f006b116c01ac62b006b060401ac4d1092900be699802f805200be16e802f8ab600be26e802f8c5600be045802f8dfe00be2b98ce2802f267c00bc011002f265400bc1f1002f264c00bc19b002f000c00bc991002f00fc00bc4a7002f0aa400bcdaf002f001c00bcd1d002f333400bc4af002f310c00bcbc7002f0d6c00bcb2b002f06d400bc473002f1c9c00bc4ff002f1e8c00bc021002f003c00bc52f002f357400bc10f002f1c3400bc3b5002f305c00bc2f9002f0a1400bc0bb002f2d0400bc19d002f1e2400bc665002f044400bc02f002f34cc00bc2dd002f137400bc52d002f300400bc0c9002f1a0400bc065002f087c00bcd3b002f0af400bc62b002f060400bcd47002f352400bc019002d00be3c4802f932200be346802f8f4600be386802f905a00be004802f858a00be01b802f8e4600be390802f825e00be0f782ca8023001c008cd1d00233334008c1f10023264c008c4af0023310c008c0030023066c008cbc700232644008c35b00232cac008c1b5002311cc008c727002313fc008c0bd00232ed4008c41d0023050c008c70d00230a5c008c99f00232654008c2a900230084008c00f002314bc008cd5d002318ec008c10f0023129c008c03f00230edc008c3b50023305c008c30d00230044017cd33005f00bc01ac6b1006b00d4023c095018d00d66e180358a5600d62968035944200d62f78035846600d6258803599c600d633b8035807a00d616e8035805200d604080358dfe00d62b980358cca00d60ce80358dea00d617680358c0e00d623f803584de00d629e8398805f07c4017c993005f066c017c003005f2654017c991005f00fc017c021005f003c017c007005f0044017cd33005f1c34017c297005f0a8c017c0ef005f0c34017cd1d005f3334017c4af005f310c017cbc7005f0d6c017cb2b005f06d4017c473005f1c9c017c4ff005f1e8c017c99f005f0aa4017c52f005f3574017c10f005f0ed4017cc17005f0bbc017c2f9005f0a14017c155005f0a04017c0bb005f0674017c789005f177c017c665005f0004017c0e5005f338c017c195005f15cc017c111005f11e4017c2d9005f0124017c017005f0204017cdc3005f12ec017c40d03fd00a60238728802f02ac00bc17d002f250c0974011932600461518011932200463868011852e00463468011933e004615480118f46004637880118b9a0046162801182c2004629e80118fce004600880178d62005e51080178bde005e119801789761122008c9910023264c008c70d00230a5c008c2a300231734008c16100231f3c008c7a300231a34008c2c500231d54008c53d00230024008c0ef00232574008c2ef00230a14008c1550023052c008c46700231e240f74007999a001e0f880079326001e25780079886001e00180078336001e5e380079322001e1ad80079656001e0da800788e6001e393800789fe001e05e8007976a001e20e8007933e001e4ca80078552001e0108007801e001e29780079aba001e0878007894e001e01f8007876e001e3868007876a001e60b80078796001e2b780078446001e01480078ba2001e0278007800e00466d68011861a00464ae8011869200463b78011853200463038011980200466718011877a00466a38011820e00465a080118cee004600b801182e600460df80118ae600463408011829200460f2801185b20046110801189ba00461a380118456004631580118b7a00ba007c995001f267c007c52f001f3574007c003001f0084007c2a9001f00fc007c997001f347c007c3cb001f15bc007c223001f266c007c30d001f003c008c30100233334008c1f10023264c008c4af0023310c008c0030023066c008cbc700230084008c71700232d04008c05d002311cc008c727002313fc008c99100231bc4008c5c700232654008c99f00230aa4008c99700230f2c008c0bd0023088c008c99b00231744008c255002336b4008c03f002315bc008cd1f0023)))) (q (q (ReplayFast.packedGroup 6 0x14016c111005b09fc016c4dd0049009e4c5802784e2009e11980279322009e04b802783e2009e4c98027804e00b602a802d809600b616f802d83ea00b60b4802d8a7e00b6104802d83e61922013c98b004f025c013c3e3004f03ec013c103004f0a6404f40259b5e0096666802599c600962b980258dfe009608c8025800e00960c080258d1e00962688025859a009624a8025841e00963408025803a009624e80258536006e00d80258ace08ba010c00f00430004010c99f00432654010c9910043262c010c52b004314b4010ca21004313a4010c01300433474010c9970043285c010cd5d00433334010c1f1004312bc010cc430043066c010cbc700432d04010c12b00430bd4010c727004313fc010c0b700431204010c63b0043043c010cc1900430aa4010c3b700432574010c2a100430ccc010c3310043099c010c101004307f4010c14d004304fc010cdc30043338c010c677004300f4010c019004309fc010c021004b003c012c995004b2644012c99f004b0004012c333004b0aa4012ca21004b0cc4012c1fd004b058c012c1f1004b066c012cb41004b04ac012cc19004b310c012c025004f1994013cc010aa900960008025933e00964ca8025932200964c580258a56009629680259442009627480258026009668e8025999a00960f88025895e00966218025833600965e3802596820096095802585ea0096393802589fe00961db8025855200964cb80258602009605b802586660096198802583fa009667180258cee009601e80258c7600961338025801e00960808025827e009600c802584fe00960a680259b8600960b180258542009650b80259aba00960878025983200962b980258006009637f80259a66009608c8025800e009601c802583e200960cd8025932e009668e80259aba009662180258766009604e80258b7a0096595802589a2009616a849480432ed4010c00d0043029c010cc010043098c010c55500430e7c010c00500432cac010c0b5004306b4010c08f0043001c010c495004308c4010c4d1004316f401940199a8e00666a4801980321b22007c001001f267c007c995001f2644007c98b001f14ac007c52d001f2884007c4e9001f004c007cd1d001f265c007ca17001f3574007c301001f3334007c1f1001f12bc007cc43001f066c007cbc7001f2d04007c12b001f0bd4007c727001f13fc007c0b7001f1204007c63b001f043c007c4a7001f00fc007cc19001f0aa4007c3b7001f266c007cdad001f2574007c00f00432ed4010c0a700430084012c30d004b0ccc012c331004b150c012c1fd004b031c012c4b1004b0034012cdc3004b3004012c029004b338c012c263004b1554012c025004f19dc013c39f004f0014013c03d004f2cac013c08f004f09fc013c0b5004f06b4013c62b004f08c4013c495004f134402f4021800200864cf8021932a00864c880218a5600862968016801f266c007c001001f267c007c995001f2644007c98b001f14ac007c52d001f2884007c4e9001f004c007cd1d001f265c007ca17001f3574007cccd001f07c4007c4af001f310c007c19b001f2f1c007cb41001f04ac007c2f5001f1c9c007c4ff001f02dc007c481001f129c007c2a9001f0edc007c0bf001f0084007c333001f0cc4007c1fd001f338c007c677001f003c013c573004f072c013c539004f2cac013c8ab004f0bec013c1db004f03ec013c2df0421003e6d6800f9336003e37f800f85b2003e08c800f89ba003e315800e8043005c4cf40138c76004e2538013807e004e1548013865a004e1e580138656004e2e8801384b2004e33980138a86004e19e8013866e004e1818013860a004e0588013826a0c4a001c1110005003e186800f933e003e6d6800f801e004e0f880139326004e15180138f0a004e18080138a9a004e4c580139442004e35080138976004e009802180a2008623e80218bbe00860268021841600860a68021923a0c72007c2c7001d005e4c5801787c6005e1988017933a005e1fe801786c2005e0d38017829a005e13380178ba6026a001c5730007156c001c6ff000718ac001cd3b000500462678011837212da007c20f001f370c01d40078c56001e1978d5c800716f401c40018002000e4d08003933e000e297899880032684000c3010003001c000c98b0003000c000c99100030044000c47f000307c4000c9930003066c000c7a3000302f4000c99f00032654000c2a900030084000cccd000312bc000cc4300032f1c000cb3f00030174000c47300031c9c000c4ff00031c5c000cd3300032ed4000c0a7000304ac000c6070003129c000c03f00030edc000c70d00030ed4000cc1700030d6c000c1b70003151c000c4430003149c000c26f00032cac000c1d1000301b4000c001001f03c4007c665001f005c007c995001f0aa4007c003001f2644007c03f001f197c007c673001f1744007c303001f0c1400740179a3a005e088801785ba005e00b80279a3a009e4c980279316009e30380278f46009e38680278886009e4cf8027894e009e2a3802783a2009e1548027876e009e6668027861a009e67180278ae6009e37f80278a5e009e29580278a5a009e51080279aba009e0dd802788f6009e1a98080802f266c00bcdaf002f009c00bc34d002f00b400bc125002f14ac00bc52d002f) (q (ReplayFast.packedGroup 6 0x1074002c563000b1c9c002c4ff000b0014008c0110027181c009c5270027338c009c56100270e04009c42300890046666801183e200464c98011895e00466218011833600465e38011800600460008011932a00460078011817a00464cf8011894e00461998011866200462a18011807e00460038011980200460f180118802004621f801186b600465958011828600462b180118e4e004627f8011864e004668e80118a5a004629580118a1200462588011805200460a88011932e0046154801185a6004626f801189d200461198011800a0046699801189a600466e18011933a004619780119aba00465da8011876a00461db8011817200463328011822200462ad80118c56004612180118116004637f80118ae6338a002c99d000b07c4002c993000b1c34002c19b000b10fc002c297000b150c002c0bd000b129c002c03f000b1e8c002c2a9000b0004002c375000b0de4002c251000b25a4002c061000b18ec002c50b000b0404002c175000b04e4002c69b000b018c002c00500230584008c18d0023102c008c527002317dc008c7e700230f0c008c6d500230a64008c6070023040c008c145002301541bb4007933e001e00080078666001e19880078a86001e19380079a3a001e4cb8007865e001e6ae80078006001e4ca800783e2001e4c980078336001e0a88007801e001e05e8007894e001e01f80078e1a001e1548007876e001e2578007999a001e5e380079886001e4cd80079b5a001e18080078226001e29580078a5a001e5108007852e001e595800783fa001e0a18007836a001e11980078976001e2588007933a001e6e180078052001e18680078546001e6718007899a001e00280079a66001e269800789ba001e2758007841e001e00e80078536001e1c980078d1e001e31580078ab6001e01e80078cee001e39380079802158a002c99d000b0944002c969000b0584002c53d05c5000e4cf8003932a000e1548003876e000e000800383e2000e4c98003895e000e66680038336000e5e380039886000e4c880039832000e01f8003894e000e0028003801e000e2408003865e000e19380038666000e19880039aba000e4cb80039a3a000e2a180038022000e20080038046000e21f800385a6000e2848003836e000e29580038a5a000e6e180038962000e0b180038d42000e5da8003801a000e0148003834a000e13180039802000e0f18003874e000e393800389fe000e0018007999a001e0f880079326001e25780079886001e0088007932a001e4c88007933e001e20080078002001e19980078662001e2a180078a12001e0b180079832001e0cd8007978e001e2538007807e001e0078007800a001e21f8007836e001e35080079802001e0f18007874e001e393800789fe001e29680078a56001e25880078052001e1938007932e001e2408007801a001e5da80078552001e16980079b86001e26f80078046001e68e8007865e001e6ae8007942a001e3038007876e001e1b580079182001e22380078356001e67180079656001e29080078a3e001e33b80078286001e20e8007807a001e2aa800784fe001e33280078ae6001e37f80078232001e00380138486004e01280138152004e2128013843a004e2cb8013852a004e1048013840a0712001cd330007134c001c01300073334001c1f1000712bc001cc4300072644001c99f0007058c001cc190007066c001cbc70007078c001c3a700071c9c001c4ff00073474001c4d30007265c001c00100071204001c3b700070a84001c95d00070e7c001cce300072cac001c003002f050c1b240139b5e004e26e801399c6004e33b8013807a004e2ad80138c56004e04580138d1e004e37f8013859a004e2b98013841e004e3328013803a004e2aa80138536004e00d81ec8023267c008c00100230ccc008c3310023150c008c32700233474008c99700230cbc008cd5d00232654008c00f00231204008c005002307c4008c9930023181c008c4a7002300fc008c2a900230edc008c4af00233334008c19b00232f1c008cc430023266c008cdad00232574008c301002314ac008c52d00232884008c1b700231614008c1fd00231ab4008c6a1002312ec008c4b100230034008cbb5002300a4008c99d0023370c008c26300230c34008c39f0023338c008cb2b00231334008c14300231074008c2f500231c9c008c677002300f4008c27f00231374008c4eb0023083c008c01d00230a6c008c39300231a3c008c62b00230464008c21700231bfc008c8c100230024008c26900231f9c008c573002306ac008c1c10023147c008c8a900232294008cbd900232f6c008c56700230044009c30900271c04009c0d10027010422a400f942e2662002c99f000b129c002c03f000b3064002c991000b2654002c2a9000b0edc002c001000b07c4002c993000b12bc002cccd000b066c002cbc7000b310c002c98b000b2d04002c63b000b04ac002c2f5000b1c9c002c4ff000b285c002c52b000b14b4002ca21000b13a4002c4e3000b3574002c013000b265c002cd1d000b003c002c0c5000b0084002cdaf000b0ccc002c331000b099c002c017000b0404002c1fd000b04e4002c14d000b04fc002c4b1000b058c002c5e5000b370c002c019000b009c002c6a1000b2ed4002c0a7000b3004002c555000b) (ReplayFast.packedGroup 6 0x267c008c113002314c4008c30100230054008c52f00230014008c7150023071c008c99100232884008c5fb00231e1c008c017002316dc008c8ab002320b4008c2750023033c008c1d900230284008c4330023049c008c6cf0023055c008c15300230064008c0150023002c008c30100232624008c6cf00231f9c008c99f00230aa4008c67300230c24008c82d002322ac008c0050023071c008c9a100232574008c0fd00230dbc008c72f0023004400dc865003713d400dc4f90037115c00dc33b0a490066345899a802f262400bc9a1002f267c00bc113002f14c400bc301002f001400bc1c7002f264400bc0170033347c00ccb29003309e400cc9890033268400cc99f0033044c00cc2a7003314c400ccc4300330c0400cc52f0033001400cc7150033333400cc29f0033059c00cc14300332f1c00cc2f500331c9c00cc4ff0033071c00cc9910033357400cca2100330aa400cc3b70033002c00cc30d0033000c00cc6a1003314dc00cc6af00332ed400cc233003312ec00cc53d0033107400ccdc30033338c00cc6770033006400dc0150037002c00dcbdb0037159c00dc6c50d2500660e080198ae6006600380198d1636b200bc68b1335001e01e80078dfe001a001cd1f00072624001c9a10007267c001c113000714c4001c30100070054001c00500071c54001c1c700072644001c00b00070024001c5fb00071e1c001c019000714f4001c68b00072684001c99f000714c4001cc4300072ca4001c1670007050c001c9890007044c001cbc700070bd4001c72700073334001cce3000719dc001c17100070c04001c5db0007262c001c47d000706c4001c00b00070c34001c27900070a9c001c29f000713fc001c0050007071c001c991000714b4001c52b0007006c001c003002f059400bc573002f096400bc225002d006e0b8801b8602006e4d0801b933e006e298801b8bb6006e5a0801b9316006e23e801b8362006e005801b861a006e594801b84f2006e4c4801b8226006e153801b9886006e666801b853e006e0b3801b8286006e5e3801b85ea006e393801b89fe006e002801b838e006e4c8801b9442006e296801b8a56006e253801b8552006e1f8801b8466006e258801b80360076094801d99c6007633b801d800600762b9801d819600765da801d839600761af801d8b7e007612d801d8236007609a801d84b2089200dc99f003712c400dc3010037268400dc5310037176c00dcb410037262c00dc47d003706c400dc00b00370c3400dcb29003709e400dc9890037044c00dc2a70037310c00dcccd00370a7c00dc1670037050c00dcbc700370bd400dc727003713fc00dc65f0037001400dc1c70037306400dc991003714b400dc52b003714bc00dc4a700370aa400dc015003710cc00dc521003722bc00dc57b0037081c00dcce3003719dc00dc003003715cc00dc0cb0037199400dcbb50037057400dc0a50037045c00dc5710037046c00dc6cd00371b0c00dc183003724cc1444019860200664d08019933e00662988019931200662fd80198f0e006623e80199a3e00660898019800a00660e38019932200663458019860200664d08019933e006629880198bb600664c58019836200660058019861a0066594801984f200664c48019822600661538019988600666668019853e00660b38019828600665e3801985ea0066393801989fe00660028019838e00664c880198a5a006629580198032006e0b2801b82d6006e12c801b844a006e671801b8cee006e00b801b8ae6000a00cc3010033268400cc99f003314c400cc5db00332d0400cc98b003306c400cc00b00330c3400ccb29003309e400cc9890033044c00cc2a70033310c00ccccd00330a7c00cc1670033050c00ccbc700330bd400cc727003313fc00cc0050033071c00cca210033129c00cc2a90033005400cc3f100330b3c00ccce3003319dc00cc003003315cc00ccc010715005e5a080179316005e59480178286005e5e380179886005e4cf80178552005e0658017976a005e0bd80178396005e33980178b7e005e182811a80070edc001c03d000736b4001c99f000714bc001cd5d00071bfc001c1a100070d1c001c62b000500464ae8011801600464c480118a7a004600886ce80072644001c99f000714bc001cd5d00072884001c2a900071374001c2c70007083c001c01d00070a6c001c39300071a3c001cdc3000712ec001c51100070c9c001c3e30007025c001c28300070eec001c003002f05b400bc02b002f0c1c00bc341002f0d141684013802a004e4c480139316004e3d4833e80231f3c07a400f820a003e07c800f802a003e4c4800f86460232006c015001b002c006c989001b2364006c8db001b14f4006c66f001b18040c740078342001e1a38030800b18144c940038a26000e141800387d2000e0a3800380d6193a000c9a10003267c000c001000707c4001c993000712bc001cccd0007066c001cbc70007310c001c99500070edc001c2a90007000c002c70d000b1e8c002c03f000b003c002c481000b02f4002cbb5000b0cbc002c151000b0c9c002c333000b0cc4002cd5d000b265c002cd1d000b150c002c007000b1004002c43f000b0b4c002c509000b0d6c002c4df000b13a4002cdc3000b08cc002c00d000b3004002cb2b000b078c002c143000b))) (q (q (ReplayFast.packedGroup 4 0x1e4cf80079342001e51080078602001e29780078a62001e00e80078d42001e00d8002800b2ed4002c00b000b2624002c787000b17ec002c011000b267c002c9a1000b2884002c301000b0054002c52f000b005c002c531000b059c002c005000f0074003c30d000f2ca4003c143000f09e4003cc43000f044c003c1a3000f2f1c003c1b5000f16ac003c727000f3334003c4ff000f071c003c991000f0024003c013000f3574003c2a9000f0edc003cd1f000f000c003c537000f294c003c6af000f1514003c233000f0034003c7e7000f338c003c677000f001c007c015001f002c007c989001f1914007c46f001f2304007c00f003f1b4c00fc6c7003f07e415840079682001e06580078ae6001e003801f8d1636b200dc989003717ec00dc0150037005c00dc01b003f21ec00fc82d003f020c00fc23f003f1cbc00fc1530d9d00764d0801d933e00764cd801d893e0076130801d89ea007603780f28037033400dc0d50a81006643d801991560066416801984ea0066397801988660066093801e802f20ec11b401193420046008801781fe005e4c480178602005e4cb80178bf6005e45580178b6e005e13a8017802a005e4168017933e005e29780178356005e2198017824e005e367801782a6005e433843c80232624008c9a10023) (ReplayFast.packedGroup 2 0xc54002c043000b0ce4002c263000b266c002c4010739000e4c480038bf6000e00880038f0e000e18080039342000e4cf80038552000e29880038a5e000e5108003803a000e0018005931200162fd800580320052001c003000b0014003c4bb0a6d00166e18005800a001e4c480078f0e001e2fd80078022)) (q (ReplayFast.packedGroup 1 0xc002c989000b0044002c5b1000b05dc002c9a1000b267c002c2a9000b0054002c997000b21ec002c8ab000b20b4002c275000b10dc002c30b000b) (ReplayFast.packedGroup 0 0x263c000c00100072654001c003000b03fc4c94003800600161d489a08007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000005000000080000000000008000000008020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000005000000080000000000008000000008020000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000005000000080000000000008000000008020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 87, 123, 175, 204, 206, 234, 242] 0x4040000005000000080000000000008000000008020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
