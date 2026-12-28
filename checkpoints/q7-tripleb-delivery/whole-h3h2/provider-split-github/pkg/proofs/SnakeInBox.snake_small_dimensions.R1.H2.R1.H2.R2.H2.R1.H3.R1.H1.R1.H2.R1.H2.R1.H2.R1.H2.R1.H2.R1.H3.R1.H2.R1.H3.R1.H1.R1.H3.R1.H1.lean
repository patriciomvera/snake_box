import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xda19416825)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x2023846f8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xd619431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f42e83d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18628c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc024e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232463889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436831) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11d88a)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1be2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466851)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x19222424809)) (.fork (leaf 0x10e195) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043c871) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x103133) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb8d6a236)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1422744d895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12681c)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb0d5a2b2)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x108a0f) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbdd742e6)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee35c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe5dc4250)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021fc3d877) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x10813d) (leaf 0x20230440841)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbbd702de)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0xf61bc3584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x114a27)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb224a)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466851)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfa1d432855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc638a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c470881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815d) (leaf 0xeddd4254)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8569236)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc8589310)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5b036)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xca18c22825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1288a0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12222408809)) (.fork (leaf 0x16a2744a815) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1722dc1c837)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x11718f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1181df)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba56d236)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d436865) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c336)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4b81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346588d)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043c841) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb6565234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e470881)) (.fork (leaf 0x13e2444788b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xed5d3254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb956b236)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239471865)) (.fork (leaf 0xea1cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10a17b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12689c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1b432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb155b2b4)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x6a054)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c234466891)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbc5712e0)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12581a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x117197) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43685d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d434865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcf597242)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8d3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394568a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x20238460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148860))) (.fork (.fork (leaf 0x10915d) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x284c3a989c50f010d3e43e817a867b063c2c2425b84b62852196c54514390cae50488e70cda1a22173c2ed05ce0592043c0870c6a285a044c47909020224252817c85e7283c0ba850303950b2617982c8864f284c4e38780862b05d42494311943a1d2c182c9a913290c0e380817a86030ebc1d5817c85ff0eb42b3839e85df070c50742e393a6268c4b389e885c328744d089b705b90b7e3eb87db14510b7650e899b15be265a16dc923124a05ea16cc4270a990b5e3468a0885ab10e42b7854085a3228c16842d3826e223c168c8a502fd0b2e3488a0885930bbc0b242bd942615c404b8222856326d44d48548855715c42a042a98a820a9e1ad835902c904de50b888d026e223a152c351069e0592151c329065e05f2150ceaf1d7d07c60f88d0c853b07c4685429b83e2342214cc1f11a0d0a5e0f88d04832b065460f4295832a3072149c19518350a460ca8c18851f065460b417982f23042146c179181d0a2e0bc8c0c850f05e4605428182f230220cdc19b17e509f60cd8bf084f7066c5f7427583362fb2139c19b17d5099e0058be284bb07045c5424b83822e2211fc1c1170d08f60e08b84845f06845b441b383662d62116c1b316ad06de0db8b4a83cb06dc5a4419d967607940ce8b2c8433079459442118a020b3418d4205830618ac43586228407347c1678d2083e334040008d0283df2fd437d8bf683d31e3c3c887930f2a05fc42b885b1451072e0df8a0e8373060c4348881142e069e041807c83472d845b1819f8c66284204ec649013a284a0cdcbe7030a2fa20bccc05180e05de507817702f2284c3818a1883332fd45318bf6832b304c0c48c1483272f4c5e88ba514ba2e9a005c00b179a2eea005c1e9033207045c681bb16fe06e45b781b316be069c0ca819b033e068c0c9800b1d7a3aec577400b80162bf20c9c1931615068e0d18b14833f067c591419b83362cca0cac1951685069e0d38b50833307040dd81a1036606dc5d08ba317222e2c5bd8b7d16e62dac5ac8b4b039606740cc8b2b165a2c9c58d80ed1631072e59d8b37039507a60e081bb03422edc5dc8ba5174e079c5ce8b8b16fa2da45b08a4716c5079e5d38ba5171e29545c841e583ca2c5c0c08b1883cb066458d41cb8d4a282a0e0cb81030e2e0a0ddc1a103722db20d0c1bb038206840ce8199167a2cfc59b8b2b165a2c9c58d80e9163107060db8b4c837706cc5ad41b9837206dc0d38b4e837306cc5ae41b7968a000c5a341b396a6060c5aa41a7832a06845a0419583360654598419b833e066c590419f8346067c58941a38346069c75d8eb915d9069e0058afa8347064c58441a1832a067459741958336065458f419b833e066c588419f833e068475c8eb715d506860058af8833f064c583419d832a066458e419583360654587419b8336067475b8eb515d106760058af68337064c5824199832a2c340cc819b1d663ac4572419b80162bca0ccc193160106560ca81991d6a3acc573419980162bd20cacb030327281457f400b94022bc2004c009153e002a0c8c009153a002a0c7c0091536002a0c6c0091532002a0c5c009151e002a003c00914ea002a002c0051472001a0c4c005146e001a0c3c005146a001a001c0051466001a000c0011462000a0c2c001145e000a0c1c001145a000a0c0c0011456000a0bfca07140628920beca051402288a0bdca03140e28820b2ca01140a287a0b1c00b13f200220b0c9ed001505464b9800a829f245c005414d921e002a0a5c831000d04e64178006826f20b400341359056001a099c827000d04c64038002825f2014001412d9006000a095c801000504a63878006824f1c3400341258e16001a091c709000d04863838006823f1c14003411d8dce000a08dc6e5000504663718002822f1b8400141158dbe000a089c65b000d044632b8006821f1954003410d8ca2001a085c61f000d042630e8006820f186c00341058c32001a081c615000d03f6309800681e7177c00140f18bba000a077c5db000503b62ec800281d3175c00140e7800e175400240e5800e174c00240e3800e174400240df800e173c00240dd800e173400240d5800e172c00240d38006172400040d18006171c00040cf8006171400040cd8006170c00040cb8006170400040bd800616fc00040bb8b6a002205cc5a9001102de2c08008816b147c00440b18a320022057c41d001102b6171800481570b8400240a985be0012053c2dd0009029616d800481470b6400240a185ae001204fc2d30009026e168800481330a8c0004095853a0022049c29b0011023e14b8008811b063c0024089831a001203dc189000901e60c3800480ef060c002407583020012039c151000101c60a7800080df052c000406b81620012034c0af0009019e055800480cb0294002406381460012030c0a10009017e04f800480bb01ec000405b80f2000202cc07300010156038800080a301ac002404f80d20012025c06500090126031800480870184002403980be0012016c05d000900ae02c8004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1ca450646158e462832309c72b141918463928a0c8c1f06444f4460d932e2872305c99b143918264c98a1c8c0f1f0c50a46058ed62842301c99d143918064cc8a1c8bff265450e45438a86287212cc259142917f60c186228bf31b0450545f78d72282a2fac6bb1415178e3e28a148b6f1af450543678f7e285213dc7bb1429002600485b6847f284c3c88366807f00fc2fa8a0c836f09ec11f8bdb17ba064c5058bbb17822eac0db85e1971e19f45c8423f847e2eea258ca150fa612c20d4c1a91419177e17a82f902c9177650c8577143205d40e045db94121f3431882d68bb3283c0b781ca8baf233c56a88d48b5f286c26c84d713c22a1c2d745d5886205922e9c0090b2616da2e8ca1b09b22a1c26b45998b322ce211fc23f17890e2e1c58e828b9f0e2c74041a383462d922a9c55316e90cc66b883311ae5173665487971955172e50887910dea1dca2e4cdc3114e37122e3c8ff1415171647384ab11a220dc0bd412b91a204ac27945c385f60bdc46845c1800a05f22dfcce704ce33922deccb7197232a46558c9d14e632522ddc8b1145116e63c08a128b6b00041a285368b6319e43dd45af85f6233a2d6c2cd093916ae0ba849a8b5301bc0e541c7838e283a2d3c171141d16964d189a11451168e4d489ad142e0ae423c44d189b22a0c26843279426191c193451d8a121372142c5e9108d099e13387ed1415099e50a828514261fc4505424b942a098c12a422f840207fc0b241e78c8e1ae20e0c5110a3906ee0c085e083431bcc3b5419b94261bfc3c88784833321ac433817a832b0eb41d48a2682f335c41a08d7281b7234c56b88ce801706642d1819502f206cc601819b049608bc00581a1037607045f18be503ce099c5c88b8f17a62f445b08b6301b61a14504426796d22df41338b9117a62dcc34a8a0a84cf2e2c5bc8b89173e2ecc5dd8bc8845f08bc5cc826703262eba125c2670326092c5d98bcb00162f922d1cc211855066661f8c3d0b4630b40cc8c2e8b4706cc5ff828d052a09f66108c28836709f42d1823f179606cc1258bb48b472f8411f8bc5177508fe0d98bb1175e079c0dbc19d172906ce0ce822f1735067611f85a30b4a06cc0db8599033916960d18b668b47154c5bb4599941e2cdc02b8b348b1333cc0038cf48b0b34b40028d2e8b0734ec17d8d3c8b0337cc2088df48ab3394c26d8e5487170e2c73f85591cf90e2e1c58a1c8aff3a7c0c88ea084bb3a9c0048ea8849708bc5cf825d0aa606ec5bd422f849615fc0d1822e8aff154c5bc41a396c228445b181a3010e2822111c223142515ee21280888ad328444d386f90ed515860b681cd038d0dbe50e836f069e264a2a9cb71013a2dca2a3cbd117a61b7436b817e838720dc47385e7108d06fe50e899b133a21f41b74077941e06fc03b81c28a8b061c0be453f91ce17c441a88468a7b28744d3873f133514de16382f5055914c63b88a10897738dc25d8e388a571da45084529812205f2293cdc31b8a0ec445a8a168a4728744c98ad9133508ae1158a128a3f151c50e451d859a124a28dca0d09e206aa28cc7271419145e363817e8a2b1a3c504450f894a129c0be44ff817e030c0b244fd888a110c0b244f790aa217c0bf42fb85f6286a279c88d142d13be2ab842d0a9913b671b894f1c7113ae45988b702fd138646b8abb11b1136e2758a1a899b05741af44cb85f6135a260ca1b09b22a1426944b994320b142528497893a299c24b43c5868e0f1211dcca9047632aa25ac7330e6e28a204fca0f07da14241c9831b037e027c259c07702f90d3e43f834e8963285438987590f7912be41a817a895721f425544ad9d0a15f4743412d825a12ae41a88d08923199c43f88d0871739f473f838b1356285a246ca150fce1d4c3e044898fa61ef2098ca650389009e32f89df04921f02012ca0f004e0094098804b07da286a242cc5b18e104c6013804b004a04c2241ca1b087211f6280841688ef224450b43cd884e0f32210ca1b08720f0e28184168263283c53d83c3143504b60968131108d0df64dc837c84ab095450a441f8982289a20eca0f0392299c177441b8de21baa20cca1b09a22a4c26a43c9943614041e4441789a2286a20ace67031a39a2209ca6d04a9103e216854a8763370c1d88dc4881738dc71c895712b205fa204c17f102e224204ec09d141510166ca8daa880737fc0c58e0087bb3a241ee43ff887215021feca8b0a910fee3c58a1287e710b42a143ef942a19b44ed87c087db142418f412182423a4a1eec1211d210e5e1cb8a1687ab25244a38a2887a3198434543cf937e26dc51443cd8aae152a1e5c7910f150f2621284d0824b283439381250e49047e08f8a0c878f197431143c58aae15121e1c50906410e9e33689db11a90e661c98a1a872f0ddc53c83788727283c28482ee871f06341c743919c6e12a471c438f89be128427b8520871739f42af8e7e82433a340c78e8e823f047c090872287131d6c3ac817a87070b6c4c943818e0228621bfc7bf15a21f121bec9c114510dbe3ab875502f50d961b28a0886db199c344436b8b2e0d6450a41c98392283a1b3ca130f162b3c3c141118222049c0bf43658d122acc343435f88fa29e423f4231995208c4655435994121f4c195425784ae2852169c2d3142d094e1298a1486af126453f849a86a3) (ReplayFast.packedGroup 6 0x8ae5098229149e08aa098ca0f02620bba3b8c55f0bfd175621785d48edf28644e28a128edb285c39b872d010a0e5a1e6c3cd14391dae0ae81ae8ed328742b885410ec307f40fd81648ebf0acc156473b8fc61f243104737839a0744180473384c609c4310444182de108a21fc441087e0592396c1cd03a205f224bc49714311cae506803b03a206b2394c6730bf90fe61fc88f3142d1c9e48f892102f51c966e78dd1076236dc391cd991b45159650b88e109e50b8e50c84a30aca12720c8c8e503221f6c171472189ce0bac26b471d941204fc38dc08501fd1c5e70c8e2a8533383c6f582988e23367c6dc46b99b3e36ca353cd771b191a961018d608d4735346b045899a9a359a2c1c5890b051a866578cc48d3732bc6654695882a3262348cc8319311a3e6418c9e851f0a3c638427384e63132346cc3318991a2e1398c468b7f30cc6234585852e1a9c6e44297850e1a946da4287850e1a8c6d04287845a1a846c7422d845a16fc6bc422d840616146b14203840608b414382971a2d080e1018d4e845b16ec116869b19b916ee2bf8695198d15fe2ac86911961156620a868f1935105620a868d19091056147868b18e50a3e14085bb18b90a06139828f1891069e0c18013054a069a139c28104e630d203ec183017e020c0fa807c878f21ec31381830e9a190c1e3419d833a1ae20f2c19d178207942bf8bd885030674140855917850e2e20a838a8d6b105435a46af8d5e1ad2387ce351c891c367198e448e1738d472147099c66390a383ce151c491c1670a8e228e07378c14e46f19b823752375cdbf1ba91ba66e08dd28dcf36fc6e946e59b2a36b2371cd6d1b051b866b78d848dbf0a4c6ac41f199a207c236eccd303e11b0e6538cba8d83329465d46bf994e32f235ecc79191d002e0058c688d77002c63346b997820a020cec6b9033a2e5a35ccb931759097674b825c852b3a5412e428d9d2e3a6a13ece951d3506ce0d98c50843306cc627400b8366002c62941b7843230da0d9c6b904fa0a5414681b70366300235cc21918751ade10c8c3884bb3a6412e41219d1604821c5ce7b07151ad673c838a8b9f39dc2e746b19cea173a20ace5108291abe72784148b3339342cc45819c9616622a9ce490aa50a766f8829c853737bc14d44039bda100c2c08df88807100c70246a79b621a966ce86a39b161a866ba85bf9abe16161018d4a8527347414942919a360a42145cd190515160e68a828684070a5c2c185851a26080c69145858b0a34c22c1c5831a7d07c667181f084eb338413a423d99be08f22c4ccdb04590a5e34d82970b1233642df8ce88b13162467b469b99861a566568691992e1a3e640868d98de1a2e62c85bb988a0a3e1398c3085032f5c0f242738afe16ec147828117f22f5413945bb9842308a2bfcbbf0ab32e4c5d441a3964e068a150cb2503450976150825d0afe3a9212ec25d1d590a8615085590afe3a8a2acc25d1d55105620a8e650ab2396a20ac4151cdd16662cc8e630ab239622ccc4151cd9154e2a98e610ab2395a2a9c4151cd50a7614e85811bf90a762018e0885370a6c2c08dfa8537100c7034299853216046fb42998806380a149c2930532080c69542998b0a34e2149c5831a8d0a461488293040634a2149c5851a6d0a462c18d4485170a2c14882031a4d0a462c28d348517160c6a14287850e0a2c1018d248517161469942878b0635020f8c1f1050e16fc67842878b1233fa13ac29d04ea16fc67742758b1233f211ec29b047a16fc676423d8b1233ea116c299045a16fc675422d8b1233e210cc219052606dc5fe828a8433308461341e583ca0a44143827517f507966108c24834708f42a981a3045a079410c85988b5b39742858e5e804f099c01342a9943a15b41544153830a05bc0a945279b86371429385ba8a6f28642b685ac8003000429b4689830a10ac0ac81528b4728544ed85b08a97269c2d1440f943a155c20743c5943a0d1c2ab83c514e2152a343c3c51439106e0c2841a8d0b060c04b807c899b129c26646838306020c1a4807c8ce306140b8815286bb060c1e342ab943a0d74155466f943a269c48f899485ab0b5450e44d189a2286a102c3a114fe0e8a034c67f0e8a0812030c06100d20e7a332ca090d162aa4165465b91a22ae446c465994221dcc555877086ff0dfc50a40b3830e02ca2a4c549143915062a08a1c8caf152c50e44938926286232ac7891425194e3c28a128ca31dbc508464f8eda2842326c7731421192e3c38a128c931e0c509463f800e1ffa31dc72d14190dce1b98a168c7300044054637928628620c7c18f13a118d64a08a188c67251450c45b3832216ca07fc0ff141118a63448a088c4b1a1c50446238d162822310c7c11429187e3de8a14855b0004156461d911e285a211c18502a50dc61b88a1686eb0dd450b437786ee285a1bdc37b142d062e0c5842286f30de450b461b83121c42290c18300f903e607c8a0881f703ec504410182022822017c181005d07160e28a0e85cb00141724495892a286224ec49d1431126e24d8a188933126450c418d831a14820d8c1b1141906ae0d58a0c80db000c03641ad835a28320d7c1af1419136626c8a1a89a7134c50d44d789ae286a26ac4d5143518660c286ea844b08945094227844e284a14fc007053d08a61148a128c2f))) (q (q (ReplayFast.packedGroup 6 0x160a101c1ef0ffa068c1018d6685171ff4145457f83de068c2bf8cca85231ff414846df8ffa1b7a10cc1ef043125b60f781b684e7068c0f78272836707bc0d9428783461ff40f782871b651a960d181ef0ffa1a9234ac1ef03461a522acc1ef0346156214bc1a30ffa07bc14b422d834607bc3fe822d1b191a2e0d181ef0d1516ee0f781a30b7525ae0d181ef0afe3312147c1ef03460a3a140c1ef03460a020c9c1ef0346064a20ac1ef0346105464f46bd80161af2357c2a10d5d0e2e150838a8d6b0a8435a4599854216622c0c2a10b011c1e2d687068e0b16b4382429b87f20a6a14ec3f91bca0a724b4c5ad1c21259e2d68e128577207415d8a16809306a402481ae90df05d41144365942e05ec437881309e5010650684f5035200f402083648f3716f463e8c868f331e6c3cc817e92bf104447f82cd0735253e5068263035121be437887102f525362818171039522b64d288ac9297285c1a18301072d252650d8509082d230647188c0877b0ed41de8a26810f021c5084945943a1d4c4e386089287285c1f583968d9b2f4c3668bd09283285c6cd83b10c9d1eee50a8753142a12343f38ac50f7524f650a893784fe096249ac7d90c2124ce0d181ef18860a3a496c837124b23844684917943613c426b4915941e09fc489c175038d24461988d651a923542487c5ad07f2385c6ae8d531aca36046c98da71b76373c6ef829b1c26387c4488e1b1c22100c6ed8dcb1b6e368c6c8890d9af635f41988d490d4522461508e3111421c3c35a85810f27048435883dd121d19263248ac70b7106763f3875103391d063a08a108c7b1e4c31e86528d771f2c508400b83de1aec4488c411052243400548918432002a414c881185916b650d8e0b086638320f7cbf517ee16b40f78a108b5b057c50642a18b5a286a0d1c1a3112228242f982a08ffb1ff44148a1687f337a46f383f911ee2822487ce9d04b924360db81b2921719d432085fc9213140426e490794320b3431ac5010925011e4c689850c6900960238025005d07060e08a18920b28742b683cc92070fc41fb8a268ed707343b548fd91d20fac32d48f9941619d432085f891e7220c0a4817c91df0274323839e91d7104447f83a4901b203440f863891bf0fac1f240c98192031c46848d98cea19dc0bd48219042285a466c031005d232e37786109193271c2bc83a48fb7282436385ed0fb6231e55386228d971b243658a288fb71f6c50448c18c6213ca0cfc19f0c620e5a022c025008a00ba1aec64106b922f650487d90be20d9209ac849026a211a45dca0f00a6283c28881750395049e30281270ca11fc650887d90fe122de287835680ff022c03f48b58ac6153c2a648b3942a098c12b48b1943622be27484d2915722ac50948ad92321832455c9c504d51e9e3d3884e91530cdc0be48a789be289a452ca1504fe094a451ce310e1e1ffc450ce3f1c820e447138e2c901f203c31c41e398aa078c62b489d943205b425383569133310c2df433d8ab60cf2317ca110f2618bc0f2464f9b4636dc6e541e59422193c55e8650833b19042dc4193833a064c0f24893810a1cb2448c2a1007e068a447cd511ac903ee62a873118ad018607f80fb00c2010c0be488d81fe010c07d4883942e02141d78396910331540ea8c5690f7370c1e08dc490f328340be872d10cb00dc0d8485f9c3638b2421c27d0529210663f8c86907f0b3c1d244eb9b8613ac6e2483394221bd43eb8530906311dc08784f2905f07cc0fa8164905b17bc2748a0c8bdf17bc4b487f4828b28443c881449057286471483910e1238bc71f87fe9053343c15d8d1087f3379c1fc8de88ffb343c40e8d108947128c3fe4827903624ba412c26904c2289a091c9c70c8e0c9c091864a8f1f1e3c3ca4821902e213c09c84768f4f2a94426426b94261e443d34145942209ac13185310dea283209fcbd317a204fc0a2817c901718640bd47958f2a28a2404cda70a4336ec6e7407f80fe1482403cdcf1bbd201650d82f70f69200e70f88019c5e38fa3ffc6af0b020484358827d07ba0a523fec4a1144d17d607e81090be91fee3c9817e8ff30a2451347f7990e32723fac84915a6212a3f9ca1b0a06105a3f8c6f50c091e0650485ed10921e040848aa70a291fb631385fc8fd317bc424810b0a3116de172817c881317e455785b685a7206c082c847020a213a168ca1705a60b4431784088fb717b436385148f8b286c27484c08f8713a428e47b58f6a286a3e0c5f112ca211a3dfc6430bf91ef650488f10be21ee650486310fb218a23dac509082d157e4da855f142d159650b862f0ac91e0608481050c45084e3c08a12841b083410981ca818b15042b88a128183030406281648f631f2c3d6c79d0f8d08961128a65044d1e9e37f86548ee3155c3b841b1941a06ac53081b08293285c15b83ab06f5051e0a48147144d1e7e13d8ac50c411e7638a871302f51e2e2f481ba885310ac21481648f1305c42114787942e18ac4d985648f0b19e450487cd0d8a18b447382d688371c4c20d4565942e206c2b243cb94261bfc1e5461d923624740bd4113942e18bc32881130c391e0e27384d28f0318f43c9877f87f62b0c325477d8abe155c30041dd8ae215f430441d783ae0774180477b83e6054a3bbc94b129a05fa3bac19f14111dce133827f0c41) (ReplayFast.packedGroup 6 0xe840a9897e939728544f0875b05b628643c48a0e9377283c211817702a6284c50a819d141525fe3228a128fa323a447083768eb7285434089e28a17263c4c6897b142a142c340867f05b601bc483450b942a283c28588e911c20ddc043815a8a1723442558509099626c4236888882b728440ac815b141a1f2c302449b8b2e285424d86791415126e24d8a09030a1654285834f02aa165c50a89e10a4a14e44e5849b141206142ca850b069e165c50a89e10a4a14d429d875b0fa226b450847d182b228323adc75b142a1f4c4dd8a0a8eb7061450a875b141a28544bf89750fa2269c50847d189d211fc053817d00921f441f78267141e1cb4411475b93ce1d6c2e249e78846267c3b78a0e939727c447188d111aa28244718a1513ce27cc4e58a1493e7265c2ed8a1093e328540c2834f14120dec1ba88e9010e234446a89e705ae265c4e5c8350711265e1f7869f1415260e1d08a7b073d208e02683928937142c0aa85950b2e28544f085250a6a14b429c849b132e260c4e58a11142a1d1c0c2834f02ae056450687cb0df61e7c13388230c0a285c04382b706ee05f447489e511a1272e24d850b030a0d3c2cb8a1513c214d429d8a15139628644ee8a1302a6283a4f2c2fb13d926fe0d780490965260e0c2850b069e05542cb8a1513c2149429a853b0a7222244c185390a4a0554444850b0b2a165c50a89e1142a238425583891361260e4c18a109113285c1bd8a4506e9208e5078a150e8e1bec3e58185069e01bc302862b02f620d446888890c72208c0e04997830a1654285834f0b2e28544f084110bad260e4f284228937165428581550b2e28544f085250a6a14b429d853912fe126c4d48a1092ef029c0be40a381460ce40be483f856e05f224dc185069e285c2eb8411107e175c2088835095623a41bd82bb0c72283c4118a190b4e140c4e58461093520fe0bd883f148a23a41ba88d105f6284450a89a7056e18cc3cf8267141e14244f6899702f920fe50b8a1506ee0dec0438a110bfa269c04e83a1056e19143198a130f3e099c507816f0445208e411883e8c672834274815906be108c03c817d006e06b43968a0e8a1705540c285950b2e28544f085250a6a14ec29c80bd137e25fc4be89770a1626fc4d48a108a17285c41b85c511a22824474837b1422269c4f18a0d02b20adc274842306be05dc4f480790c6605f4285803700921f444c14489942a1e7424449bf82aa165c50a89e10a6a14b429d853914221d1c4f18a0d02b226fc50a49e3819a02f44f18a14937f108c0bb89bf10ea26144f48637059e0e7c505809d141e054c50989eb8fce16e24f4c171141d26fe211899f0ede283a4dec8e911a105562cb8a1502aa1d1c508415593d226fc4de859502aa285c43481850b2e28544f085250a6a14ec496817b13d627c40a98a0e93e3284c3dd8a0a93df099c20889ed941e0134284831f00a20e4a4f5ca0d142213ce50b88e110d226a427949e9937e26f40aa8a170b2e28544f089b093cf1f3450849b1942a26c40ac8a110c56278c50647d18fa228423bac7cd0c6218a2043c0870ee9207650b88e1141a21a40c289a9125a05ec279c7870c5613cc274881d08f1272650684f11391279650a89df0ede283a4f1c7cb0f3a187a4efc7471352267a4eec753138a267a4e8c003077605f24e5c5a70845272601e81a8937f20d44de859502aa285c4348597142a278447088d0937b165c50a8679141526de0b884929363056c0ac8a0d14221f2c3a389a90c092676001817e82ab05542848a0e898f208c31c4155898e165c50a89e10b0e163c29a853b02aa285433c8a0a82ab05545068997060228544cc899d1362282a4ceca1500de28443a3879f04ce26dc01685a893331f2c5084997942228543a3899d084601ec4db879f0cf2282a0aaca1102aa28543a383ab0cda1f344ba83ef0602283c3968a0b132e1f9c0b78a1282ab05545048a15006e26644c089bd00de26ec50549bd82b2108a0aac1550602267421149bb942a19e44d849b58cda239c468499983d607b40ca4997942a26dc31087cd13322602263c597142a27842c3858f0a6a14ec26384e9141a265c4de89b513761e7c33c8a0a937b137c0ca49bb936e075c50749b784ce071a4dac7471421265e50884e9141a28543e5806f132d26c62468a1302a6283a4d6ca150f961d1c50483590cda239c313861f09561e724d5c8e911c20dca4cec167141d1dbe037815302e21dba4cdc2670ca9266601b8a088ad315a45084997932e283c5058153091a284a4cbca150cf2282a4cac67914150d6650485f106b105560aa8300932724644e1899e9323188413381c8930f00b40e34983941a1884507826703a206b403781c693031f2c3e881aa8ad31d1c2b4497582aa108c0b38a0e92e71a041a747bf8cfa282a09cc84f020a04e40bf47418cea1efa0fcc74103f2284a4b8c9c50c11237e1a180c7080e237a28bc6c50a2d06fe50e89c5037d25be056817c91eb025c34143f3943a155c1f948ed8b42165c2ff4383943a27141c148a383262eea1b8ca1706e22a241b9482b941e05b40e681c48fff23b447a8a2885430a8445141b783de310c5078a0d185e22040db8c4b18bd1c0e150882a8b5b0a843ff43f987f21c0a14cc5ad07f20a622a9c2a10aa5100e1fc84028d6f07bc35b45838ffa)) (q (ReplayFast.packedGroup 6 0x1c1a4b4c9671c410a4e2018dc71bb90a4614887fd0526356a3efc2911aad1f761488d548807100c4b4429b9bc20a6a376c0d70dd9198e3318a0a8cfb19f450542718fba28443ef827114111f7650687dd142119ee33d8a0a813f27b404f461d903e18721c4cad1071118ce2ef81650baa18ca089c11314211d06430862b0e81277e43489de82030404508497592ea286a337ca1d0e8e19ba3b7c0710edd1dae3b58a0c8c7b18f450941238246284a062c747143a1d2439c80c48e771cec50a4a318e8a18ac39447218e42286a3c1c74714210bc650d82f10f0516ae50c856f0b55069e00681a682ab13140aa4789885e0d1415980008ebf1d7c50a443d887a1e221aac1f501ae0d54342419d833a284a517c5070512174a3cfc79f142928b63a186ef0e261862346c6b70d191c6e38d8a0891db23b450d4a2b8c0228962d08a1a8c9319245094a239386180a510c7c51419287e4d48600940f271c300443b887610f40b24a058e8e17fa501ca1d0b2e150a4efc9db13bd2806377860493ff10e450c48ad943a218c4e188ac93fb139c26949fb9bbe0a6a4fcc053005d1bb606c816482031bb43c8864c81f3040452980f8886b10d421b81648a572844295860487f30fe438249f789da28624fac33b067e289a02bc057141d27ce6e589ef92d2376c20149e98fa620424f2c8e10b85278e62a84b518ad08961128a129377282416b8aa10a29077e0ef829e93631f9c3e349ad8042007c09f8a090d9a282a4c4c98f11a2238c4c4499d8fce282a408c367159a187a403cdbb100e0a6a31cc3910816286219fcd71067e35ca30ec61d102218e207ec0fd02fd0cee6b9833b1ae1266619d833f144d263e436898e932f036c4c7c347142d20ee41d8d7293130d1c50b4987936a12be41b84ae92ff28742a18a8d0a9125f64938a0e8b37166c4f08a148abf157c50847bf8f7e2e4445146458cce189c39e86448a572b1c295497b894604f40a1850e92ef26244c6865a815302a40be49639426324c2e68c9d196524d650685f11269255e3298aad0ca9200e6ef86b1053616044b38802861b35c46b98179061a0cdc0be8301011608122b0c561141d23064d488c08477230450b4231847608c4513494794221e440f2492590e621dc0bd464590ee19142fe491f8cf21bea453c4e5114d16f665c85bd1926327240ec8e110d224b43ccc4ab02f51e561a3857109dd1d7e12c8a5304a51bee43a88ff0bad0c861908a7b063d18ce16383450ebd169e50487d90a1514d643489248a17282447385f10c4511fe434841f91c623421eace371c7212ec20f42cf99521e6465541ed941a098c0d5404f8096013c07c41eb8a1623520b0c1eb03da289a0afc15f0df628320aac4a9098628640be89571339029e6e78e3f1bbe38bc14d804992ce387a023c5a702aa165c50a89e10a4a14e44c3891f008e01bc50a897702ae26c40ac89cb141a283c0be879f04ce01344934047923e261c29a85250b2a165c50a89e10b4e25dc024853b08fe261c02481550b2a165c50a89e10a6a14b429d8539014e284450a89770846011c21189e91432251c0bb898510ea285446e88e514161cec5078153142613cc2dc86530fde1e52023c185069e27a450c8177106e21d44be8a1511a610441d282cf008e058450588fb0e76183c1ea447f88fe28544cc8a150c3e1e7450789bb0ede108a23fca0d09d211fc2618633103a2842493c5090395183e3e789630c1d13ce04e8982814f165c05385350a7613cc4d38a1089e728544f084f314321e2450744f3942a27745098153141d029e48f89870a7214b429a85250b2a165c50a89e102aa169c4bb853b131a175c208892705f625ec4cb85390a7614b429a85250b2e165450a89e102aa169c4bb8987123e26342eb8411124e0bec0c2883702f625ec4bf8a0d09d211e423f80a7142218cc279497b942a01bc4bd8919120d25ee0ab89b11396285c319817d13da099c3cf4927930e16542cb8a1513c226344bd85390a4a05544bb88d111c21f44043815b142e14e429a852502aa169c024853b124e272c4c749979232278c50c491f930e14e429685350a4a16542cb8a1513c205542d389770a7621f441a84ab0bae23843e88a171112021c15d899712f6247c4e5815b131d265e31c8a0b059e23aa4c7c97f0c65261e2cb8a150cf2282a4bbc74714210e2625588d1106e0e222d3c5950b2e28544f085350a76169a3eaca7706ed169e3ea8a15141219b42d38a0f02a6284c2468a0a92eb142439045a78f9a2842285c8d10822279224dca0f0a06261c4a640498b2a165c50a89e10a4a14d429d849b009214e429d852d0a6a14942cb8595142a27840aa849b0a1625fc50684e90846283450785a702ce286448c847f08f2029c0be872d006e06b2024c0490fab056450889ad1419012650a8a090cda263c4c689ef136a175c17d89970faa1f4c50684e908fe11e4024897512ed265e50488e7142a19b44cb8a0f0c4614242f884d713e313a450649ef884624642d38a1893cf1a0433f817a93c71e2450749cb942e0adc444497f931e26340aa85950b2e149429a852d0a7614e45088a1513c225fc50a89e10eb6272c0438a150cfe18ac2eb879f142e22241bb8a0f056e23a421188d102ce0bec4f7817c93970b6c50c8789141d25fe4e5867f0bfa175c04e8411141e) (ReplayFast.packedGroup 6 0x364a2a7ca1d0a9e158c32b4543943a195c5378542822304dc08847938f221fea24dc159084505a60b48422845b2b9451c85e11aba08b2025c4ad0d6a1e4a021c04b0086062a233c007144d10fe1a38a4087930c0450b40c7818e030c05f843f11d20f22214cae50bc21a2c2428829051d0f262148a0b049a094433d8a1b0b6a2bdc2748a0d0792140417d8aed13b612ac574849b0b86285c43f8a6314221e743c5874708cd126e20c82fb14bd119e35987b0887f02fc12884670b6a094412680bf0186126c4ed843f1439126e50d867b04a2093406380bf018610a457b824707922bb41668ae9142e021450781710ce2253424d8157061e20fa2daca1b0bbe0f2227ec5730971119e27e80bf018610a4126825108ce16d44ed886915f116d650b82b309fe13042368671141d119e214897f08ce2bda27ec0bf018610a4063824d04a219ec27e82a913b62ba427e80bf018610a450d84ff0b6a285a57ac6910d371a6c11e44fd817e030c214824d04a213f44ed8af5143a25fc2348a9f141d13f605f80c3018e13f257cc2510cf6286c4f283c895db10a450e897f08d22a7c50744fd8852282c12682510cf6286c26083c905f613f45748a0f06e211a421e44fd943a13f42b68aed142d2bde50d84d90a06283a57aca1b09b2140c5074635859a177c0b88634940b28744d38a04887f10fc2b68a0f0a920aa454f8a1b0a0611a426c4af3882223fc1ce4379869621a41bc44fd943a15b41a384fc95e318045708a4095df10340044aed91c214d432d898f0a812bae22e849e95d314d450d82fb08f92a9640d8aa4927f28744348a1e895b12b449f8a191d0a273c74344ad895a284a49fce850af23a1a2decca30b79076649f893b05b9075e0eb81d903291dc62ab8a1d0abe1dc4571860085970b5c55182ca95cf1e5c11c8a12822318140888650888305642204ae598d607e4636479b94263254650879a95b328742ca834d07e521566b888551ae52a5650e8a950a812b4e0248e2e95a328742168a1d0ae21a1a567c30106e91a86350858280fb025c1a4807c959b19ac473883711a52b1e1d18a4f07492b0e24085d501020dd244bc8ff112e17da560cca9046a32aa55fc15d03592af617d87b494af17845058bbb0d9a0a02451c8a30bc317845054a379912327452b41f983f228dc50a4ab991c2066432d4ab58fba35a2557c557085a0fcc53786569557025c1cd4a95952a147a554c7430e8a05ea553ca1b085a165c3e24aa5942e238423b4aa189e213524dbca19087e0b344db4a9f887e19c254eca0d006206a254dc03f007a2132044c17d056e022241fc83f060205f428782e4953308f46598cc8868b0d140b24a91811a05f2547c39b15120e72301c6030c112a2e4a089ee9183230450b447982b211e2543c37300ce0dea0b9c1730d11100e51e840303de1ff40d185851bb908f651e823c8b0728f42c14275947a09d236eca3d0db907c651e81f08d4b28f4352422d947a08b2541c9c70e7e1822301cacb0c052a0633088e711b50e7e2bb8091073d0afe04385fd0e9a2842156c345057e0ab253fc5d509ce1372150ce27143225a471782a10e1e386c2d68e1709da38fa500ca110c622802449ca1504fe094a2aac37b06ee0ad444945518aa215540e9407994320b3429b8079092529f650a859712790d2e1a5886d142d02a620888eb00ca02a253cca1b084a29de27484d68437087c10d81ca94eb05d424f405580aa016c1cd4065874a01941cd4a738ada15e430543e987d20d0c1f24a6989b613a409a8a678be22832531c34f030a18ca52fc8d315be235a52eca1d1352218c3064a5b85ee29662848418860b2874434830494a728744ed88750c11266e32f87cd0f8d210665b85bd0b9a21021c0c5710ada0e04509488784ae104c4cd488590f613ac001850e821f043c4438885027110ce2198a1a927b285449e8a5311491cd662a873518ad295e65a8c7d0d21295647f8a4c94a3236437d41559c6e38e44ac81548eb335c46b9817911510e261c4875913cd293646c817b106e235a31dc63b154a184a0afc15f1421292e50c86350a02292603c849c948f140424f46358c6a28624eec9db13b9247e4ed891e948b1d2c3a6817a89ef35c427b8d728c331c0430c4a41943a07843044a3f8abe155c30546d9941e09fc179423b943a25fc508855f0aae08ea369c6d30db2102a51eccd704e233520d9c1b31886312a51ccd891b0e0d2c4368a1682ab38dc0aa8e3890171c9c4054107820e05fa367c6cf0da205fa4dec3eb13791d2639c87470e92284c50e856f069a16541ff4315943215bc18a4a378e9228420e9c1d3039e289a51aca1113521cfc0f244959432070428882cd15221252500ca1113521f643a58a00886b08bc21a8422946730bc3468a0d18be31844408c410b7d104e50a841304ad107e0cc841e92cf284c4e2873f04d61fec32a46b99b9637342e48daf0d7107861a58869142d07660ec81e10601232e43a88ff119d201620888ff06020812361ca1b0b3a201235fc6c30d7e32a46558ca1192a29cc64944fd8b2e13f42a0485d86960d0c2eb470791c221a446d410d8c460434314437f86fe0d9c2cd8a1c8e0b35c442e8d72805f23345068181005e05ec01f88ca853b0a74383428b853a1c1211ec23d0515086610c8c62836706cc632470792ce)))) (q (q (ReplayFast.packedGroup 6 0x2d2217eca1d0e7e297212ec2fd085e134a090c12104b92d862848a0e956332745558c8690cb07e43a385408d372ac4508417383f605ca2a2c0591305058650683bb02c2219211ec69b0a8a08f2418c831027211da5afcdcb05352d763ef8d68901335fc4044189831213da558c6310f9a049a1fdcab107f52d6e04e83a296b31ce43c9865896af1a3c2bf42d583f60b5214ac1fd05a909f613e82948e7b15c439e4b5592c62c6a367cbd30d9e2f425a9c5e702f51dd650488f10bce1dd20d0ca110e861f340d04b51832616fa5a1cd69162335fc41f4af186a62bc249bc9371429051e5e9814717a12c2639c899a95e315b42a04ac39a9226da54fc91913b929be6de8dce936f16245748d5d0d451fee4b48e2f072238fc3878b108aab285c1fa85548dbb004c00789b6886b005c00984348c3b07fc0098a9e81a30334068861c85231b7414841f183e20a4236fc6dd0dbd0a360f886de82430484146427d824209f2372c7fb0dc9273e3fd8da8907f1fec6d34219843229ba0d9c1b314dd09d666782748afb318441f45798af228644e7857d14252abe5618a1686cb0d9450447f1826e1fc2054c8ff01510a961528a1c84bf2b2c12f4897912e282a2d8c5b1142917ae2f58a08947328e45044a6995e2287252dcaaf143925362738a68923b296c50d476f8866168426c474f96862852315c86b0c5510de21b8b0886bb189c1ae42af85962822156c2af05590d5e1ab8a1880e701cc3b74703929a283a20dc74f123a1c0420d46b18e0625022c1c6b10b052d3e38089ea8d5b2f4c5e886ad027d28f651e8e3893d7284c32389ea96172c2c71b495392a638e2580ccbf16352b9639c87c69477088c0318228946f32cc34d457f960228da11ec57f04791dd63ba8a08854b155c152854292d7199c335817a927703cc0bd49398aae25fa400c70910011216242868e8d6331f44b545538b02154c35843dd8092386c7178e2d1c7e38ec2c083dc90131fec40489fa88cf24ec49c8648835f2b942338526835b06bc51d81ac836f06dc41f4a33946620fa574cd7d15d12d0e32f87e716852bb60248aec967b35445a44b018a8a32ca530ca11026e097c0938b008c9f283413184b910f10a666e78d6513f635ec14e864f0531173e5e98bd1167a04fa1eec38b0aa604842e7828d07ba097223dc48114c211ea518c64114612ab6109826b02fd2a56556819a93a328741a98a94831306243ac45458b9a3252261ce371c72102c26284c30a891ab600286ce80d31ab40344235995232ac11a89d08c9f2ba432789ee969b32a465582cf047208d42e04b139c5e22443878e1b1c2e13b458945b18fce16c2136c1cf04d92d2e4b48e2e8207040c3144b3b985e28345078c4311022cea125ca1509fe092a5a4cd65168126461388990968f074c0d843b79b8637141db83bf144d05060a0897a968b333413a4b438e721f343104aab98be20fa39ec35b155518ae315873c968335ec5744b3f943a26a43a685fe967b06243674b3b8b7e121259cc06300d6260a1edc41107b6138259bc8e10cb52cd601f803d108d2cce6d18db68e7b1cf448541619b8637141dd83bf076e0582194c32905c92c2e5858e388c371e4430d4b3187f227ec58645479afe1b9c3fd83f91b4e1c246dd8546965f12146444b2d81220892595ca0b17761b3420a4b29890a1a42593c343164b0c041d24b239ae235cc382885914512c866a98d64963f36dc58ecd7b15d2368a19bcd71066e35ca486c90d15d1200e6e7880307b9151e05385ac8a5300142a343a5874a0e8416085289637332411e4b1982fa0a8c1724b17811605f258ac3a500ca25ba163c2c707352c4e71f8b118b02012a587ca1d148a0c122ddc5bb0b052c363848049100320042d64b0b898613140be47039b4a36dc35c87031b9509b613681aa961307ec22041df83be185a2f0c5e102c91a9e3e58a108d4b1a9411686a7160f0cc46a44b058d461a9a581c82102fd2b9e6548ae719551fc650887d90fe22c06089817e903f049428b45eb8bd61b1c332480f903e203a57fc27f14252bf6133875e95f71984505410382060b5a0d0c631136606824e8cae702f91ac61c585cf0d610eee43d817d1b860eec6e2490d9aba354c6b2890c89d7370c6e2887b13a213aa57cc51705ad26ee0c3817e86cb26ec28a85f30351097e3a5874d06c9096650a825f04ee096257bc159129d2b966e183b71b8928f64a98955145128e633585e70c51210e0bd881304750d7639e835c8ffb285412f827904ad1c0e1d88d988d6304841ee88428bc30a9c00045858d620f72256c661080723fc46b42a1895a0a8214cc4ad12d21c0a0f7ca3915ca178420141a3947217845728a3d05321ff40d181ef0b0a3762448c4ad1121243e2568a39121d24ce57285e112652bb625687028b5b12b42d646a794721a9a101cae50bc228f4101457f8bc22b942bf46e594721b92202ca39080909ce2f08272850f28e42f08ae5147a0a1a352c5e115ca1a9234ac5e115ca1a522acc5e115ca156214bca3915ca178451e82968d17178434545bb8bc22b942dd496b8bc22b944b5428f8bc22b9414742818bc20a020c9c5e1032512165728484882b2b942f084148d7b2b9435e400b95ca002c63c8c90824312b409043dd895a0f72574ca391b2129be5728c76907f2b9463a47fb9472) (q (ReplayFast.packedGroup 6 0x28243e6874f07de009c4288a130d3e0b5c043837503ae2efc1804bc1941e2a5c4c94bbf82d6071a5deca0f0a1221a450b85a30b62099c50981c701322ee60b583008023166c00885c3152e264c50745e19326283a008c597142a19e45054001952e000400b8011002a17824c9c50914ed0ace4d38992800300041598a16932721d44c94bb7942a1f243f0862095ef07140bb813110a7284c3f3864890a312345098099941e142455f4001800202642cb8a9710a214245074851942a2edc50747f98a122eda000c539000118de3fc8a1c8a87276c50e859b13b6150a0a5ca0d09d22bda099c133029618da0f4c85310a207a2000c4430001019e13882630c51017e033805f07410b9e0b282e713f11f5650b87d506e9226635b8a0f1886312c44c4841990e1e6c6518840976f053453b8a0c976b1d3c5048a150fce1cfc33c848d0f3e09c45068879176713a43b5457f8b2e28aa20ac8a30d6e312c5558c89082a15fc508426d84da28325d8ce3f0097160402545fd8e8a17f20d7c1af1b85138e27184d4901338fc3ee88091c5d08f62ac823c947b28f471b41ad835a28325d7c433085a18325d6c2b70e592eae50d84250a061362025c6b5009616144f0827c8f0f0c74542832283c7285c435878683b7315462b8a0f03c6076a4b8ca1d0ea625c25d4c34b0686196a529ca1d1386294a5d1c1e1075622225c5c30111112afe0e8804d0261242650683010e6e2afa0c7c5a5031d1fee71487fb14311da62748908829b28440348433085a2e6a034ca11029a2e8c5c5806905ee238417d814d0ed2196c5054b8b943a21a45cb476980d20bdc50887cb05ea0be40a6886d10d2219c435879d0ed221ac433879d029a28443e58ba91406282a3b4ca1314161da433c859706fe2df40658b8a975319e45054ba380d20bdc47082fb029a2e8c32d8a0a90a71e3c42981e8974728443e5814d10ce21ac3ce85dd1426282c4d2c67914051fe62b7832c80d301a450887f908662e6a3fcc069143a28440a687f910d22e5a3fcca0b142226943e58069143a05344348ba3140628c45d487cb0ff12ea6389881c9747177450942c38a1e0b0c24e4ba18f3a2dd25c2ca0911e217c431249a58cf2282a454ca1d134a22a2581c4af150122a639385fe80d301a45054341868222a255cc12502fd01a6034814d157221b41a98a110e861d14572c8e1095e196a55cc069085a053450887cb0e861d1406285950b2e12bc55c8715085a19e41b38a110e861d145c58595018901a60348a0a8c330b6c30c4069829a2b94581859714221f2c3ad8ab70e2606640344b038a121062572c59512392b5e161849e80d3238433c865b0f3e175c03484ae951b099c5c24a038fce2b92418c91914311fe6361848c8e331014373465982d605f232bc861171105364ed8a1d085a05321c0c0fb0e6a05fa183c30706410ac613c87f8829b276c50e89e10a12195c4f08509029a136c26c414d8cb22b5c17582fb13b227540a6818505621c540cc8b9f0702282a32bca130cae0be417a8769054e05bc0fd84d9084611a44bf46578a12105a1c0c8e1142218ac47d8718856314244ed8a1d029a1b7456b82eb11c20bd417c82fb13c21f1450887390f962aec4ec89d502521fa450588e114221ce43e58a1d0fce0e042f1886d068e2a3411782b10c5e2c0a0a6c65915ae0bac47082fb13b227542ef81830cae1c54389879d0e3206644098b9f029a213a32bc9e113b6284456b82f90cae287415382eb11c20bd417d87c50e721f2c55d89d913aa04a43f483811415195e50e82a70a12286429b856d0cae115426c43818ed2238439c87cb143a1f9c10985e302fe08bc50188170a820fcc2af884f0af220c4429885107021e3c32a4ad793c2142420b483195ae20c238cca110e721f2c3ce8813020a211c38c884e973f0bec47084e08cb319644ed8a1c8cb310b417b89e10a12105a083c135020d04a650886f50c2604a432c4b9d82e21c0c04781c4973728743a389db06092e662ba8aee972f28743a38b9593522dca5c9c577059a29d2503ca1d0ea6281a5c8c16500a60bca5c7c59d09b9076e0ed817c943f28743a38a1e971b27bc58f8dca850b20dc1424b59808e177a38cc7190cb22d64429878e886b055c0b38434971712bc06d8ab90d661e2a5c4c8ff0cf2175a0c7c18f14512e1e504863106b12e160bb81ca913322645c1c829155501e650c856d00f11f067238580828712bc3e0406d828601b25c0ca190ada241a56bcad710d60664257828496ff015c2fb4223942615bc0ba822290df284c2b7886e96fb1f2c554861e91331a3444c857c96f3008c5bc41e78fce079a1edc8e1095e0f6a36eca190ada1b725bdc509082d0f766d786b10e4a27bc14d83dc96f302941d2495392a638da197c04d065e0c825bbc40707c92dd63a387cb156d2d5e63e8c8716ae28425b9c60115c617fa55bc61f156e181a5b8c7cd0cda187a5b7ccb304e92d3e50989cd169d2d0e3ee8b42901301246b488088eeb28242f686c70c4519a650486690ee91dfe3bf8a12877f282447883be96db28744ed893e96d7006c5b4c019003a21e25b3cd7f0dc92d9650886950b9a1a82003cb23000e27d25b1c59710d228725a4c42d0f8928e64948846877f28e40cc41af9b8a0efc0d741878eb2061c27b4963990e258a52ecd5d0662) (ReplayFast.packedGroup 6 0x29ae2f887d30d2513be00084ee84ab09c43e682548433086462a81b312da30bc6168a6b18ad188e3118a0e847b08f450844159722283a165c2cb14110a3e14784148c33032c30c45b1851e16c23fcc7f9143504a60948a0c96e32e7450747e98fd2283235dcb7b1435124e35d8492957f276c29a4993957e283a48dc99314350af615e8a0e811b246c0464b698a222e4a5acc50314f129de53b8a1a965b2dd450a4b0985ee2e7a21ac00f0869079e0f38a0a95e32dc450a4aa19542286a14ac29514390b5616a8a1c95db2bc450e425d84ba286a56ec7e716112a965528a1687fb28741fe8540959328743058add0bfd09ee13d8a1480d321fc0344ab7976628322f0c5e114350fee50983fb0ca920464088a1495232adc50a461d801e1872511ca23143929962ca8a1a94ab007400c81da9493008c00f81da940f15dc1ce49df942a1d1c3e68ab68fdb0bdc50d436590fe1fb216bc2d704e20d924eece1715d926364ca877292f715d42b381d2864b0c04563431b8d320aba01cc32500720c6a1b7ca1d138a0dba088c103022125be27384d688fb287450d8b730bfe2864219847c8787287450d8b730bfe286421983c29277071c1b38a9086470c8c521832492172dcc50e48c385f6142420b48c1942a21463ce8b7c909b0004411c42d0f85046608c893a8fa31d1c4d3860a8f1f0134177476988c2057422e8889150e25ba0a0c97b028204ec2874757941a1bbc49a4659884a167417b87688c97182c29e855f0111188e09881c7009a19621b3c1c7005a072a13dc367159209ea2b4c3af06ed14ee20884070bad013e026804f0f0d14e650a89db0e8e1d6c5be452d943a276c43a8a0715c22512263ca1b09ce10b42694493810e15a2108c407042111de4f08a14870b284c3c787390efd0ab66de86f107f21c2435781210b0a1604114ce3f1c5e01244fd81eb8762373a0d3ca490925029606680bd01962952046c815098d01a63ab890a80ab282447387da808f287439f89c505b900060238001141a165c2cd8a150b2a282c33c87bb1426029429c85250a5a14ec54b8a110e8e1e7c5078267011a0894114816b123e01a450b8477034e015447481eb11aa10441d24055942e283c02a8376834f0e140d3408d8b2e28542ca8a0b123e000450685970b362854505867914221d1c3cf8267141e1eec50985870b1e192c50b808d03ae0ab40b5882306010ab65078509038d023650b8001141a165c2cd8a15141619e43a3879f04ce283c31180470f76284c54b87d10412025c28485df0396071c0268053011a0ab40be47d18b2e28542ca8a0b0cf2029429c852d0b360e8420885d6855b0ab40b2464b942a05345074623800228342cb859b142a165450586790f7614e4296853b141e188c0358063123e260a311ca1301220892023c001141a165c2cd8a15141619e43dd852d0a76011c5088a13142a1d1c3cf8a0f04ce05bc51d42c394320b0c0be45b1882a2c6a2aac70907b912ce043808506b1015650a86bb010e19e42eb8359082202140418a110bbe1d1c02a80530c65069e4f6830081c3223418040a58b2e28540008a0d10fa21fc3ce859b14222dd4505409b90d2285c15b8ba280030004508405f936a0bec4c9405180a212ca02ac62104ce027a000ca0f01c200042cb8a150a7214942ca8a970b36017c04d81a710d2285c505867913260bec46988e900aa155450980a5075e2ed22aac377010602145ac41a780be2a5c4c98597142a16542cd82fb119e19e450540558a1214e4296853b0b0e163c1e08a6508ee260c1d781d7008e07142ef8317063201540d34477812e02445ac43c18132142415e8b2506020c644c185d9012e177a18fc7370aa9026e2ca85971416247c50a405f80be23fc505405f8822038400085390a5a14ec2cb8a15152e166c02f898d141619e404d862304e21f2c2748b6b0ed6264c0be89e50b8623a4441405f882203840008597142a14e4292852d0a76166c505867900be188c13887cb1766238450b852d0a72000404d841101c214942c3858f063e021443c405f8822285433c862304e21f2c5d98a150f9609c45b4805e863f238450b88e711d214243e881d7060200dc026804f0356132418f405f8136104415d8a150e8e017c15d8b79074a2c940be8a17078221a44d4847680bf05f450985b114261f9c3e7890108221d1c032805f059a28644e289df142e0c043ea83a1013a214c32581190eba07a44ee88c3109a0d3a04dc0a5013623aa426c0ef1099188e2848a150e8e1884246885104ce284c5bc82bd02fa2ce459642bd839a2efa070c0010576165c50a87470a7214b429d8595152e166c504866d16e21f3450783ef04ce0044070887511ce264c17d88d30822282c3a788510d3e284c31180ef069e06142ef82bd012e2ee41d045e18a120bac48b40e191ce285433685c30bc1004650b88691181000600880e100222ef40088a0f11d2165c00085390a4a161c2c7859b11c20dcc543837b0106011c0eb81651416014c1d5850902622ed45094bbd91ce2822070c8e1142d00465058595002221a450b887f10fa165c50a87470a72149429d85870b1e166c33c8a0f17820bec26488d3178622241d781d7008e2ef42ef879d010606b41b880e1006e057418040e1930206ac24680e111ea284a5e1ca0f0a12285433c8a170e8e))) (q (q (ReplayFast.packedGroup 6 0x28342f88614878328742b783fc83ab07543988a0c874735743ac86e28637234c56d88d08617239c5e642cf8866294c5ef425198fa08f2094c409141500a60148129143a10b450d4129825219ec12880bf01ae282450589db10ea23fc47388d484a300a412880d90baa286a128ca0b025221d44ed8b88825300a4094842d143504a60948a1d0e8e2842126c407164d08ae49d822a848f05dc51640c7941a13d4063419995821704167412984a204a450d8bdd141d059e4ed8a090226261a063c0c7141904a633d824704a200a450d842f08621bb427f8a0b17761efc35b88990366323400586bf085a10947138a19086628744ed8a0911ce12ac6a48e711436284463e8b9b1082285c6cd86df0226283c09485091c2e10644d3806f1792182c02381e10af20f0450941298762284402a8785081628246ae88e71a92276c6eb8e47143636bc50784290a122d5c20c827505f61f744698ba91ad2104437084050dce0fe4400804913f6373c6dd883f1afe35c427b8189061e0c2c57f83af0745044e50487cd13b621fc31385fd0636175a063c76b0e6e0c0401d81b0805300a41f0851880f7204c55440758c5a0aba037ca0d0f3a259437c89348053146417d8251049a0ffc01489db0f661edc3d088c5117225fc40f8a1b09821f142af8a1705d6136c094811310421502014c51905f6094433d807b0c26282c03d80c70a3200a417d8251049a091c33d881f0a6a01bc473849109560662037ca09017e207c3d787ab05f6286c26087c5150a177c5068715141e298c3b889bd02ce01bc03a845908da16a41b38371061e0c5c18080850b6d059e211815302ee01cc0ce879d05b62844406842302a605dc0b3807312ce182400181ba8c27285c47088d110ce21ac0cc45418fd205fa0ddc34717d506663ce8a2080f7282c1ff8251049a19ec0cc8a17103e1504508851914360bd427f80bf049a09440cc8a17103e0ffc47d8901018e00a4123867b0e8e01ec12887c480f728343e581910982283c50187c709b6284c359807b02de1dec52181c902be298c30981bb121515065048a110e8e266c34f85a70f8a28320ddc9a10969066628c8a1b05ea0ffc01482fb04a2093433d853513ca0aac433886b0696284450980c50a821f9c56e87b10af2282450680bf09fe2b2c0c2814b02ee066401f86490d5606ea1ffc51900520bec128824d048e19ec1ff8251049a276c50e897f14361f142ab8a0d142e053450743ff91a6239c50480bf141624e417d80db142e175c50d83ff14c61f4c38a82fb01b6285c2eb83ff150a18cc53187530f16107450949398f8a283240fc93914391f4e3e58a10883b015c2ec43ff943a265c06d83f3142d031e5058a1b1432146417d82510cf60ffc0638a09083a0f8428c441d91ce276c255849109821f1426d894d141a1f4c2f8850b0f3a207a1ffca1b1432287428c82fb04a2093457680c712fe0ffc4c4855f0aae28444c787b3022100ae50781d1036200ac20e4989943a0944126867b018e15b450489890a812fb62ab82d88a5326b407d852903b52ae60eb862280f7155c1a3807a8a9b139c28484dc80f715c42a6407580f601d40e44a23941e07443c749fd941a1c4c3ab47b585b6288a28cc2510f6a283a083c8e7141a17c43e5850b06b204343138107106a04b409a87810f6e2ae2083c8e7141a17c43e586110f3a1bd43778519095e041a0b4c9fd1435055e0ab81688853310c5078a09174a1b3421447fb93f627bc14e87fa97d7285c5f4c55711e515a650b80850ad107b60be872d006e07b218fc31f03552f9e37c86108a7321f443f8a150f3a14e25f2c00116e52f8e50b855f05720dc25f0ca5314312f7e2128a1897bb0bac52c4bdb98fa1a3c4518b3a96f72b9c5bd4ba1974228525ecc4250ba12ec6717870b17612f5e562861497ab165c2cd8a150cf21e7a5e7c8d9179b12bc4694a9b941a2a6c42784db035114de50c8501087214da16cc56d05b10ffe2b683fe9797286c17d850109ad0d5e0b88356970b28243de87d90c622acc5c24bc9943a24645024b7b8b9a0b3c5098003158205f257ec0bd095e2dea521c2fb16f519264298afd0c9126ee50d85df0f69186e37a861a8187286c2ef84168067030c01989f88393283c0e38a4303911a9e50a81f90d4e2a424d8c0fb1376076a3a9c75313612f1e117854c978b21d4511496383ee16ce5088c7d12c509a613485b2978724ec0b6817c97732ee450e4bc18e4e28125dfc4db09812bd65098c930b9a2bd22ffc3470bfd2ef650e822f07e52ee639389a715912ed62bc877c976713a45d5450789f6141c5134ba38bbe1472070c0e106ed2b2e0b285d5093522de33c8a0a9153287443488a88a4b157c292860a8c6f286421288b68b5b28742ab84270c6d08a66d18dbd0de20fe438482290b59288e4e18a23159618225cfc17712f923d647a8632973b2d046d182ac972727bc5c8c3b11b952bfe50781770dfe2bfc0e54b7d88661f125bdc7150f152de60bb81750b712dd63698a3c834306840cc4611941a1e74308494994360be44a44b739436140c21c84d88bb705345064111942e282433688e30f9a18c408885da87472b1c1d18a13013a1f9c1a84913941e140c489415d941a05740e681ac83f707ec0fe85de84230bdc1084a07859a281a1e4c01f0032078443483c91305) (ReplayFast.packedGroup 6 0x106418b830f0982116423682e506e212cc0be4a61801e19cc5064799941219b44ed835911ce189c3cc44bf9422285c31889a90bda179c53042278122159c11b8226846708cc25f833c96af0b043c34af38d1a283a52fc2f70a122e3a4b7c9ff1149245650c8577092a283a256c66111ce297a1e4c8e709590f0633c809100320b342bb830107822bcc1e489db0bad1b660fb87948a03109428082eb12dd13762cb842d09b900b648a802d0db104a62fc812916b52d26219891a8d1b286c2ce891c8afb1a342be8c430b7d2a8663e8a1115322a842e68c951651299648c8a651439182e3058a0e967720fc5ce4b2794162eec366868a96272aac4148192957325a45894325880e007416083248c170ebc1d58ab8879f16941e7860a96372ca44148690904f25944134b078e5a0ecc1dc81d2960312bc5014af595ea285257fca1d03f616b2519ca0d12ca28ca2e3c5c716fd2bf6462879a878328742cb83c08bef29240c3427b8bee03cc13d4af58f3a231a576c5950b36036a519c5e914652ba640d88e1109d21262f888e710912b9e50a86790919125624a8a188327064c2be8c4316a124e635b8b2f127230b228fc6bd0a3d07c645188c50d7e19ec0f84ae39146231435f879b03e10f461e88a16862b0c5450742738e6a09ca41fcd81107d273e6c089ce8dcb360437247df9afe273a370c7df0dc12b6e3ef8d6a8fbb1f743704aa98fba35aa13accb504e92a8665a8b1a84330864645493384323232005c219001506ce0d98c8a918b06cc64648a38366002a347c9330d1d1a4649986908d6f24cc644468d91461a32147c8a30d6d064e0c9868c820f041c5044251851e09423dac7b5143919ce4628a1a805700ac50641138ce6044a2a6c2eb0a9904460888a10847b0a3c11e40a18142284a4c3c9871435184617b861089c7138c50d4927924e283a1a5c87506951a8e3518a1a8f2b1e545684a9b9692286a52cca5914352a165f28a1a8a6b21d429a47d18fa2287253bc9a917c526be1a38bec8d4f2f7450d460f935e183a176c1f70d4d00ce176803294d3032c57e4751978a28721e4c875079103e607c8a088c07180c50e45158a2a2822196c32d14390ad616082b48e5319043a8872894ab2d6450d4925924a2e22046c83510e60232521c047143128ce50687cb17cd288648c80468a3f1afc28f41f1968a07c228fc51f03e11cd60c986b6892b05d424a467b9426324c2e6867a83332b9c52a87350331186639c80cf0e261bbc30c4a1f8366002c64686be8c2f185c50648318f3a29dc50642a593c225241524429885215dc41849dd83a606b2344c1710d11267650d88b51339201e70b86e907f2201c4ee4a0391ce19b418d463b8c7628324ffc7c30bb527a633c8a0a88f328340ac8479175a06b24e8c60713dd26c650b83ab1395267628388a709b11e9e3d38a9a8d731c4435c499b800227845cb498f84ce09fc3cf47d78fae18fa155c86905550286507827f03ee02824c4ca17068e2e2a303cdaf1281178e3038abb0bc5261e27485d092cf136c273884e8f93366c50b8711172116de39c87c90b6d258e50485f1021924ee50987390fce084a49cc881141d1e560008794926b267450949058af215b430646a38a062f62286c98f03c22872173cae91aba1a8a004c50d001100d60b2803505cd185e5eb861691bf0bac2a648d58a12286a465ca090c5a0d62463ca150cda27a2462c5d50f8922e64ff8b80913328745cd8ae316d921be2af8557008e0b6c50e443b943210ec48346118b3a237a28ac8c70a29033650680cd017a25942f486108143283c5098a190a060282435c27d0b420482433ca1d10c6287a3f0cd5d0dc21b8c58387dc89f301245d844e389f2138a018c1650bbe00c44fc434b869621a43f08ac68a3f21045a2416b82d6283a196c51f152e0cb2406ca1b0a322a5c2f0480185f61fb423f47ff91ce12423f4c55f134e25fa18ac16b06291f861d58a16862b15c418a45ab942602440318226862b0d1c592422382d6283a0d5c1ab141902865078a190b560c5405082228dc31b846ae8d688f432eec0c98a3316761e822d9c7e11292030c00a85b2858f059415382c68187286c28480c28b7f228c2df43fd82ea0ff23f0c00f002e16ca3dfca1b09e2135a2a3c7dd0dc635a420285468f6f2d3c49245b3845e2c043b085b28f67312c55547af968a09d44b18cbe8f43284463e8b5716362bd40fb8cbe8897112c71b478b942e0654444476b934e15dc50c8919085114be2bc81e10a5e29a21eec86d06a6196a15ac023003a0ad21e8cdaf1b36368c6de81eb0516250414d80490e160f72141ca090a2e0f4213bc2770506289a398ca1d0b2a274236eca190a221b721e2ca1d0ada109c1e2467b994232da309c039162917f650e834712090f0650e81f7078101ae4ed847e80c7018c03583a08b8310041d48ac68b6f1f843e3451b8e6a26c2192c343064900ee50681d10076146a2d4c6310d2509ae2bc826a8adf189c03445198a32286a2a0c3b1142d01d628b80748a6b02441e445198a120bac55043298ffe1dd215ac301056a0ca20d0ca17142228240d08110885315e42b8860a82d705ac0e681c88813276c4654223942605d41b3886f0446018c5e141ab807607440d540758f9a01d21fec3fd141d0ffe50d82f709050ff628881ca87c3)) (q (ReplayFast.packedGroup 6 0xa6e52e8ac2846f1c4411b8dd105360a2c27c4481886610945f0437586f622241ba8a09010e23dc3e68628883b35242c489b7107e08a2009c013001e19ca204ca0d09d205721f6cbc114390f6650c85030c6d0f4e17d841107b2233a1e8c2fb11d20f4c46843c18cf631fc42043ab9aa22aa21d1c7cd0b510e26216854c86f3198437d4345868e10b427786868657283450b84e902ba2fa2191c9db15cd0bfe26d8baa8557003c3b0815280eb01d450442479aa6162211ec087128d08e61fa8a76846f1ae43e4422782e2065e1a4834482cf0bec17b88d282b7140c53a413d9b5e1ac2089c0950dc903ae28d8b28816b20fc04acd5d1ac9024e33c8408806b245415585a10b2e003450b8b63172e2842006ca0b001a1424507400d801a2bcc1558597143a093c124858d0b2616840148035012a02d4075815b0556165c50e8241049e2bcc01485a1001a092401a80950b26163405a80eb0226284448a8747121626845e48e171132366c33c813d174e0a3c4518157027e175c6ae890111f6247c6d783b11ce2375c3e98191141e310c2ec816f0ef611046258bbb00ae01344f18c7d038e057c6168aab0d6e1564534817d046a06cc420823d096a1a3c13a86bf16ba18ec14887e10f56101472386e707f2243c2dd8c95070623e438e89bd09960aac2d0891515e600a4124824f0b2e28740068035012a20d456a83891216139c6a48e470992136c33c853b0b26163405a80eb027a2e9c14788a3185a15f446286bf02ae044c09f85d71aba240447d8e711bae22645e489a31342366c70b89e3141e310c4f6816f0ef616fc5dd817d18fa071c0af8459165e15641e08841047a12d471b868f04ea389c36f8d5116ba185c3f08d651076024a0adca0d0882283a09eca1d0cf2175c48088fb11ce26d425583890996242c27484db141a17c4507816f0ef628440e3815f1346268425a86168227061433c8167142103ae31988f506921a145048087136a0d644f884ca816b247c21985d5012e0d243c181dd0c16260a04ac50d012a10c42ea88f5016a1a1204ac50d01d619e40c2834f012a107453440eb8c6623d434280b5810e02041ac8a0d141e1cb43114095941a11045074035941e2bcc15585a10b2616341278597001a284463e8035016a2bcc01482ab0b2616341278597143a003450882c1123e090428685c1012a10c42ea88f5012e1a1450482ff010e1f341ac832b141a17cc5a3409595e60b041558597143a0d2c208850d00521684127800d142231f401a89150e8e22641d582b70cf2132c25688d3141223a447a89b106f21dec2af8094816b1af462182190d7e245450e87471132366c00e802116160eac15b83370582247c33c87891ce2375c3b8853b0bae242c5e48ac711f624044d189a11c2e15ec1a48d5d1c4e05942ea81850882132c24081671776283461689b5096e02ac25e8b510326278c5d38323028e321c420848505d6156411e8d491c8e09d46a88b5d0dbe1f846b28092812b021c0ad409396ce2cea01ac91515e60aac2cb8a1d0e8e22646cd86bd003a008458583ab056e0cdc1608023123e36bc0068679076239c4127858d0b2616840148dd709ce13a454984db09be391c6a48a0d185a041c0c8896d11ea283c62181b30ef61afc5dd846908b211c45a8819301360b945b48e17190e21042eb890b0666389c36f88fb120226846ae82310746278c20284850dce2dbc1fc8ab50e122c443578dbb100621aa006ca1105f2003c0c0800d15e619e43c482ab0b2e28741278249048216342c985a1005224543a38899032e242c3b88035141e142402989f9006200cc30581cb026200fc50681770a76175c47d890107da027c05a8091010a03ac1b882bb0126089c4e287e707061ca432087630f19024e05a8093012a04f451340939342268c25a80ff0166239c0498239133221144b085a50d961f8c3eb40eb810a03ac0598093046e240a01aca090556165c50e8915032e2bcc01482f9004a060433c878907620924507850900a627e40e584b302ee1b1c26180350226287433c82db145a059a01ac02905f2009450486c7169a1b24507800f001a092420a8e2718862e9414788a30d9a165c50e85a10e8e242c4d089a31792385c44c8d9b030219e46eb8a0d185e06dc44080350b7e23146a48b2f0d7e247c2eb81130b7a35746d789010706391c36f8c7d17762cac5918c95047a16ec5b786e31aa22d744db8b05080a2c4437383d0832f24541558597143a1d1c44c82f903021e2412482410b1a164c014850d10fe0d3c16d8197030221fc16d834f001e00340148a0f0a12014c01881cb048e28320cbca090f9a283c284805313f2182c0e581310be605dc5168a0d09d2065c1958321010e067c05781d30ace156c29a8375056e26fa155c2ab03ea07cc2ef8a0f0a121062259ca090be6239c28a42ab941e12cc50b879908660aac0148509141605344b78679141a2794274876e8f3312cc50b8a111736283c0a68a9b141912ce2598679141512ce5058ad1005212cc1a4807d0d0a021c0408a0915e6276c4738359141a0264507850904fe296415e82fb0b8605f425682c108220d2a259c4b30bbe283c2848418896724545798a1115a21d1c36c889913b60614007843102ae2984507850904fe1dec0b785d906ce015c1808abd14d2298c3cc8771137a) (ReplayFast.packedGroup 6 0x2be0578a1a87ab11cc4ee40af815e053454d8a0c815f02bc3ca8a16815f284c50b83d514322a6c50687cb0df2106c066842d0fd202bc40f441f843a08840e543d5823226bc50b43cd932a14ea078c0f301e21f1a19bcb4105ce215419b851b16c90a666a886e3080a2ad427786e71b760a621d1c6e3193a10141d1437f82320dfc01387ed08410dfe50b8347004e15b41a987cd143610e4432842116e60bec33683cd09d219cc506435193b60d3c46840278cda009a0dfc3291b76373c4fd8ab9009227bc7178dcb0e1e36dc0258da31c7e2d0419d83d48233286c08c85da837336ec37887250965009e0138a1906a61f340dc89e1143606fc1a88b630b2e2e5a1a8c9e10f9a0dfc31080f30e861d14257841e837f16542bd85288373286c013814d023228320cecabf085a230a08cca9b0f8a10cc5cd40278cda009a07ec00b0d821b7c37184050dce0fe43ba85bf08162cbc3848c9d00962dbc4044027804e03f450e874706a61f3450d85291239009e1a980fd143a1f343a3866d13b61f1c0798a1b0a1228641f7802911ce12ac5058a1700ae1e2401a8a13138a009c47384ab05f6059c3ff86ab0231009e20c8027049e2e7c1a88655033a027434b82db02f61e741c181bf030a28343b182af037200c208cc1190b7103061f580c105ee2dda339c8e713b61ffc25587ac84d7121455040fd81fa1ce4509874703f2285c5688a1a81fb19b450d83530f9a03f44f085970c4103f650d8a17068e28643398a0b127628641a98389085a03f4455826a8ce7286c2848a17068b15c41a281fb083118ee1738da28c0b312c589426b84d6103a03ac0e500e907ae6cd8a17065236ec0f586f11661170658884ef10aa0cdc54c851b1561112671b844b1616112454345ab941a25940a1c8e7141a01bc4fe8815028503f650d88e70a1213043e2841909b6283417d8849129a03f22bdc74714390ab664a82ac8aa31adc4148b2e8a8f2bf45718b450a8d14a64f0859d0c4111ee1a789a7153d0ace3a389db05650d4e50d800d0e8e287439c8a130f461e943a2874303f2099c02b8353143611ec0a68a0d001a1d1c50e87a50e8a1d0c2478b0086a715c4294835305ee101c2d5809e8a530c2c3598a0a891f0bdc2ca882288f7286c0068747143a1ce450981f90f2a285a0cccc9d033108de6d18dbb046d02b6056847a8917123c24581ca8a3b0bdc28e44bd9682273a24ac2fb1405122617b89fe883b160c48643a396de2d0c4034373942e0fd40418372867b2d742774199953206645504149992a052450943299aa202d218acb2f0a521ada179c51b165d0ab659784bc845328642bb8494822b35246ae8c7d1b36285c59482750fc22ad42028aa11aa213bc6b2841d022a1a845a0833716f508265068a1702b216a43958300816b2b6c05a414998fa1fdc0a440e99c6e38e44a9863912aa0ca2055ce711b36285c6d18dbd03d60ab44fd8e17053a2ae45dc89d0801b00340558a0d0cda099c02b8a1b01d22874505869d0fce284c47385f1106a29ac1d18627142e14242ec8035085a0a9424441499542066454c4115942e366c11440e9943600340558a0d0cda276c50587e70d52284c1b28835006a2e82057c34f153d00360748a1d13b619b450d80af142e02ac5068a0b0fce1acc5408a13001a14e2074c66d1436282c35980e913c2165447388d281d3282c05780ab0fce284c3598a1b142e0d1c52d87e71426283433689db15021b6429c40b9934e14e454f40af815628340a68a1a8157015c05580af05f6286c1798a190c462262057c0af13b628744f08a9a815f02ac3368a0b0d661c1c06d87ed143a286c2ca8a1b085a22ba055ca1701560d1c50e89db0cda21743598a0a815703a405583d7123902ae08a80e9029202ac02b82fb14360bcc50c80af14362d244268a52815f188c50e40ab80ae0bec50d8509064202bc1338927142e1cdc0e8831500ae0bec50d85090642099c49381cd03a223dc50b8a0b0fce1acc50983a7015615d42e040ab8fce284c0578a170e6e154405c897b03a6260c29a82090e5a02ac19e455185f6296218aca1d14161f9c50983150ae210344c185510c0905260a4857b13c22a6c50e4623943610b448d4605841e0cb22e0c40d16490bce13382f3126916263848b11014d15ee07488f70cda234c3598a0a85df104402b8b56829303a447b866d13b6234c3598a0a822b286c1338057072503a607489e113b6286c50e842d0f8903a650d805704ce188c50b80570af603a42f985f105de05242e087370abe2874473866d0f9a13a41cb819f022a1814578815f129e162416b462394320bcc50987e71415170613383931435052633687cd0b82188c0a4872c8c47286c13380570725185e50e89190fa10bbe17785091435170650b83af0c2e0dda177c7cd0cda099c02b82ef00ee170230bc0870ad20abc34e8a0a8b83285c39b81d1033e2fac157869d141516a650b82b90aae0dea08ac0870abe1dc408a86048b4b28743e8860110fe1c9a2c4c69d141515ee50d87cd0af6285c2c48737072d162613380570725045608a834e8af7239c33680870d261a745054373942e0ae42ab83728ab31cd46218c4a8a9b21a44cf451587e20f5211bcb05046d13e636986390db628f2277cb11122220fa053cdbb014e012a25ecc9d154112ce1fc89fb09f1))))) (q (q (q (ReplayFast.packedGroup 6 0x20450c8a1d08722824505874f0bba284a096ca1b141a020450c814301022824096414393c22eca096c91514261d3c50540ab8ef21932040ca090cda1f3404080ab143a276c3a383ef0a7212c450489db0cda0d6447385a70c4e12bc46d869f14150456504835912ca189c0a140ab943602040a68a170a1204544ed800101560d145094115943602040a68a170f12155c21683470a1228243e6819f1ce6310c0408115141219b450d880d091e2a6c2cd835911ce17c431381bb15ea231c38f812c822b30b42df8a1b029a285c2ab842d068e0a3c62580b1118a32fc055859b13b227542a185fd192607c433d8c7d190e32747138a090cda10b4723814d0a121c84053841909b2375c17d84db06b2232c47385a70be21e0409a862709f205fc2d580fb1c2e04520cfca130ae2296c3ca85430b1e161c0fc876101d32634029860b0396083c4c140ab94121d3c50540a78b2a2472040c2a7143a1d1c44c8a17076236bc6cd8cbf174a0a3c6218c4b016223145068881185e16fc59785bd168a228c35f829107360ab437084050dce286c2848a090f9a0fbc1338a231426088c1808c9513b639c43368a0b0d9a1cec0538a1706021424504834305ee24741268203130e2d241eb83e303ba252c0cf88bf010218a422885d4814f029c2768bc90ed6078443f8b250a6a104453d817d17760adc2c18d53016a02ac4ba844f163102ae6eb8e471586239c5668167015629e471340a79bae1fac50b83b11b5e366c1478c43189602c446285bf165e16f45a288a30d7e0a4437084050dce391c504866d0f9a286c70b83f908f625d421282cb1c4e375c50480e91aba029a23dce171b5e2e941478c43189602c446285bf165e16f45a288a30d7e0a4437084050dce375c1fc8a090d9a276c6a48d5115b6243c2c18bba814f1c2419e80a688a317cc4fc439b94120a9c50e87cd13b619b42468a0a854f283450d8a090cda239c22881bb942615c4284848f09d210b43118a9b086e132c17c85df0b36163c2c382a711a6025c2088983073606ec5838317026111465048a0d1536166c3a78a0a858f23ec46e88d280eb282432f80e300e902566d78094844b15c40fe8215058d018e04880630449036e208840701b50ebe06a83ae87d330bc62185bf141a220463e8b28875f039427b8189155a0f2c1d7857909e50ba620382e907d1025639280951b7510ae6d786eb0dce36ec1d88d990651025604a89ce87fb02441d78982878702144418239047d0d5e1f58343049a080c2bc852311050b2e362862d05950c7e582831e864b35945a08940863f36ec2aa4299943210ac1ab423f8a1a17fa108c8711461080e192817c8377284c0488b39058e07f411241b1942e283401e831e834f28343b681b08047008c010875881ab035406e84f681cb039407384f682f3006400d875880f3285c50c842700f206ea079c8830c6d013e0478a1d0e8e013c4ed805701e628343e586f9131a0ff450c8bc911aa21f443f81cb0f3a05dc519880a81e7023c50e89db009e269c3a38057141619e450d850908f62ecc50c8bc90e8e276c3b585350a1a2824098872d0f8a11444d840f1979210942ee404f811e284c0278a1d134e03c402b8211143503c650c8919008d013e5098a0b0fce023c50e89a70e8e276c0578a1901e20a3c4518c9314261734360808f1416286c28c8d49143a1d1c3f386790a5a276c0578a090e660c1c027887d10fe1ec4617857d118a19ec36f89a708f6366c1d885291c8e35745dd8a190a2222046d78dd700ae310c41585bf165e32745b7817901e6168c2db81a71ce228742bc89b913822c8c5d38c2f0afa16fc5978c9d1432282414c8a370d2a26b4212864e834f0b7421987c482f3284c2e68ba7051e28743a387e710fa19e44ed887f0f6230bc2be88c50cf6324c2df8b2f193a2dbc45186c10dbe14342968307076202bc50c82cd1b5e375c4d38e71141216941a7857904061a5451b829902f2061c18086fd11de08fa078ca0d0f9626940788a1b0e2616941a78579078610941f681830c69013e50c82cd0a2228744ed89a70e8e28241e6860108fa10942bc82f907a2069c0e0849d02e2089c58a85df0106013a23dca1d10d2279423e4307943a285c0f18869125a22a2101ca1317a61ab434b86fd047d046650d8503084a261a057ca1d138a185a047ca1b011e02bc0fd8509083102e64ed85390bad02c65c1857c811f11ec50c8a0b0172286c50980570a122734323885302ee072c57b808f0566046450d842d1436282426080b1142e0d1c2ab846f09ca103c2b5878a81730464505847b143224ec50d85090cf202bc02b8419143610b450b83b11b5e366c50d8509060e35245d3828f1146324c50985cd0d820bd417c822f197e0a3463e81b30cf62d143ee84050dce357455a82f71bae0d1c50c8e471412130405c84831886312c2e08dbb1b9e27ec14e82a11536155c4d8846f09be1394207854f185a22242b5857d075e051c2d981db031235445a08bbb0405120e54d8a0c860f286c175830709a911ee5058a1b142602bc21c894909060bd41178119142e19e423d8a1b16e6116c29b447b8bfa02e605c8a9b1419106e20d847a827b04f44f7452991ca183a150ce73142e181c4f785fd054113d650b834707ea00f427a85a916d62422259c9fb1ce62c32210ca490d59) (q (ReplayFast.packedGroup 6 0x375c1fc8c430b7e2cbc5aa8d51065236ec6e789fb0092224470d89ef128226dc3508c7d165102de01c8a1b141a02ac5d98869133502ae5098039141602ac3e58322815702dc05581bb016d02ae5058a190072276c05540b78176284c50d8a0d00721d1c50c8a0b016e2714040867913b62b9c2848bb702c21f3c01c89db0cf2285c50d8a0d0e8e0204274815d16d6136420c8301086610b417d843f147e23cc44488e907d60aec22988d3058e1e9c0d48901079e054459a40bb941a00e450c8a13016e27143a389db153624fa05bca190072286c4f08001141602dc055ca131436139c01c89c50e8e020449f80ab15ce285c5068271017610fc17584330a12245a05dca13138a24fc50b8a0d007a272427381ab07ea069c3b482b4816f32fc50985cd19262784505874f174e0a3c45186c11a920a3450c893b00721d1c3f388ab09ee286c00080af1c2e39c44e28e270102168c33c893f15ce2b145db8a171b3610243e78a0d185e06dc72386ad1102231433d8b450fba101405b834310ba375c48088fb1aba28f463e8ab51886321c0dc8bbb16aa2d9448640b7943600e43a38a1914262714505850913c2000449f8a17076236bc6cd8cbf0b9a324c14788a30d8235241468ae70fce168c56281b7118a19ec5a287dd080a1b9c04080af081209c45b58301141a13a47238e171ce2389c05b8433008e14943ae88f311121dfc63e83eb07ee114c04e8c871bae06b44c18b551aba0fe40e780bb1aa235940df40b780721d1c5098a19138a278450d8001127e285c1d88daf1b3632fc2e68c9314160a3c45186c11a920a3457387e70b462b140db88c50cf62d143ee84050dce283444080af1c8e30bc49d88ab09ee385c7388e27130e375c1fc8c430b7e2cbc5aa8d51065236ec6e789fb157227bc4a08b411aba3592055c6190f9627143a3893f0eb6285c1a783f5057225c4485877d07060dc4219854b0cfe021c15f815f01561e7a01cca1b143a02dc21c820f142e0d1c1048039052a0b54061403980721f2c50d820f142e03a4104420f9436053401c4209841e02dc10485fd142d083e50d814d0071082650e8a1b142600e40548a0a833f1e742f14199864a27ba05bca1d143602dc0c6c42d12e902de0c680b70072286c50e857103ba053450b418d943602dc01c87cb029a03a450b40a98e7202a2074ca1d068e14242c3858f0b3615c43c48795033e07e407440b79aba02da0b9ca1d0b6625fa05bc0b7185a284c01c8a1d14361ce450587e717aa286449d8173142e0d1c1d78a17076236bc6cd8cbf1a92284c2e68c9312da228c360828d0dc610143738a1b143a391c216881f123a375c63e81b30cf62d1455a8b111b76373c4fd829d05422d046b28d510b6615f20b9c039029a286a075c0e501d61a8206dc2f316a902de05b8199143502de50987390072287450d8a0b01531f9c5ea406593c22dca01cc039143602dc5d98a0c8073019450d8a0d016e28740b98081081213a421c856d0a060b345058b69099600e450b834715fe188a01cc6790b36238406d83dd0e7a2c542ef803880cb28741048a17016e282c50d88e114260204506859b0cf205843f382cd0e72161c2c784390ada140c274840916d629e4265816707ba036c4af88eb00ca2c54054809d160e21e4161818d148e1e1c3bf83cb000a0ee417783b3127606f43cb817f144e17e4368829e8413083c5098a1d016e0d1c50d859b0ada28340408a0b0cf205845b5832b11d20822107ca1d143623841a38a130b3602dc2b68a0d0102282c33c816104130b342818a0d14f210245b58167060223aa0ddc80d141902de50d8a0d143a020421684e9081202dc50b8347037600f427a837307ea09b413785a904120ea41d682c90a0e1efa0ddca1b141a066450e8a1b016e285c1a380810aae26c450685090f1206ec2b8819f07fa014c39681308377282c50e8a1b0b2a19e42cd842d141a13a428484cb058e375c2c3858f1a9202dc50b8557068e0ec46cd80810812389c50c8c2f12da228c7398cbf1b5e284c649893b0b9a1ce43f38bb7075e1b040db87330c420a344628b6b0f9e391c33d832b13122d1447483f10fba234c2028d5d12021b9c55a8a3d162236ec6e789fb053a2ae438489ef0096250471f8b411c5e35940248d511c2e1e8423a8687035a158c0e94199943a10b43e241618e721f9c39940b79436287450688e1141619e40dd80b7143a203450640b79416083c47086790fce1ce450d8a0d010210242748a1d085a220428484cb1536188c2cd858f0b0e058417c873301b60f742b88437044a2dac1d285df065a02dc39e82c1062e21e409883b503a5058665f8d49185e25b445185cd19261b041468a191276238433c8dd70fce1ce450e8e27141a39cc6d7859b0b1e161c576874f058e1ccc310873b07ba24045d38d5d02c21f3c2be8c43147a231472385bf0cf62cbc0cc8b451aa21f7455a8d65022610ac126869917762f4c5b28ac3012a27ec14e8ab913de1ac46e58b051b6e0ebc391424d8e72389c50c83850efe1c140f48b410372385c4ae8ae8841f286c506848f1439077650e8347081d06e66d787df0371067e3b08794833331f4135412d851e312c058868b0aa20662040ca091436020450c812d13b61094505874f0bba284a096c12d0102067c4f08a19170e17f450b419f9436) (ReplayFast.packedGroup 6 0x1d4281868914aa282c50987e705f6271450489db0e8e239c256805517522ab451185df000a2c5c40240759436013c0008e71185e25b42be88c50cf628243e680b513b6375c50688b7110202ac50b83b11b36284c2e68c930e8e385c6d78e271c8e01d42f08a0c80eb352450588e700be1f9c03a81e11aba0ebc62180fc816f08bc4d740b5943628342748a5f007102ae50d814d1436283445b804f13b621a44f2891a809f00e450d8a1d0b2e02ac027814d143502ae50b881f03fe080406140818a120be426e404f8072286c50684e9143a165c260403d89ce136c2748106807300e411480aa807300e44ed80810072282c59687130f96013c37c80b5019a286c01e85030156053450b8679033a0d3c1a280f0816b013c0408039143600f40558a0b13b61d1c59687130e2a02d44f48a85131e069448940b5869e2f22040c0390e8e276c5058a1b010202ac01e8679141a013c0748a171232269c11f80b4809f00e44ed80b7142e013c3e5803d1436109405581750aee140c01c874701762634505867906ce02e420882cd148e2a3c048850e8177286c01e804f00721d1c3e58081016e285c1f58343110602ac21281750a0626341b3850f16d102de027814d1435013e01e8a1b141a050c0278a1714362834055803d0a0600e43a38081141629e405b8679016a285a05bc679141a13a421281e115120d243b883d3140e0be4319809108f102d65068409013e10940ba8577059a291c1fe850f10f21cb40268990813f10942bb82c5094a056a027ca1b141a00f45d9803914361d1c0008898807b00e44ed803c804f009c027403d807a1f2c01c87470156286c0408a0b016e285c33c8773016a0bac50c818d12ea14e44858239010602142ea83cd00a6027a05bc03d029a286a01ec0b5010200e43a38a0b13b6286c506840909e2286405b8a1705720fd401e84f105d62d2418483c3054502d60af8a17141600e405d8a190156286c2848679016a24640ce89db0a720d1450240b59436282c0af8a170cf214241d88d9b007202ec72387cb1a92389c50c80ab0e8e32fc6d78e17034e32fc6a480bb0072282c4f08b2d18861eec08c828d0e8e1e7c3f5873b0156263c38a87131436000470b850902be285c1d88d9b1c4e28640408daf1aba02d461682231326057450b834307d6220c101415d9bae06441a7890b177626842ac8b13164624cc3cd86e3168a101455a86e702b902d66ae8cbf1a9202ec01c8a0b13c22cb462187bb02320a343a3879f0fd61cec055898f0e2a1c4c50d80011c2e057c6cd8e471c4e28646d7896d189606a4621896d1896357465f8d4902320a3464a8a1b007200047388e170a12366c50b80ab010236bc1a183eb080e0bdc2c8858b110627b43058203013e2c2c5638bbb14922b041898b1316a235c463e814912661e6c3718b291aa22d1420286a1158602d421582368353375c05c8191069e23ec4858bbb13422c4c5a88b2313c624cc3cd82ad0dc62d142028ab5085605720d3c91d1bae02e44ed8191064614e448088fb0e76357451e8345177639c448587350ab22c4c4d08b230a8d067601c8a1b13c2000429c8bc882bb0fe40ae415f8176053450d411980161afc63e8218817700e405d89a70e8e286448c89db143602045058a0d01d2285c11f80ab085228342748409142e14241fe899302fa2c944d8840d0802156c2ae83d481d313a405b40bb9436020401c80ab1416286450684e9016e02ec7388a170762366c70b8cbf1a9230bc4b688a313b606dc46286bf051a22047138daf1aba142408c8a1b010200e450c8a0b141a13a405b8a170f1214243a380ab0176366c2048e170cf2276c713816116d6391c18080e90fda2d241ab40e982be07840748509012e087c10a821b00a62b2a074c9830ace08842ba841f042e014c5658083072e0874074415f9bae276c57387cf0b9a35747388cbf1a9230bc4b688a30e8e06dc46286bf051a19e439d890b0bae268448088fb164631f451e86e3190e21042028b4517b62ad454c8b3d0371046657e8b450fba101437381191bae0fe462189931c8e2eec5a882ad1aa20cf46b28dbb1b9e27ec0248ab91c5e27bc387894100962d0471f80d5098505766eb8e71142e0ec46cd867913b61d1c48585d71346268448088fb164628f458887091b76373c4fd80491c5e38fc723804a8233285c506840907d60d0c4418099040503a60e483f707e2074a05dca17141a13a4000842d086e1e540fe8ba2816f19e43a38899000210b428e819c815700e450980ab0f960c8c50540ab941a02dc50d80ab09d22eaa05bca1b141a02dc055850305d629e205bccbf185e25b44f080390e8e282c0db81f1118a19ec5a28d490fba284c3f38a1b000239c405b80ab0a0617346498daf0b4602ec50b8d9b076210143738e4701d202ac08c8a0c81d3375c0748b551aa20ca46dd8dcf0ff625044db86a1141a22046178c430b7e31f45944151859a15e44648227038103a663e8c86817719e400089e10e8e24fc4348305042223842bc8425023a0f6c40e85c3059a292c24e83df0c2502de50d80ab016e10942818720816f286c50680ab176600e450989e1036e286c00080af1c2e39c450684e9016e35244408c2f0156391c3518a17076236bc6cd8cbf14261734649896d11461b0414688c50cf62d143ee84050dce))) (q (q (ReplayFast.packedGroup 6 0x375c6ae8035075e324c07e403d806a1e1450488e700421d1c3e68c431c8e389c50c8daf192622ac27b891d12da15f446285bf165e16f46eb8d5d01f900c6005842d143500860058a1b085a287200ec4db09b1002e50d8021142e00c400589ff05f60bdc45b8abe8017286c01c800b0062008450b801d103628740a68abd11c228342748bbf0f86020459a82f5129e08bc239897e8063008450b80390016286c2d085970b3a2d8c50e8a050cde1d1c49089e7060d008601c8a1b006a00f450687cb00161be40668039006228641e2801d0926276c50d8021157a284c0a68a0b134a1304389846b08de0d3c47e8370807b00c450c8a1b00422eca018c00b0062269c5098a9f10fe21f401e80310016269c5098919008e008454d403d941a28cc20d40318072008450e881f03fe0804061402b89be13ec26c4021942600e4005824f1436165c2d080af1432140c0158a1d134e092439c8a0b059a1f9c0108a1b1432140c44e801d007200a45118030804328343e589a50e2a1c4c2d2834f0af20fb424b818308b6177c26b401d943600e401a800b14261ce40278a13143600e400e8a090cda00f4010804b09a5013e50b89b30cd20682025ca1b007200740108a090cda00f40258bab1431012e010804b0016269c54f887d10fe28243e2806e8097286c01c8021143a207c0ff82010bbd00ae50c829908ca19c2010c00b143600e42cb85a1015e286450e824f04921ce400e8a090cda00f44738bcb0956124446988d100de0784344891b08222864281889d14160be42ef8a230fce20140458301013a0f640a88b78803b00740058a1b007216744588a0d05e2045200ec2f71435002e01c8a1b006a002a006c4e50aba0fdc134400b801619e4505400b809e276c0588a1b1432140c44e802b0f9602ac50b8a130e8e00e40148a0b134a1c4c38a834f016a014405a804f0056276c50987cb141626943898715069e391c64985cd1886002c36080b114362864281889d072238a40558a170762366c01c8daf09ce13a427284df1a9230b44b68c4b17762c4c5a888c50cf61b7c0068611142d00366eb800d0bae35745d38411059a0b8c00e8d5d1886002c36084e71a921b7c2748c2d16a225b46258b1309be139470b80010492164c2648e71028e27b42a88c9d16de1f7455a84050dce0fe438480750096008471f8e2f009227ec6e78dbb067a02e4588401d957a23f400e8245051209e44d7814713ea39c42a883a2803b28641668d5d1886002c36086df16a225b46258b130a06366c08381470aa232745b787dd156a101403c8019003901e670b8a17076236bc37383f91c52366c03c8e71100e01d419e8b11004202e2028cbab09ae026c12082490b2616341e883d3059a0be4044801d00a1022650c8a1711061c6c0cb81410531014650c8089176a0b0a00ec01d009a0d9c1cc8051063902e651b80e50a361a5205ac04f0056276c50987cb1416269438980391436282404d803d0b3a247204dc02b01622864351809a816327a40788dd701d22e9c147802b009e284c6218c4b0162231433d8c930b9a002c3608a1b007202ec55e89db016a18643e580ab142e0ec46cd87471c2e36bc50587e7127614244d288ab09ee391c26884d90e2a352427484e509be0d3c36f8c2d0ee226f42df8d5d0f12252437184050dce0fe45dd80b9068e08bc5e3856913620b6445a856b02aa076c7138147165e1a5464e8275146e31f408c40b99426242c1c180b900d104662dd8329121a0c7a083c5730ba503c601c8a1b016a02ac3088a1681d3013c0158a130c32003401c8a1b016a02ac3088a16817700e450d804f0056282c00085a1142618644e287cb0e8e1f9c4d28715069e0e0c2bf8729017319043b1877e801b003441b84af069e0d7450540b5816a284c504802b009e18643368abd001a1b0c01c40b594262824015804f0c3200e450d859d0cda00f404dc66d009e286c28484d705f600363e5874711ce19cc006835080eb385c3ac8b0b0b1100360068a688057286c506802b09d2142426c402b80ea286c0278039049e00ac20480ab142e28341318b6b14261d1c0148a0b0fce00c650c86890a061e2401883490d0601fc04e82c30c6e15e45bc40759436013c3a38a13138a02d450587e70072093c000802b141a098c5b5840913b613a40558a170052385c3c480b914362834274804f0e8e284c4e280b51416142401c84cb0fce22ac127802b081202ac50b826316d60c044ed88b70052239c02f84ad0ffe2ea42088075142e1e24506807f110600c407b814a80eb07b400282c10136145c556807510dd02e65d385e11236352417c80b91c4e1a2401881970d0601fc04e84670c9502e66eb8a17076236bc6cd8c2f12da15f4462867b1926284c2e688a30d82286c20487470fce22ac3568bbb0d6e32745b782910fba101437383f91c8e24ec27b8daf1aba285c0008e7113b60ec46cd8ab5162236ec6e789fb157227bc4a08b411aca35441f48a3680eb17ec094402b9436283403a8a19176601d450c8a0d0072093c3448249048202ac50b8a1b09d213342818a09009e02d44ed88b714261d1c5e588e700be1ffc25588d303c200ac2088301040a027450587e715ba20c416685df1192022c5bc863680eb01d43e28a0c80eb013c05a80391436283445b80ab142e0904124824f156e) (ReplayFast.packedGroup 6 0x285c0028a0b0cf223fc50d84e90a1201942658093091e029c00b831b003223a41954017943600c45068509142e005c27484cb00ca10240028a0b11fe19e401b8557014e00e404c817c812728742e88092806f00c45068037000a284c39c89cd141619e447f87e70c8e2d3c4f585c702ee286c2748509124e01943e285d1049209ec49240a7869a265a032c9e10f8900e650b82b7007100de50c8037084a286a01bc005141623fc33c8a190062283401b88751436140c27485ae806f28740028a0b11fe19e450c8031141a285c053803703a2286c28184e916d601944c08161142605d42d7850d0b5a07e43b981c6814f00c45068a19143a001450588ff0cf2286c28184e900ca174426b85af05f6143418d88e9065500c600280310e8e029c02b8a1a814f282c018800510ea276c5c48a1b0a12282c3e580310e8e276c00280a9138623fc33c8875142e16bc361891d014e1394573875b0f3e0f7c2c882db1426099c32182bf0c16250a054ca190152109450d40a994161f2c01889db000a247c3618ae7122a284a044c08f01c100c60028a0b11fe19e450d8107142e287404480a913c2165c2eb887710e600c40fc87948153022450d8a1d142e0d1c52d4089943614240028a0b11fe287400b842d020e285c2ab87cb1b36284c64987390b9a1f9c32380a90e42252454d84c1005610646a48c2d09ca0bec17a896d0142310c5dd8193118a19ec36f80ad1712138409489d513b223741c2816313c60d1c0ee856b103e153c0b98bbd028e1ebc3708cbf080a0222094ca17143a284c05485fd143102b6286887710e62ef40cf4089943a10b44ba8d490e6a1ecc72385091bae366c50b8e17157627841f98417153616cc17d8c2d0652354446b8c7d16a2239c5948ba70d4208b45618da30e2202b44fd83b10dd227cc1fc80888233115c444411590521eca01ac193105200d2083ca1d1436165448e40899c360222081c6e70a420fe425940a79436029c30440e98a4203a2057c08b04f9022670b80af11421604044827d02030e2c07ec70d00920e4471340f193e6160470d88a081df386c05740db962213bc07280da81d31c244fd808f15a603860908e3f018d03361fc89fb0e122b4c0478e3f04fa031e2c0808a81830a5c6e681ee8177372c14940b98e2e38f205ac9690e1502c64b48e308093012438540af809238c2056cdbd1ba102ae6dd86ea8143228c360409b91461afa047ce710d5d023673886b4811739c42c240899ce61612040c0e1142d018e0318a1280f32a8c25f407583260c52037c1491421015e216848080a3199c1b2400d8b1a0032012c2f90049013e2808a1a809700f434740418d0229a201ec57d0d6d00e605689ca802f005c50d403584e62aaa013c4050dd1005e00b8035000a165450e87470b3e269c5648a65086617740134035800a00d401c842d084a287450c8747115900e60028039007a00d42218017088a285c1a680c0807b0acc50e4039802e285c01a8005143210e43a482ce806b005c17b8509082d009e00b80051426009c2ca852c805328744e38866804f284c0028a0b004e284c002801707fe14b2013c0270071005e50d8017000a282c48f8a1d00520bec3114029800a00d45058657002e00a448f8a1d171219e402082670132143418d803d0a12282c33c81cd0262015c44b4041800a005c505891f143a010417d8622808300145058679006a0c6c00b80290132142415e891f143a195c5c4850d007b23a45f540318eb62142014c035000a284c2968a0b11fe2e240148031143600145098739141619e43f3864711fe165c13d87b7143222e444a8b78806b005c4ed89e11536287200bc0050082283450d814d142e005c3e586f9019a001401e82b3011a00d45098a0b0cf22e24492850d10ee1c4c46082ed0b2e0fca020ca1d123e282a01aca0d143600d201eca0d1436005c3e586f9019a001450c8439141600d449280a10e261d0c548401793b6286c01e8a13143a10b44f089db143a010400b82ab08e21302020ca0d13b6286c0a682a5142d00f65068a1b13b6287401a403991fe00a201ac005141623fc01480a900630dfc0474029941619e40f3402189d214243e284cb13c2280a005cb750daa13e2002ca1b001610940058a1b143200843a38005142e10b444c4005943600e401a8a190042001450986190016286c21687cb0866276c4b8887f10fa25cc3ce87531415001650d8039006a00e4506800504c628640108747006222646cd89db1ce230bc4b688a314362204713800b086636bc5098c930b9a011c05789c50d82157c70b843f136200a4549840916d621e40d8830111e6352444483eb0896114c6eb8a9d0baa01fc2be824f118a31f433d8c870dbe32746218b6f0b7e1f745948405146e391c0f54005800a284c01c8035143500ee3798b52800b283401e85190062286401089db015e00f415c8039143622dc3a3800b086625c443e8a090f9a282c56e8a930052271421f80470abe226412084cf156e031c01d82cb0faa0dec1ba808711ee17cc077804102060dbc226810102fe00140be89f9155d00f601c8a1b141a22dc01089db0e8e002c2198031143228245058c431c8e1f9c4e2843f015e385c2e688991b3639c44408c2f0762389c6a488e70f0a00f44b6857d118a16fc59785bd14121f341d88daf0b3a)) (q (ReplayFast.packedGroup 6 0x282c50881cd141a286c2168a0903a2239c50441d1917a18b40bf894d098107365538a1481a3282450b88f10c62198c559825500f2189201dca090f0205fc3bb8819026a034401d892e828718b40a141c58002166c50d842d103e28240e28a0d1422285c57d87bc838b2a9c50a400b941218e43168a091c6e002c223844d05ad05ce509873f138a2a544554001942205cc0e681d1000207120e8cb87141907160b98a11039a074c50881cd1412076c0e881c483b7283c0028a0305f6188a0e9cb87141907462b88731143507360b98a11039a28345c28a0a839b2a9c50a41c5942205cc0e28a0d170a282a0e2c001038907263308a0a838b284c5088a0902e618c450d81c506b21ce45068a0f000a123c02b41c582e6284450a81c50f7a2a9c50641c59422284c50d81731412199c3358a150b2e10b4318897f0abe07145538a14838b28343ec852b0dde0efc421419b800a283a0b9ca1714361e5450581c9039a28245078173142a286c2cb842d157a284c508873f11ce285c32d8985135e286450486610a12165c473842d01d22a9c55e84d902ce28343ec81c50a161a640cd41cd941e286c0b98a150b2e28240e488e7142e0fcc216850d157a196c5054173942228240e48a1b141e001450182fb106a07340b941cf837a27ea0e6ca13141e282400286450e7219b428487cd152e165c418861e808328244738a150f9a17c402081c11181072650d8595123a283a0e2ca090fb21f6c4a6896302fd0706504862706d9052e5d28a0916820a6c0a58582837f1c445c941bd876229ba0ddca0f03a201340e241b981f613da0dbcc2d141a35243528b05149203ec0c341b5974a2eec0aa8b1a836336bc6a8842b065235940668b410a4221ec3ac41ad9766286a0d5c8e7050506a60ce80130181069e50d842512e9022619e8088834b143c56b817c83430674353418d8cc2247c37d8a15033a0632031ca13031227d42b3806280d7247452c82fb00d5067e47f8875160506765128476831b286c346850908322b7c17d83c88183286c284815c817703041438d99076202ea0b1c59702c503a650d8509085a03a20c5c2c1069505ce50d85090832247424a40579436015c01040019436000454d4163885a237a0b0ca1b05d6131a0afc1b3013502266a885211aca27ec5a08b33011102f606580bd0cd61712067c0cf0eaa0e0a0aec5df0831056e335866705b5022637489f307f202220aacba5164e28220a8c9f3030e2c7a0a6c1790601052e5e98bd1135a1b5c0c440f19c2e389c4fd8ad3053a1c34047827d011616044508e1b143203c42a089f28113386c04440f187f227ec569870d019a023c71b8e3904fa13144ac808b09d603c2058ce1d0161022605880b5011105264958a3882871b141574133872227da08acd511c2e36bc2158095076236dc1fc89fb13e6040670b8e1b016222842c0808b020221aa063c9fb053a02d45a5808f1c7e031c4354105943a21d45414103943a21d44e38a2a81d728744e388630c0103865098d711ae60354072870510b200e455640b785620e4a00ccdaf07620062054c9a90e7e27142a640a3810629da04ec90301d501b6045886a808735442158095019900663738018806f07a451a4003802e000c50a8aa7141900560b684a7093d000e00b80e11416330450a80151436391c2cb80371426324c2e680a1028635241468509008618ac4708a9b0d1a10b40158419185a375c4a484c1157a0bd426d84e5045e1d7c133828904f22eec1db8193118a19ec5a287dd00da271439f8869135222ac0c889770426196c27b89d71aba2ad45b3800311c2205c410880f109e0a1405b83030265000e5568381000617bc169810503d2042408588571c2e204c3bf86550fae310c04e864702ee1c0451e8b511b5e293459786e708222d541fc8d511aca2d0404a89fb0092028c4458a34814736646d18db713e6386c05888a10aa638ec7168e270ada0b34523839d077a143a036c01701c2286c01b8c93142617340508cc1028635241468a150b2e00540218a9b185a10b44a4850908320bd4117875f1776064c462867b168a1f74144802b0982139413c83b704ce2af43468dd711c2391c505881f12fe04546cc8c7d0abe11ac22a8e27080a321c70b8e3716aa0ca40818daf11fe218432380a905a217d42f74043943610b400b8a151436165c0a5875f1436165c26082790512285c1a3802b0aae003445a8149029a240c0ca8569080211b41bb8083137610d42118beb014606f40da804300d9053650b83471436165c0158557001a1e2a0a5c017142a286c284859703fe08042ef84188293286c216899c8287005c50d8a150b2e0e22054ca130c8e273405441298fca18fa08ac56d0a220b3421382a90c3a05c4575854881f3144c07c40c38976112c3c54015802e285450c856d0dba286c2cb84390a6e2dcc0618949002a0d6c22a8bc6820f075c3c7830081f30a2457740eb832a100419c818a81d3165c20b40e18e6a2eea056c1150af902a650986ff033607e432440a792a2024e397861a80cb008c07540398fca1fbc514402f84e200ba01bca1503ee29f2018c03f01f1005e002801710c2286c50588ff161200c450d8017029a28340028a0b11fe2184584862280632e6c21987f880330fe40744017800a005c50d8057085a15ea00bc031141a) (ReplayFast.packedGroup 6 0x28745048021141d002e0008a1d0016282450a8a0b141e0086346818c8017000450e80631c8e286c56f819d001628345058b85142e0ec46d78d9b198235245d2828f185a15f4462809b051a2eec5048a5700ea16f45a287dd080a1b9c33080550fb2008431c88e7117a021c36680d1122a17c40e08a15141e310c02d85091bae10646ae82fb156a12b402184110a42005471380c7019a2a2c70b89a7018a24644b28c95007604b407d841c802b283c28482cd0aee05d4212802d002a2a3c04881a480c72824000800b11ce283406889151416286c5c28a17076236bc6cd8cc11a922e941478c2d0afa231404d828d1776295c03a85bd168a1f7420286e7117a021c3668a15141e310c13f850900c628244738a0d0fb217c40e089151416198450d8a0f0a12310c5c28d9b198235245d2828f185a15f4462809b051a2eec52b80750b7a2d143ee840500aa008431c8a170d9a28540628e171c8e1a346eb8d5d156a019c41b8acd1752104402180191c4e0b342bb842514ea00b400a8b1480cf031470b8a1d0e7e17346a4828f0afa231404d828d0fba10141d88daf070631f40258a990652022400c81891c4e15dc29a4063992a04b46a883290a42016c6eb8d5d1aca391c0318e27018e2a2c03d80fb0295018e507857702ea027c51d822a80b7283c5c28a1506aa167444980d90219010e6168a0d06522c440dc85b08017000450e809713a6275c50a819d0f8a2824505866100aa05244738a1b0016034412c84251c4e391c0338d5d0d9a2eec6eb8daf198235245d2828f141e310c04c827f110200d428481a914b2224c49b8155169a05ac4628b9900b60bec1388265165e0eec63e84ad004216f428f826b08222d146a887dd156a359408986e700c6282433080211c4e28746a4873f018a27140788e170202010a031cc9500c62ca45a086a1012a2c1409e80c68203366c0d840c793f60a7406384ed0201025e50480010292019c5058661026a034450d84e9142a01543668bbb1bae239c6608d49174a0a3c5078c43013209fc44080350a120554261816b118a2cbc180809b0b7a0a345a287dd02a6366c20281ab033210cc5a484410996059c2ef8ba90822025c4c18ac7062e107a0d5ca09000205240338a0b0cc204d41d88daf198235245d2828f17761b345078035118a026c14688811886055459785bd168a1f7406881531b3610143738e47142a09fc02a8a1b01322d342618a1d1bae239c64a82ad065214840d58a0f0a1215dc0ba809f00f214d411541ab9c4e031c545890d0d4231f40da41999c8e22042748cc1143a03144e28e170332287439f8a4106020b34212839f0c9506667138019065231f4135415391ce28742558869100224b45a48b0e826b239c50e8a170c6221a44d4892d04be242a033c0d10fda101c50a8001143a286c274859d04b2004c12e841909c61bb4282841304a6019c1328343032a0f941f382770ace08cc1d083a5012e04d20a4c91501a1050e0a485e70e4d04d6012863281a3000406880ad98862e9461685bf141228343ec8cc11a92324c1478a130b9a02841468a0f015a231433d8b450fba36bc50a8a0b17761b343308055170a008403a8639142e366c5aa83b1080a354419486e715b6148450d8e470d1a375c6ae8d65066e368c5458115018e031471440f1943a21a44d4860d14562df2068ca0f110233046a48c93051e284c2e680a1051a310c05688c50cf62d143ee8daf142a000450e8a09141605543308b2f16aa354456d81130856286c06887d9170a008450b8d9b07620ca429080f1018a05cc70b84f70516391c3468dd713f635740cc810081e333041478a0f188602b4462867b168a35244408155165e2d5450580d1170a366c1948daf142e0ec429080011436324c50985cd01420a343ee8d5115b6044c21580f1136e1a8463e8b2881a3286c6608ba5051e283c62180ad118a19ec5a2888102aa2cbc5aa8d491926284c2e680a1051a1f746a88adb022610ac5048a0b0d9a2eec50a8001185e2d94561809501a2285c6cd8da301e20314723868d1bae0452078ca151b5e286471483910cb2375c5458e47018d034627485090cc2285450e873f11ce21a44d480791432242c3b7804680f32ecc52a819d0b8500f601e8c9c80cf28545048a1711e218c4505886908260954068807900cd010e6a4842b1aa22b6c7138daf1c2e282404a804301e218e46db85ed0d8e368c3328d9a8223286471483910031043650b83430baa283c13f8a090a12239c3198a5f117a05bc0a98157010e0d9c234846d159d037e4738ba911d612b2062ca1d134e288203dcb410bee052a010c1431411000650880010b36037c01089db143610b4504897f103e01ec2af8a1710da031434d40218042283a03dc81f142e19a44bf855f141208ec03d81108043284406f8005000206ac50d842d1576282447387cd0b36008450685f10d760bec26084db021903a609a80e88357037c00089db01be286c56c8a17000210b42cd8489141d037e000859b1422037c50d81ab085a13a45b084d8835728345048a1515f61ef436c8a16821b253407440df942a04340008a091422071406f8a130f22262c4bc87d90dea14c2086caa7141903a6086878102fd037e06f82fb142a03a450740df9412073450685f114221f6450581d101be06aa0e8c0010b36)))) (q (q (ReplayFast.packedGroup 6 0x43639f8057138a286c00089a910d20bac2bf810c819f0fe406740ad8e1202b205cc709065202e2086cbaf02d1027e077809e816f000450d84e70b3a28245088a170c62297c218842f0dda238c05b88a4819f1c2405cc07b015b023c4fd80ad10d502d66db89f3016900d650488e3006902d605c819d016102ae05a806d815202ac036409f8172027c1c88e26816f07e43f840b196961c3404780b702410236058870d0119027e05a809e81732d2c386808f04fa02de04580a9016e043442f40af942226a450486310e9a21c432e8127019d02b6088808a813f023c05480ae811b027c046827d011602b471d810d0171044e0008a0f1436284400281631429044656980a8821b04cc70b4107817a24ca080cdaf07620cc404c40e9974a0a3c50486cd003e2bf45a28b5d162212f46cd8b21170a03a207dcc7d02bd03a664a8a0d185e22042c140358cd600d206fc0970132223c19d833f04622a62069c0891b6d00a60148a1c81a3091c31d40cf941204dc57c40cd8502007c15682511982001462040cb94121f642f5409587620252063ca1d0196033a05eca0f0e6a1812046ce41011902de72087c0815b39042cc40ab9c7e0232054ce3f0f81027e70e8e2c811f391c047409b880a02aa04ccb670dcd025e37286e6812b1b94374409185ce273a044c2e71b4901e60838a0e80eb057450d403b8076286a015c02b143501ae58d8a0e80a31d34028405f803e310c3458939141e1214414804a806b00d45044057943200045078a1b0a0610942738a1b00020bac26b4041943a26a439f80ea806b17943dc402990e22cfa00fc035141d006e00f801b143205b41ec4009851215cc004400b943a269c39382dc8003002c5088001141a2e1450540019412002c000804100ae00a403585330b36286c2ca886100be283a035ca9b0053002c02b8a1100822874431806b033a00a45cb8915142501ae0058a1d00822824336806b141d015e5088041000a283a020ca1b141e28540058a11000207e402081f703e607d42ef81a9060a10cc48d4041941e142450a8001008208040ff85df00ad010650a80411426283c284800b142228744d484e90ede016c0238a1880b7168401d40419426283c2848a150016284400081f91412010410081ff0bbe015e27484dc808323c450e89a9008228745078869039201e2020ca190152242c5b18b7c8017286c508800103f228240058041142a015c50685f100b616542cd836b15e2189c3898a0f1602001202dc00b0082015c02d891d141d016e5088a09142a19b4473842d0002283c284800508320bec0fd8a0309b2284c5048a0d0be228443e6800103f2136c4a680e90f021e4c08f81250f520fea02bca090082285402d800b000207e450780750b2a015a03aca9b0015016e0208a11142a001450740418016000453881ff040203045074021941e0ea41d681d7016d002e508800103f2282450e805b11ce002c43a804100b628740058a09004206741bc8a0a8043008400081f503e603045074041942a19b44ed87cd059e283c255862100be0d4c0208a0c8043016c50e800b10ea28445048a130c8a008450a866d13b61f344a28b01023a2042010c00b0042282a00cc19b1429002e005891500b6282450586cd1776285c3c483b11b5e375c6cd8a11000235245d2828f141e310c2848005006a055450a8cc1118a24e45368075105e026c2de8c7d1c4e014c1468b4512fa08343ee8207192a10146548c9d00c61b9c54c86a11aa20ca4561807b1516391c063400b99262e941478a11142617340508d49001600045058a09033a1d3c1278cc1051a090c02d866100aa1b345dd8a171bae366c5078c43015a142401a8155144623141e08939168a2d543ee8329080a006450e805b1412282c6a48a1100160004509819d0e9e093c6608bbb174a1b3450780351886055449c8b551b36324c14785cd01420a3446283c1168a1f742028329015a090c2848a2309d2164c2c688e71bae285c21282cd0ac2132c08384ad1752124406f88050af2016404480910916121c029835f02b218ca048ce17142e067472381108033286471380c50986385c7238018811328740a1853c8017285c02d800b142628745048a0b1aba1b345dd8dd71b36284400081f91a922e941478a0f1886001401a8155142a330405688c5078207c449c8b4516aa1f7455a8d51080a35940448a11141e001401d80ac811328645be89c5008e0b844d180e11682368c72381148017284450980c514322824507800b007602b2038c2f900e2177a03dcdaf07621482005c00b0009016e17b8a11000207e4504807b01120b3c507850900b6282a044ca150d1a283a03dca1100f60014507407b942a1a34507407180e210ea03aca6d117620ba033cba51412282c5dd86cd0d21018e6218a0f1412282c36681b48087287402186088003000450d400b943a269c3a389db11ce21d405e83ed074e180444d80508003000450e800b13b628244738a0f00c6019c50887cd0e8e001443a82cf005a017c53381c080cf283c504800b0002287428482f714221d1c00282cf00b6282a031ca0f1412002c3368001143a276c4738a190a0628443a3800510ea0b3c2e18a0b00b7287400289db078e0de40cf86c301a620c44ef400b80162842021cae10c0100ee21287c4805b287405e87b48043) (q (ReplayFast.packedGroup 6 0x30b45068c7d02ae1dec6ae873f0afe26843be806d1b36375c6a4808f1c2e17345dd8017198223f402f8ba700ca037407180e70dfe102c04383b11b5e1cd40af828d0366064c4208b450fba1c641fc8a1b056e11842e78b690096389c051408786e2021c2e580a705bd028e54c80b880cb0ec46d7873502be0a340d9819310822d143ee871907f22ad40c386ad1622012c03d8a9913f6223c0324063800628744e28a1b0b42180c219873f0afe26844d187890a12004c03e8a0b0bbe18cc27f806309ae060402989f9141a136c16d8131007e01a425a87650ece185204fc01300fa005c49e81f30181023e50580130006286c00b85090d1a028c2d0808b927a10640f981f50bbd01965c6808a8077389c00f40138006284c032808f18fa000c50e8a0b14260194062868d0146274c50d85a100ce366c6eb8509002e33045dd8c43020e19ec5a28735017a07c46a487dd001a385c4e2873f0b9a324c3fb8a9907560ca404f803b0f8a2df400982630352389c21782e109fe092c02e80e104ae1ff41338289064e05dc0dd8d5d111e012428a8448813f284c00180c50d1a375c6a4801719822eec50580651886041c33d8b450b9a324c05e87f715320eac50e8173031a2e9c6168b5101521a84123809100ce366c06881bd13f6385c39a81f10fba02541fc8a1b0b42027c0df8a130b9a324c50581731776310c6168b5101521a846a48d5d036e2c1407286ce8147287443a8751018e248c5284067943a21d44e2873f05fa23843a080a505b5019650980650053000c50d84e707ea287428482eb0e4200cc01485d50146011a032cc7d0006286c03285a1015622040568d5d19262eec39a8a130b9a028400b8cc11a920a3450e873f00da366c2ce8dd7076236bc0628e17141605cc0d9867b168a1f7438c83f90fee2a64194888f00ce01ec0c889fb0812054404540ad97761cd462187b2815735746498bbb0e6a284c2e680a1002e33046a4828d0006287439f8a1b00ca16840368d9b0b3a375c1d88daf018a385c5058a0d185a06440c988c507822d143ee871907f2019c54c8c7d0fed019e50e8a130e7e01b46cd83b11b5e031470b89c502e60ca4447807b13f6022c4f98db7163a05e406a80e109ee019c4d0863d03b2389a032c6a70d1a324c5dd87351426173405080171982352414683b11b5e286c00180c5001a385c50e89c50e7e282c6eb8065035a389c6ae80f10f121f145be8a590026366c02382e105f213fc0cb855f1346038445987fd0dc631f4144871903660fe433d8b45156a2c4403d89fb0186007a032cdd719262eec39a8a130b9a028400b8cc11a920a341d88daf0006031470b8a1d0e7e28346168193118a0f045a287dd015601b46cd871907f2357463e87f7153201946218b50815735246498bbb0e6a284c2e680a1002e33041468c2d032623141e08b450fba000c50e8a0d0322375c1d88daf138a1cfc5058a1b0a12106417d8c7d0fee2a641d58d5d111e025c05684db05fe1dbc713804705c226a407080aa815b284c0628e17076236bc6a48c930e6a1734050828d185a064c46283c1168a1f7463e87f715320eac447809707f228744eb8a0d138a1cfc6218b5100ca366c4d4862b006e0b6c16e4065911e0ec46d7833d00f627ec04f89f31b6e2c74032863a8157366c00840a99776282c594842100d5023e50d85090e4206842198104806f23840c885e9050a1fd444580368117286c05880ef1c4e0e44055406d943a21a45ca4067943603142618e17003d018e2ef8b4880bf25ac3ff85c480af2b041188235060212dc15b82c1066a0b9201ac1bd004e00d202acd49142617346eb8c93076236bc50d896d01420a340d9867b168a1f740288719019d01465888d5d156900b602b8a1b00aa165c50e85a1000a28442ce87511412056c43a802d0bae227c028405580021a9c5074049812a0fe458e81cf003d00d61fc80ac805310cc26b401f95a6012403640199c4e00461d88daf097a01ec4fd829d163a02d2002cba5051e2eec5048a0b0d9a007c462800114360bac1988d5d022628746d78057142231f442080190cc200442e680c51c2e283c0028509065e3304086851f168a285c6cd86e307621c6402f8a99067a01ec145868d034e375c71389fb15a603f4047886b011602a402a84c28023282450586610226284463e8ba5051e2eec366801f118a000450d82eb066235746d78a13192a1fdc0088a0f000a14241978cc10a3e1b8c01483b1006a375c033819d0f7a01546cd8b4d0e322a64621806301d21a8403d8b2113f62c7414e8db713e60452033ca1b141e142400082eb083100d65058a130022283c01480011422286c00c850905d6167417480d901ae29fa014ca11000a28243ec86610226287400c8001142e238c4348035135218c450080cb015e05ec05b81a1025500465d28bbb1412282c366801f18fa32543fb8a130cc2044c5088019051e23144208a1f0002286c17583311aba36bc5068c2f00ce09d414887e1141e0014284832f1692220466080cd16ba00441d88101022206742ce8dd70052366c19e807b13f60a7402a8b4d0d422c8458e8db713e6045605881a71c4d00a60898a1d141221a401483110b8904460008a0d0a32283a008c113143a000450d8a0d141200643308a17002204440ce859d107a11fa088c5190001) (ReplayFast.packedGroup 6 0xca454c87f7188602f2010ca130b9a2eec39a8c930142005c660800f1432013c6a4828d0722286c21282cd0762000c50e873f1bae140c7148c7d036619ec5a287dd0066005402c805d001e286c50c84250a0600341668003143a284c39f80231c2e269c16e8579138e12744c18a8f09420c64206802080470bec0078a19009e352450985cd17761cd464980a1002e3304146801518fa06cc33d8b450fba017450d84250a0622741c883b10006287439f8dd71c52008c6d7830d006a008c00a8c7d00b2017404180bf001e286c50c8503059a1094171889d0722013c0018a1d14261cfc7148a0b002e33042d08adf00b600ac61680551b3626a448280f91306257c1b48301075212b4412888c806b0c146cd871907f2007c4fd807b06522a643fb8c43017900ce20c84d714aa16846168105060a064c6d78d9b0fee1c6454c832900f627ec14e801f1c2e269c22d8a730939008e0078a19009e352450985cd17761cd464980a1002e3304146801518fa06cc33d8b450fba017450d84250a0622741c883b10006287439f8dd71c52282c4e3818d05fa041416e8ba71b36016c2af8c2d1362064c09f87f70d222a6400cc6a10652034401a401594361e240078a19084a00341668003143a284c39f8503002e00642d08593060a005470b89a70a7a29cc11f8907093a01cc250846308be13fc3c5826104f2096a00ac003143a284c39f8a1b003216841828d9b002a36bc2e68bbb0e6a324c05080171982003c50c804f1a920a341c883b11bae38a4019803b14361e2400a8a13003216840018a1d0e7e0c1401984ff1b36003c50c8503084a22741c8804f1c52005c660834900fe012c50d8003143a284c39f80190b420c1400a800f1432140c212889d06920c34011404b8eb229546168c7d00a900ee2ef8a55185a064c46283c1168a1f7438c83f9003e27ec03d8329153231f43fb40339b36003c50d8a19084a140c44e8391009e000c50e8a130e7e38a400b8cc1053205c424d843d18fa241c616845d08c215e402a843f02f22e2a014c279013a0ac2011cd9b1b5e284c2e68bbb0e6a324c05080171982003c50c804f1a920a3450d83910762375c714800318fa06cc33d8b450fba1c641fc801f13f601ec5888d5d156900660078a1b1432140c166842505c6003400180170ebe1364015827905120ac448181950802006450e873f01060d24464839713520b7200cc0750532116421e40159436003c50c8425001a0b340018a1d14261cfc2818a0b002e271c32382fd020a0b742d0855f0ebe1364015864904f20a240bb8195120e1264009c3950231003e007801300fa286c284872100661752007cd49001d00464348b36801f286c0068bbb0e6a00a407d801719820a3464a80131416000c50e868d007216842c980231b5e0ec403e87890022003c0f9816f159631f45068c2d0366064c3cd87f7168a1f746ae8ab501be00644348d9b0029006650d80130006282c346801700721684011807d002205bc3c481f3001e2b2c5068cc1177600a4616800d0b2635741d88daf192a31f40c987f70e6a03ec14681b30f362d143ee8ab501be06140128d9b002b1cd450d8c7d0366064c3cd8b45156a10c43bd850904fe310c2ec8b5100de223c3468dd714361424194807b13f60a7401d8a1b061e0c646b88015003100ee26b847108b2385c71b8b690075009650e806d0e9a2b92011ca1d0df619dc02540119aba286c00b80130072164c2d0868d1bae1424006802904fe2eec5058003143a330403e87890bbe18cc27f818100a600944fc88cd141a30b4025801110d207846cd860b00462e9c07a80f7072d004650d801300fa18cc0c08017007216843468a0b000628740088d9b11c201b432d8835148900466ae8017198200a464a8013143609fc3c484ff18fa2eec03e863300a6177c4668c2d03261fdc00680390b26009428483210022015c199823480232a64447800314161a342d0818100960ec400b8cc10e6a31f40d98c2d03261e6c5a28ab5192a1fdc07d828d0fba36bc06f8a0d143618cc02987891bae14240018415026201dc0118e27174e004447387d91ae6061c32d86f503aa20e41f0402387621cd463e81b303261e6c5a28ab5192a1fdc07d828d0fba36bc06f8a1b0f12310c20a807716a2389c0378329111e01ec00889fb0676008c072829d0162015c09f851b13e608b42dd80d28097287443a86fb0cea1ed201cca1b0a12022a014c0290006287439f8a1b013e168403685930b3a352404780c5001a385c2e6801304fe2eec50580171982142401c81e110fe21f40258185086207cc0b781570882283461683670396182c6ae805f0822062c1d28ac702fa293c2b3820b062e021444180b309ae0fc409d88a680bf31f446c8d9b1bae0c2c5e78ba711d2019447983970abe08f2025c003143a078450d85090026023c03e800d04fe18cc02981cb0c16086c11089828073286c2848003143a1cfc04f85a100da366c2ce8dd71a92023c0628e17138a1734009827f1776282c00b8cc10afe180c06389a3134210cc49188d90bae240447d8d5d00c607cc0b7815718fa11045068c2d009612bc2b780690c822e9c3b181c700ca075437f861b0f1a254401c404b813e282c50d85a10b3a000c50e89c50c06248c06388d90bae240447d8063018a10cc00981f30882))) (q (q (ReplayFast.packedGroup 6 0x360068611143500360078a19001a15dc03e817504fe286c45d843a801b003c50c82cd00062874509873f1436140c50584250f12004c01180151242006450d8a19084a140c44e800d143a0bec2ef829902e2116c231845f08ca241c5d5876f0ce215cc2978011048601e444440198832135c2d0845b053212740b2857903020d3c02140158046004c50985cd17761cd464980a1002e33040078a19009e35241468a1b0a060b3421282e30f1222741c8800d0762000c50e873f1bae38a45058e170042106426b8a550b42164c26d84df185a00540c988c507822d143ee801900521434017819318fa1fda017ca990066366c315893f00220d8c1b08ae50af220d40c2811d093a13fc0b287570282014c01780fe8053000c00b8cc114162eec0078a191c520ec450d87890046385c281802108322954616800d084a227416682e309ae137c00a80190e6a064c46283c1168a136c2c985a100262874509873f0b9a324c6eb802910d218ac49f8ae50af2061408b811d0972127430984ff02ca0504200804513f2229c41282b102fa00fc59c81de8053013c6a4873501420a343ee8a55185a064c1c883b11b3600cc54c8c7d0fed00660278d491426173439a8c9301420a340c988c507822d143ee8a1b0b420e4450e8dd7031a01045d38d9b007a0a0463e8a9900d60062010ce170046284c2e68bbb0e6a324c05080171982003c50c804f1a920a3450d842507220ec46eb8e291416000c50e82fb0bbe05c463e8907036619ec5a287dd0052003c50c804f1a92284c2e68bbb0e6a324c050801719820a3450d80230bbe31f40d9867b168a1f740068503053210940b889070ae605040c282fb00260e441d88dd71c52282c0018a1d13ae1dbc02d84db141a30b40c987f7153200841ca80331b3623843158363006e0d840bd812f0a7e00c44234021801e28640278d49002e33045dd87351436008c2ef8c7d036619ec5a28a130b9a324c0018a1d00b630b40c987f715320eac50685030532004c3b7845708aa136c4eb80a1051a1f740068425113a0b3417184a1002a061417d83910762375c7148a0b006a000c50e8dd7141606345d38020806b36bc01a862b006e05ec097853f174e1a4435082470122025c0674035801e38a400b8cc10006366c444814d00a900a60088d9b0052310c05e40298fee2a640198395143600340078a190a060a642128171120e15cc0a084a1059a0b8c0018a1d141621d447e80f3009a00a438140339b5e286c38c8329019d008e0098a1b001e2864212804f0a06000c50e818301060d2401a84d714aa136c50680231c2e1c9c495846b08de00ca011c00f1432013c6a48a130b9a2eec39a8c930142005c660828d006a29546168193118a0f045a287dd1436140c21284d709be136c20c85930b420d2404180bf0306004c16682e3113a0e440068003143a1cfc6eb8e29141600ec0078a19009e352450985cd17761cd464980a1002e3304146803514aa30b40c988c507822d143ee8a1b001a1094281889d059a0b8c26b84df002a283420c85a10692060c00983910006287439f8dd71c52282c43a89c70c8e063401180410efa2e9c2578d9b136200f41408d5d02362a6455a888f01b6194c0248791030d00ee01d8869127e2b942bc811d09721274309875708022094158806104b60da42a2403b9b5e286c1d88cc11b361c641fc801f13f601ec1948a9918fa1fda01ac3490106060c009800f1436286428182cd084a0b8c44e804f001a282c0018a1d05f600ec39389291256012c49589290ede016c01a404b8022012c2c9805703860d2404180bf001a17a4142884b11d20e5c44183010752075c1a0888d071e209202bca0d04c62dac180839711d20fc459a8b46809713643e2803480770bec1a48a130b9a2eec39a8c930142005c660800f1432013c6a4828d14361094281889d07220ec46eb8e291416000c50e8e17004636bc186803b1b5e1cd464980a1198228640278d49051a286c1c883b11bae38a402d8c2d18fa064c0d983c10fee2d1454c87dd075602641fc801f13f601ec25e8d5d111d00ee0088d9b18fa06cc33d8b450fba1c641fc801f13f601ec5888d5d156900d6235846f141a00ce4d5828480470d2404180bf001e286c50c84250a06227400682cd00062874509873f1bae282c43a89c7031a2e9c010801111fa1df41cb8081070e0e341d48261145e128c24e4021801e28640278d49142617345dd87351926028400b8cc1051a31f40d9867b168a1f740018a1b0a060b3421282e3113a0e4400683b11c52168402d802b185a064c3fb8a990756005434886a1048e024404a83f9003e27ec5378089142617346498bbb185a1a443508c431aba06da00aca19027e13f40a340139436003c50c8425059a000c50e8a130e7e140c00a80210026385c4d382dd0af201c424e845b09ad004e0078a13143600540108023143628642128003143a1cfc28189c705fa041416e85a10abe1fcc26c807500e20a641c6801280472eec00b8cc1001a000c6eb80231436286428182cd084a0b8c1c8804f143a284c39f8e290b422b7c4e989d700b61fcc61680710ae6241463e89a91342366c003805480472874509873f060a366c6d785cd0e6a324c0508a19009e35241468a1b07220ec47148c7d036619ec5a287dd0e320fe400f89fb00f6) (ReplayFast.packedGroup 5 0x26a400488e11036031450c85030e7e2eac55e81ad003a04e44b38a0d050a1e4437b8833029e0644393800b104e256c1be40079436001c0018a1d001a285c4d4800912e9001e3468006801310cc2128a42800f31f40018a1d0e7e003450b89a91b32286c00b8cc110d200242d085930b1a040c476857f00da36bc2198579138226e450c8e290a0635741668915120e0b8c24b8177000e246c17d80111415001e25084a90722375c6a48e17143628745068c2d032225b40d9815f051a19ec0038b450dc6014404d83f9003e27ec2908885012606ba004c00d142e000c50e89a90012286402384330f8a005c01c8003143a003450b89a9001228640238433157a389c0078daf11c221a470b8d991436005c6608d5d0982136c4108a0b143a26a439f8a0d0c5e0e0426d8d4918fa30b44b6815f051a06cc33d8b450fba324c03689d713a6375c2e68173188613dc367817f0f66014441687f7013607a454c83f903ca223c087863117762c746e28ba71b6e14840d180bb16be0232004c00f1b5e003450b88e1000628744348dd71a92385c63e873f0b9a26a46cc8a1b002e330421281ad17562af40158a0d185a136c27281910c5e25b441081b302be0a3400980bf0cfa03245058bbb11ae35744eb8193082200e42da88410012324c5a287f70fba2ad454c84ef01360fe400a89c5143a1cfc4d481d902e605fc41681e912ad00561c88a1b0a0636bc70b8e290036007c4fd8521076e0eec0268b708027352400b8cc118fa06b4616896d02be0a340d9800d1436109455e8003143a285c4d488e110d22eac26d88210e7e2834317819109ca00ac1c8800f1b5e375c70b85cd1b32357401c8c930cf62d143ee8ab5002a352400b8cc118fa25b40af828d0fba00340018a1d142e26a447088691436136c4108daf1bae1cfc6cc8271028a13dc0bf8051105a026c42d810b10ae04241fc8a0b1b5e375c50e873f1352286c00889d703d21944094810f0a4e0df40c7852100260b7200ac25714162eec1338279051200440c983b713ae1fdc38c8a9907f213bc29089fb003e38a44e281d9155a221c0f4882c802724c44fd8e29003d003e0068a1700062874434873f1352286c4e38baf0f8a000c50e800d142e21a44708a1b0e7e26a44e38baf157a003c00980170072286c0018a1d001a285c434873f1352271c5d787f30722140c6a48017198231f4616896d02be0a340d980eb13ae274c2e48dd71c2e17346cc8c930cf62d143ee8d5d156a282c0338e29003615f43fb8a9909de223c01383f9003e27ec5378b1d1ae235cc0c3830f03d205140918a8d110d004e50c80671415003e33e84031415)) (q (ReplayFast.packedGroup 2 0x283a001ca0f0d1a286c00485a1000e284c0068003142d00260038a13002e00e2001c003143a21a448a8a0b00da1d2c01240078d1a000c0038009018a069c50c4009800e000c50e800d142e21a44d481e30aca2a94470881b143a21a439f89a9143600242d088ed115224a441b892d01da211a004ca1b143a) (ReplayFast.packedGroup 1 0x50880031436283c2848005000e2a5c3908000800f00140b08000800b001c50e87470002283c0028a1b059e25d2003c02d1429000e0018a15002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008006000000040000000000000000020008080000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008006000000040000000000000000020008080000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008006000000040000000000000000020008080000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 79, 87, 101, 174, 205, 206, 219, 234] 0x40008006000000040000000000000000020008080000010040040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
