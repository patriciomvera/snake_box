import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x105603262))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023fc608bf)) (leaf 0x3a05c0b015229852088))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x1a625c49883) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd9dac248)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc257d23c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x9a11406805)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12b8a6)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10f617268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11b886)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2023e4788c1)) (.fork (leaf 0x1b226444819) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe35bf24e)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1f23a46c879)) (.fork (leaf 0x12e23c44887) (leaf 0x128649490))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd0599244)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1021fc2083f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xf95eb3d4)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 5 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 9 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 20 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f63ac718cb)) (.fork (leaf 0xf21dc3a859) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb155b2b4)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12689c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021fc30841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423845) (leaf 0xc958b240)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13225c0c817)) (.fork (leaf 0x1c62cc528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xf45e13c0)) (leaf 0x1111d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xbc5712e0)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x7e07c)) (.fork (leaf 0x1422744d81d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe8dca252)) (leaf 0x1e234464891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x107151) (leaf 0xd55a3246)) (leaf 0x1822c450841))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ce2a453827) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xfe5f525e)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 19 4 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 16 2 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1f23a4648a9)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023f4788ed)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16a25449885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xdbdb035e)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca13422805) (leaf 0xc5d84306)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422744c891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xf1ddc3b6)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1021f43d875) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xba56d2d8)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x60040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1458da))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xe65c5250)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x19226444885) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd2d9e33a)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfbdf03de)) (leaf 0x1ca38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 6 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 18 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 21 5 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1f21e43a859) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb4561234)) (leaf 0x1822c454831))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1b22844c895) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe05b9370)) (leaf 0x1b632c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23dc7a879)) (.fork (leaf 0x14624c41803) (leaf 0x124e42482))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xccd92242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf75e725a)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xbf57723a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1201c02803)) (.fork (leaf 0x1ba2844e88d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xec5d1254)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x19a2b446885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd7da8248)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x16a2944a885)) (.fork (leaf 0x1622a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x101dfc260)) (leaf 0x1ee39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23c4748c9)) (.fork (leaf 0xfe1e43b867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4688cd)) (leaf 0x1762ac5188b))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1a62cc49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xdadae24a)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0x11d633270))) (.fork (.fork (leaf 0xca12422805) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x11e22c0780b)) (.fork (leaf 0x14227c4d88f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xf0dda256)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xb85692d0)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4e01c)) (.fork (leaf 0x1762744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1288a0)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15226444887) (leaf 0x12964b494))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660dc19813) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xfadee3da)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 89] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 3 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1f21e43b859) (leaf 0x10be10266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb355f2bc)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1b22844c897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215424819) (leaf 0xdf5b724c)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1181f7)) (.fork (leaf 0x1021e430841) (leaf 0x13a844))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xf5de4258)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x2023c4748d1)) (.fork (leaf 0xfa1d43685d) (leaf 0x11662526c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x11d80a)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xeadce252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x19a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd65a5246)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec3e87b)) (.fork (leaf 0x15229c52889) (leaf 0x158900))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1005f925e)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 22 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x119802)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16a2744a885) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xdcdb2362)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1021fc3e861) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xc7d8830e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3a06c0a813)) (.fork (leaf 0x1822844e821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0xf35df258)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1e23bc768e9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xbb56f238)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1922a448889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f23643c859)) (.fork (leaf 0x16e2a453887) (leaf 0x15687c))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xfcdf23e2)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 12 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3c4768ad)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb5d642c6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023fc788c1)) (.fork (leaf 0x1b22644a819) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12789e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3105209411021441004) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xced96242)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1822c420831)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf85e925a)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xc157b2f4)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x9211404805)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xeddd4254)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x2023f47687d)) (.fork (leaf 0x1a625c4a893) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd8daa248)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x103e00260)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [24, 32, 88, 96] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4688c9)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12581a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1f23d45a875)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x138840))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xb21240c809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xf05d9256)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1f61f43d83b) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xb7d68236)) (leaf 0x16a2cc51893))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023e460881)) (.fork (leaf 0x17627c4e89b) (leaf 0x144858))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x14e25c47887) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xd159b244)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x19231c24847)) (.fork (leaf 0x1ca2a452885) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xfa5ed25c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 21 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1d638c658ab)) (.fork (leaf 0x1f22043c877) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb255d2b8)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdedb624c)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1021f43c841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14226410819)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xf4de23c2)) (leaf 0x1f63746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1021f43a86d) (leaf 0x115623444))) (.fork (.fork (leaf 0x1821041e821) (leaf 0xbd5732e4)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ba2744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xe9dcc252)) (leaf 0x3a0380688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15626c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4246)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1021f43c875)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0xff5f725e)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 19 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 10 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 22 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f63b4758e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x2023f47c8f5)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x16a2644a885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xdc5b1360)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xca15422805) (leaf 0xc6d8630a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x19e23c2780f)) (.fork (leaf 0x1422744c821) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12c828)) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1fa2043e87b) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x11c888)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc3)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe75c7250)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x15222442809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1b634c2d853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1f21e434859) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb4d622c2)) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1b22644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xe0dba372)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023e47b879)) (.fork (leaf 0x3105209411822042804) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x820f41882d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xf7de825a)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc057923a)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10a20c02803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xecdd23a2)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x14224447889) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd85a9248)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x2bb))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x102dfe260)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 23 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f23c474869)) (.fork (leaf 0xfe1e43b837) (leaf 0x132834))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f23dc6c8d7)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16a2644a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xdb5af35c)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34466))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xc4581300)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xba1340e80d)) (.fork (leaf 0x14227c4e899) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xf15db256)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb956b2d4)) (leaf 0x1762cc51893))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x5b036)) (.fork (leaf 0x1762744d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x15224444885) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd259d338)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xc21742884d)) (.fork (leaf 0x1ca2d452885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xfb5ef3dc)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [107, 108, 123, 124] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 12 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 18 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 2 5 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 21 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1f22043c875) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x11a884)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1b22644b819) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xdfdb836e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x14622c42883) (leaf 0x124641274))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x10218420821)) (.fork (leaf 0x1c62cc51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12d8aa)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x400788ec1d034058070)) (.fork (leaf 0xfa1d42e83d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18220420831) (leaf 0xbe57523a)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1ba2844e895) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x110a1f)) (.fork (leaf 0x19a27446885) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x124898)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19231444885)) (.fork (leaf 0x1622a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1308b0)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [58, 46, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1de3ac718cb)) (.fork (leaf 0x108177) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb0559232)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xdd5b3364)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021fc3c861) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xce12423807) (leaf 0x120810)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1322540c815)) (.fork (leaf 0x1c629c528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xf3de03be)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc768b1)) (.fork (leaf 0xfa1ec3685d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1821041f831) (leaf 0xbbd702de)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x73)) (.fork (leaf 0x1422744d88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x129822)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xd4da2246)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1021fc3085f)) (.fork (leaf 0x16e2a453827) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 0 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1f43d83b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xb6d662ca)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x2023f47c8c1)) (.fork (leaf 0x14226444819) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xe25bd24e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1f23d4748d9)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x122814)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x820fc1e83b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf8dea25a)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11e88c)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3a05406805)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xeedd63aa)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd95ab248)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x17e2ec5b8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1318b2)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x105603404))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1a2334648c5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd9dac356)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x11e21c07807)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14b866))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xefdd8256)) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1da394668ad)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb7567236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023e478881)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xe3dc024e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x14e23c44887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd0d9a244)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xa213424845)) (.fork (leaf 0x16a2a452825) (leaf 0x153876))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12e8ac)) (leaf 0x1fa3746685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 11 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1f21e43b875) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x16e25c49817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xde5b524c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1021f43c861) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd214424845) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc216410819)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xf4de2258)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1821041e831) (leaf 0xbcd722e2)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7f07e)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe95cb252)) (leaf 0x1e234464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13623c4688b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd55a3344)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d638c35863)) (.fork (leaf 0x16e29c51827) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfedf625e)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 13 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 10 5 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1de3b4758e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023fc788ef)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16a2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xc6585308)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x15e23c1780f)) (.fork (leaf 0x1822844e899) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd3b8)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11c808)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x43)) (.fork (leaf 0x1762744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe6dc6250)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1922a444885) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x15229c51827) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xfc5f125c)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 18 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1f22043c859) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb45612c0)) (leaf 0x1e22c454831))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1422644a819) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xe0dba24c)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x2023e47b8d9)) (.fork (leaf 0x18a25444885) (leaf 0x125643274))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x15229451885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xd219431845) (leaf 0xf75e73cc)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1fa1f43685d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xbfd7823a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2a04c02803)) (.fork (leaf 0x1422744681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xecdd2254)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xd7da834e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1d232454889)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x1025fd260)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 20 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 4 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 11 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 23 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23c4748a9)) (.fork (leaf 0xfe1e43b857) (leaf 0x107607262))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b46e8cd)) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdb5af24a)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xc458123c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xf0dda3b2)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb8d6a2d2)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x54028)) (.fork (leaf 0x13a26c4981b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe55c3250)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1922a444887) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xd259d244)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x19a32c2684b)) (.fork (leaf 0x16a2b452825) (leaf 0x154878))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef25c)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 2 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 15 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a869) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x11a804)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1b22644b889) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdfdb824c)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x2023e47b8f5)) (.fork (leaf 0x14621c42883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1422741081d)) (.fork (leaf 0x1c62ac51883) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12d82a)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x18210418821) (leaf 0x11d88a)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x10f1fb)) (.fork (leaf 0x15a27446885) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd65a5348)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x15229444885)) (.fork (leaf 0x1d22a4538a5) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x130830)) (leaf 0x1de39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x119882)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x13a25442815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b324a)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc3e841) (leaf 0x139842))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xc8589310)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1a624c29813)) (.fork (leaf 0x1822844c821) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xf3de0258)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1fa1f43d875) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbbd70238)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x78070)) (.fork (leaf 0x1422744d895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe7dc838e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1922a44c889) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd45a1340)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1021f43085d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12f82e)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 12 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 3 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 10 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1fa3c47686d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb65652c8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1b22844c889) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xe1dbc24e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2023e47a879)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xcf597242)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfa1d41e835)) (.fork (leaf 0x15a2a452885) (leaf 0x152874))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf85e93d0)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11e80c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x11221404805)) (.fork (leaf 0x1ba2744681d) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xee5d5254)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1a626c4a893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd8daa352)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x63e))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x131832)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 14 2 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 20 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 17 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 11 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10c175) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a46c8c9)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12589a)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xc3d8023c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1322240c809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xf05d93b0)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xb8569236)) (leaf 0x16a2cc49833))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x42004)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x128820)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15222443885) (leaf 0x12964b276))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc216428849)) (.fork (leaf 0x16a2b452885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xfadee25c)) (leaf 0x1fa3744e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(bitC h 12 0 3 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1f21e43b869) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xb2d5e2ba)) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb636a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x112a23)) (.fork (leaf 0x1021f430841) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c629c51883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf55e3258)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023c4768b1)) (.fork (leaf 0x1fa2043e83d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13a26c4a81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xea5cd252)) (leaf 0x1121d1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x19a2744688b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xd5da4346)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1021fc3e87b)) (.fork (leaf 0x1622a4538a5) (leaf 0x158880))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0xffdf825e)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 13 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 39 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 10 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 22 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1da3ac718cb)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023fc7c8f7)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1aa2d44c895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758730c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3205c0a813)) (.fork (leaf 0x1822844e891) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12c8a8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3c47786f)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbad6e238)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x64048)) (.fork (leaf 0x17626c4981b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe75c738c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x15226448889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd3da0246)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1021e430859)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xfcdf225c)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 10 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 21 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb55632c4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x13225444819) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12781e)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3105209411821441004) (leaf 0x126645274))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xce595242)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xfa1b41e82d)) (.fork (leaf 0x16a29451885) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xf7de83ce)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1378be))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3205404805)) (.fork (leaf 0x13a2544681d) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xed5d3254)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1a22844888f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd85a9350)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1422744c895)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x1035ff260)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 20 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 11 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 23 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23a4648a9)) (.fork (leaf 0xf21dc33857) (leaf 0x108609264))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023e4788e9)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x16a2744a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdbdb024a)) (leaf 0x1b2344648c7)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12223c0880f)) (.fork (leaf 0x1822844f89d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xf15db3b4)) (leaf 0x1b235c64899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x10317b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb9d6c2d6)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x5d03a)) (.fork (leaf 0x1b62744d88b) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe5dc4386)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15226444885) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd2d9e244)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xfa1b42e84d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfbdf025c)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 18 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 2 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1f21e43a869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb3d60234)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1422644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc216424819) (leaf 0xe05b924c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x14624c42883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x121892)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c628c31823)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xf6de625a)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18220420821) (leaf 0xbed7623a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x13a2344280d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd75a7248)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x19a31446885)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))) (.fork (.fork (leaf 0x108a0f) (leaf 0x1015fb260)) (leaf 0x1ee39c718c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 20 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 4 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 11 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 23 2 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021e43b875) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb0d5a2b2)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fe3bc5f87f)) (.fork (leaf 0x16e2644b893) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3dc73877)) (.fork (leaf 0x1021fc3c841) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x120890)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62ac528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xf45e1258)) (leaf 0x3b03806c8d61a83204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xbc571238)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xf3)) (.fork (leaf 0x1ba2844e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1298a2)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x19226444809) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xd4da2342)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c32863)) (.fork (leaf 0x15229c43827) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xfddf425e)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 123 [127, 115, 59] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 19 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 3 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 10 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23b45686d)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x134838))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x2023f4788c1)) (.fork (leaf 0x1b22844c819) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xe2dbe24e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23d474879)) (.fork (leaf 0x11e22443883) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x122894)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x16a2a452885) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf8dea3d2)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc1d7c23c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x5a09406805)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12b826)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1a626c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd95ab354)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3dc5f8b7)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x104e02262)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 20 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 11 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 24 2 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x296c52e8a5314aa29145188a2b12f628b27e1cfc31f723ef47e08fb31c1e2c747038afd16362c1c5828a85152e2a9c55b8acd15ce2b1c5648abd157e2ad45528a95150629ec53e810d0ac62522703cfc11f6a3e1c7dc8fbd1c1e3ecc7db8e071f762b2c52d8ae514e22bfc5428ae1152e2b1c5538ab69f833f047d98ab89f833f047078aa89f833ef47e08a989f7b3ee47de8a889f733ee47c38a729f733ed47dc8a609f6b3e147da8a469f0b28fc7c28a409f773eec5764fc39f863ecc7078fc11f7a3e1c7dc8b0116062bb47db8ae51c0e2b2c55c8aa915322a245398a5f1f77294c4c38a549c0f2bb455e899d157d3ede5768ad313422b527e1cfc31f7a3f047d98e0f1f0e3ed45748aeb15a62b547db8a7315122a645548ab915962b3455e8ab7154e2a5c5428a711c0e291c52d80d314a5381e51f8e0714813ede7dc8fb514be298452a8a471d9229027e1cfc31f66383c7e08fbd1f0e3ee47da8fb1159e2b4455e8ab915522a645438a8914f629cc52f8a6114a6292400e8a2b14613ef67c38fbd14e93e1e5348f8714d53f0e7d98fc315753ece5568f91155d3f0e7078fc31555383e54e8f89153d3f0e7e08fc315353f067e08fbd15162a3453d8a7514d2383c5354fc39f863f045474fc39f863ecc53c4fc39f863edc5334fc39f863eec5284fc39f863efc51e4fc39bf237dc5144fc19f663ef453b4fb39f6e3ecc5324fb79f763edc5274fbb9f7e3eec51d4fbf9bee37d45134fbd9f663ee45314fb39f6e3ecc5264fb79f763edc51c4fbb9bea37cc5124fb99f663ed45254fb39f6e3ecc51b4fb79be637c45114fb59f663ec451a4fb39be237bc5104fb19bde37b450f4fad9f5a36e27d7cdb71f5b25746da4fa19f42329a7d5cfa119493ea67d08ca29f4f3e846504fa59f42327a7d1cc9d1f43254c64d4f9f8012278c0054f9d801227840054f9b8012277c0054f99800a27540034f97800a274c0034f95800a27440034f93801226bc0054f91800a266c0034f8f800226540014f8d8002264c0014f8b800226440014f898002263c0014f87800226240014f858002260c0014f8392be25544b74f8192ba254c4b64f7f92aa257c4b54f7d92a625744b44f7b904a002a7bcc82300153dde410800a9eeb207c0054f73903a002a7b8c81b00153dbe40c800a9edb205c0054f6b902a002a7b4c81300153d9e3f8800a9ecb1fbc0054f638fda002a7b0c7eb00153d7e3f4800a9ebb1f9c0054f5b8fca002a7acc7e300153d5e3ef800a9eab1f740054f538fb6002a7a8c7d900153d3e00587d700113d3600587d500113d2e00587d300113d2600587d100113d1e00587cf00113d1600587cd00113d0e3d880069e831ebc0034f3f8f5a001a79ec7ab000d3cee3d480069e731e9c0034f378f4a001a79ac7a3000d3cce3c580069e631e240034f2f8f0e001a796c785000d3cae3c180069e531e040034f278efe001a792c77d000d3c8e3bc80069e431ddc0034f1f8eea001a78ec773000d3c6e003877100093c66003876f00093c5e003876d00093c56003876b00093c4e003876900093c463aa80029e1f1d4c0014f0d8ea2000a785c74f00053c2631280029e0f188c0014f058c42000a781c61f00053c0630e80029dff186c0014efd8b5a002a77dc5ab00153be62d4800a9def169c0054ef58b4a002a779c5a300153bc62d0800a9ddf167c0054eed8b3a002a775c58b00053ba62c480029dcf14240034ee58a0e001a771c505000d3b8628180069dbf14040034edd89fe001a76dc4fd000d3b6627d80069daf13e40034ed589ee000a769c4f500053b4627280029d9f138c0014ecd898a000a765c4c300053b2626080029d8f12fc0014ec587b20022761c3d700113b061ea80089d7f0f4c0044ebd87a2002275dc3c900113ae61e380089d6f0f140044eb587860022759c3c100113ac61df80089d5f0ef40044ead87760022755c3b700113aa61da80089d4f0ecc0044ea587620022751c3af00113a8600483ad00153a7e1a680049d3b0d2c0024e9b8692001274cc34700093a5e1a280049d2b0d0c0024e9386820012748c33f00093a3e19e80049d1b0cec0024e8b86220012744c30f00093a1e18680049d0b0c2c0024e8386120012740c307000939fe18280049cfb0c0c0024e7b8602001273cc2fd000939de17d80049ceb0be40024e7385ee0012738c2f5000939be17980049cdb0bc40024e6b85de0012734c00505da001a733c00505d6001a732c00505d2001a731c00505ce001a730c00505ca001a72fc00505c6001a72ec2cb0001396e16480009cb30b1c0004e57858a000272ac2c30001394e0d680009ca306ac0004e4f83520002726c1470011392e0a280089c93050c0044e4782820022722c1290001390e09380009c8304940004e3f8246000271ec121000138ee08f80009c73024c0024e378122001271ac08f000938ce04680049c63022c0024e2f81120012716c087000938ae04280049c53020c0024e2780fe0002712c07d0001388e03d80009c43000403c80029c3f000403b80029c3b000403a80029c37000403980029c33000403880029c2f01640004e1580ae0002709c0550001384602980009c1f01440004e0d809e0002705c04d0001382601b80009c0f00d40004e0580660002701c0310001380601780009bff00b40004dfd8056) (ReplayFast.packedGroup 6 0x3da47c150c1928e02a40a6801ea17f211448150bd8f6e1ef47bf50bb8c62252a85cc87f0cd93c464b18929124e3c0c7888966a16f249c4b150b58c063e0a7f8c637129e08f47f850b38c6e19ba858cfd10a2a144c857c113212f01944a3508d918e285c46150a78c6e19ba739c9611ce6424e1f98476a12338a48478e73073d42867cd883321413cf64b189231e7a24a2845c23d046e26f411f908b2122424c85387ff12b53ade75b8f80a14f04e44b1894d111e24bc43f88cb119e2764138894b0b82429c8469097214a17d4317895aa12f252c2e080dd212e17d4317895aa15b13b43a250a792c6234c85389270f920e82855c7930f1a3dfa853c96311a6249c3e48f35074a243c4e6884112b1424e845825912c62534447892f10fe424c46588cf13b2429a854c2dd12b620c443650a79296170485185f5214a150484b80dca14b011426a8946a12f17047e8866701520264057894709a6255c84b84d5211e037a851c63312b5425e7cd82d512b6256441890a18dfe1f82847c3a1073e3a147468f7ca1271ffc4ad5091847e08dc11e908b137a4244849894b211e202c4ad508f92c62534447894b20a624bc8478f8311a224a4423895aa11f258c847884d12b5423e4a68963111e252c2ed86870c761a04497887f119e276449189291e7a423c846879312ae04e413890a112b618bc2fb804b01ba425c06f50a1a14218bc4ad50a192c6248c1bf83a105ba427e437895aa13b04d42ca8948a13704e484cc3a5139a0e8276bced71efd423e4a686870d0218ec796cf2d1efd424e845825912c624bc43f894d111e252c8299093211e3e0c4678f9d0bb6276434386810c76256c426863310de248c49487f310ea17dc79e870f106e14ac4ab895905ba012c1cf80df01ba0d3c84bce291f9d424e4b188d11252211c4ad509192c624bc43f894d111e232c8489092a12b18e47798686a127258c497894d111e24a44a5908f108e256a848c94d111e21fc49788cb11a2252c847d0530ffa3e0a846c94d0f2e1e447bf863b0a3e1a12845c963125e21fc4a6888f0952232c4ad880b1295422682990878bb63e0a842c5230d09420e3fe88071f05420611b82511ff541fe13989bd04e141f644c8891129a10644b1507b887a11f283cc4db0be941de1b38361129213cc4ac50758b9216d47c1507392c241c643f890aa0df02a406e506d87ea0ffc835c90b12c141a62de85af1f05419e0aa819ca0cb10fc4728962a0c705ac0b88f80a0c3258c4b088d1126624a47b4890aa0bf01b44ac505d892a258a82dc60f02da3e0c7ce8f80a0b30c8c18b8f7ca0af256c42687f510e941562498962a0a725342e886390d0d41462df904f8a2a199a826c95102621b92825c133026e41263728950a08f25040998950a08b232450788c6a0870abc4ab50419bd637ea7c7cf8f1a3940fe7c78d1aa07b3e3c68c503b9f1e345a7c6cf8d17d140e67c68be6a06f3e345f250359f1a2f8a819cf8d17c140c67c68bde9f873f0c5be4fbf9f7e2da2817cfbf16cd40b67df8b64a0573efc5b150299f7e2d827c5cf8b1685409e7c58b40a04b3e2c59f50239f162cf2810cf8b16753f067e08b30a03f3f045974fbd9f7a2c5280ecfbd16253ee67dc8adea0373ee456e4fd39fa62b0a80ccfd315813ece7d98ab2a02f3ecc5584e0f9c1e2a8a80ace0f15413ed67da8a929f9b3f3454050139f9a29fa7c3cf8714dd40467c38a6c9f0b3e14522500f9f0a290a7d8cfb1146540367d88a30a01737b450e500992be23a2803c95f114940164af864ea0072574226500192ba106a7ffc95d08093ff64a3801f12e200827fdc6eb12a13fe626784dd1fef00a44a34ff58c6e3fbc7f9c40d12993fc64a7843d02d6072c1044fef8c6e190c7f6c1ed12993fae2dc86669fd3258431b863d129e10f423f818104113f86122823d129a253c31b866c9dff3c1c77f895b10ea20c44138fe09fcf08dc0f64fe590fe232a7f1c80711953f862e785d71f053f7e43f88c29fbb254411282769fb70e7c73d83a29fb3031c051831f01c53f5e2e985e11f053f564ab828305aa0a9a703c80b11853e3e6898f8f1a293e365ed8f8d17b93f067de8b191f82381a7e7c0c9019625347be85251f2a3dfa7decfb91f7a3f3a7e0cfbd1f822b9a7dccfd31f722b127decfb91f7a2b227e9cabd157e3f4605389490a3602b44a34fcf95c62be457d8fb715b93ee67dc8fb315693ee67dc8e0f15493ee67da8fb915293ed67e68fb515053f3653d8a7d1f8f01bc4a484ef00d6251a7e1cfbf1f862daa7dfcb5d1f262d7a7e1cfc31f823ef45ac8b471f963efc57e8ae515ce2b4c56380d115793efe7c58fc31f6a3ee47078fbd1f662d647e58b5b16863f245978b171f7e2a0c54a8fc7154a2ad45644fcb96922d1c4d28aec9f932d245a38b1f13562c827e3cfb51f72383c7d98b49168e2c5c58c8b05160e2be45718fbf15062a545528ab5158a2af455f81090ab625227dfcb07160a2d245a38a7b14fa042c2ae89489f873e2c7e18b449f172cdc7c58b389f873f0c7de8fc116662cd458f8b211f7e2b1c5738e07162e3f1658289a9160d381e7038afc9f7f2c8458f8abd133e2afa7e0cfbd1f822b327decfbd1f662ada7decfbd1c1e2a9a7decfb91f7a2a5a7e1cfb51f853ee67da8fb915093ed67da8f8714e13ed67da8f851f62)) (q (ReplayFast.packedGroup 6 0x26e4135826d1d563fa474e842707713a76144829112ae256440791129d57102c1fc83f108423aac7be89611d323a74749849122ce46f441b91eb857625628ded1bd23ba21c28ecc94b101647628f4c9630d6e23844945121a24225e47fb51d9a3a6252c33385bf128e17048b0866d1de226e412e826b04da098c8ec917f12c6479c4a691b90c6e18f4717894f01e608244a4817f23b617dc33a86790dde232c2c983332395479e83e840d119547664a586670b7e251c2e085b922c219b4778886f10ea28244ac806907d2067c8ec894d039241f4465840d129a104483e8a0912b247841f4894700d23ae44ab8283057e3b1489091e51f0243341f88961231646d28f2c9471c8e39348858e29004144864a38e2b1c6a008275cc963129a28244ac91e107d2251c034894b0176442c75c8e4722423e0414882b906c225844138f83113e17842fb87110fe544864b189591f3e05c47628f83129e0af444f8361231625828e9c94b0cce16fc4a385c122c219b477889b904ba09ac136826323a2202c8e98963127221bc43a8a0912b201a41f491df224247644a680bb23ad478e08d8948a24328244ac806907d247748908f7ca3bb25648f0834f057a3a541d15121941225648f0896312723f6c1b08961104e3e0c8e183170742423c1c18e8123ae47148908922a3bf28244ac91e1128e0d6c8d751d384da252c405825d036206bc4dc826b04c625044a5866d0cce3bc42e091d323a221bc43a8a0912b247848ef894b0cce16fc4a380690b7245841f4819f0b8219b477883a1073e0d841c2837b07120d6c4b08f7d104e3e0c7ce91d923ae46ec8ee8e31052200828ecc94b0cce17042df91b923b2476c2fb51dd929a475c0e480cd03da259472381751f01477e504895923c2252c33385bf128e01a42dc916107d2067c2e0866d1de244044a691d723be477405d8f7ca3bf28244ac91e107d244a44138f831f3a0d3c8ef51e18ec60b5c4ab51df92b201a415c82bd05220a0c76289571f0247048ea5101941225644a586670b7e251c2e091b923b217dc16d91db23ba3df41a79100a3bb39ac8d751db928e38ac71a80451fed4766843882712c20d8423d51d7929a471c32181c7129d47563cd919ca3a7399473391d323aa202c82c831b118547568e991d11016473c43751d392720e0482a51d1a2fe459c82e51cf87020e848e491cd8ebe25628e5c0df12ee038a8e4c2db0741471e0f5894ca38b1afc35b894d129e071c0f551c391163f928e0ce4702d63fd44a751bf8b72252a8dec8710ebe0e828ddc94d1c5a38a40f551b98cda46de31b863d236b081c4a751b3906e256a849d09312c146c6317894aa35f256414682b8a35b252c0a68151128e46ae26785f4a353258c49b888f234f1afc49451a5845a0d9c23b51a392b20b548d0c2830571467e4ac82bb139a0afa75fc19d034e391c75f8f80a33b2024461519b822625228ccc0a5012a3df28cbc5b7232b18fc3395193929a18dc3658686a3233f4429a918fa14a03728c6c245046e091c4b1894f11aa24a28c5c96311aa1adc4998928a3130a9c4ab51879292160c4fa8584a30b12941158270a307084411e827ca3030f8c23d517f909a211c7c1517d87ea0fdc333517b8a8a15344b35179929244347bf85490b05421e2e89086a2ef26d413951758c5a1b928b9cfd1015219c28b8c96104620fd423f516f8c56256a8b6c94709da1bd425a516b842a126c8b4c23d04ed459e428884b1f0545964b08351087612648939163936e11f28b0c5c31295457e124823d221e457631b894ea2b714643335089929a4224343515983b62214333512992c20d5489451578a3216fc33851558f360ce44ab515383d225328a8c80b1295453e4a38981229545362408960a297008c4a3514992c221fc85fc7c1217d45068a08d3ea27f44fc6c35147a28235028a2d1411a85450e89f8d88a28334ec7cb8d3ca27f360c7ce8d84a27b2584221821508f944ee8868f7f0c7619c285ac605216940064b18493092241f47599000a27325841a8847d1d2e0e9289bc37b06a20e9289ac245129a091411e8249129e18dc34250d5a1aa354a899d0d51aa944c686a8d56a25f358c1c58d64a25b1ac435b86b9129a258c20681e8a2570d7417f5129887611ea893c96106a2126421d8480a24b25248868f7f0a9215fa891c23d04e9448683e888f21fa258a88fcf9b0771447609e859301c9446e4a0895aa23325444a2849912b6258c31791178d6e1baa88ac49912c5444e4ad875b106e4446317886ca21f1aa44a7510d8a1e14747bf510b83de2532884c7c70f8a25841b98958a20f3e541f982fea20b0ab44ab50fd9f2e43f2881c5530206253a880ce99074543fe4a885930dc943f61c08312a1f721fc44290f988ee258287bc43d08f543d61558956a1e70ca418e8f7ca1e31ac437550ef865e255a876d04511863d6c3ff8f82a1d70c9418c8f7ca0e310f42258961108a24f483850e992a224dc873c6bf0dd5439649e8fdea1c711f44b050e18f361e6407250df90fe221486ec47912c1436e2ee815b129943662c986e4a1af05c41ee819ea1ab353c7cc8d50a1a7252c26790d18b6617fa867c95b0c5e1fe4436505b8c16416a866c3cf0771432e122827ca193254409c8270a18f06e410b81dea18b256c2f885c10b62430e437886d1ebe) (q (ReplayFast.packedGroup 6 0x8f411b823f12c62534935c88f24c149a6405894aa4cf24344b05043855225e482152659f0e3f32931c87512b549264a48065249149864948962a4bf0cb41cf525d99521c04655525b997632f414c829f12c94966408908ca37b46f44ad525787060c541d35255a4a20d441ae921f1efa494e18a83a0a4a30e8c1cf8321243d493e927923ea487490c91d524f85ba256c8de8956a49b147c2908f7ea497019c924c0b12335491e18a8321242549164958962a17706cc85d8950a48725644f7874ca483183c0b9894ea47f21c44ad523d920e258291dc74912b148e64928962a46f466c91ac0b1128d48ce408894aa3ff258423d84850745481690291fea46325841a88476a45f252c2dd84d30be948b61ff83f5245724244b0522992b20af44c082c0a44f25fc0d052258d6e1afc4a781b91299488e43f8feaa44302dc04f921f86f60e047be515b8b7e456a89bc499226d487609c921ba3f643ac90cd1b9018e037a90bc94b09b620442fa521582620d9c08b521381e603ec7be5211929a1ac4343520f929e081471b8208a41b20e441f920b88f625828dcd1cb01ba265c8dc52098372071c33852078e421c9c4b3520584a21ae44a752038b260d9c8cd5201849209544a891ff8d8225328fec06d022547ee05d809701cd47e64b088d5125e41ca8fbc9510942091413951f5926a22344664e4b8f1e1e547bf4e9b927e20e448151038202440c7be50038d6e1ba2708c947097a27b425b51a7929a071c0f651f392b645fc43788710fea47964158f82a3830ae44ac51bd90ea281443851d393720974135826d04c606bc0d8894b0cda199c77891610b7e16e42e0894723a646f440591c112c624e48bf91e510ea21bc504895900d20fa48f0819f1d8647cc8d3896106c23844199839ea34f25644138f831f3a3e0414891a7057147ce723816b1fde253a8d3c46106ca24228e0d1bd128e252c4a091c10c6e253c75c843d088e41ac8308961107620dc7c19087121225647ce85f700d2067c0b5816f1f020a441b2919f057227248f0886f22fe459c2478e4323460e544ab84db2395390e4a38e4312ca00f46ff8024a383251c8de89411296475c8e08961234e41ac8308909107620dc7c189591f3a01a40cf8ec323e6253c7f78e030bc2391c0b28f8102ce0a4400b844f20063a4474d82baa3e73b0c4ac8069129a071c22481ff02d605bc0f68f811c060a448f9894922120ae415d91e1139221bc4b2917f22ce390c24751f392b225341ba811d05720aec8dd80b313923df40678964a34f237c225894ea38346f48eb894d128e250421c843f087610f44a78fef0c82380c8e088cb2186469c36f91f31292164c06380bb21d63df4055835d01ba0e7c021876312ad47ce46590c3129e01941b38e1110ea45fc8b38f5f091e3e0c1c483851eea259435380f90ac204528d3c8c311962834701894f0dde1a3434591a723e6475419889569c2328241f3895923460b6c4ab91d5073d47ce4a380651c06031c05f80bb23323df41b7811d23e638447258965020a041c00c817b02f2067c1f3886d05a60e7a8f9c947129600847fb8295008a17dc0ad91f182c63e028d3c9471292461c8f7858312b23f1c1b98f1d07c6067c7bf87b908ee468c4ab91d501760e9406380bf070a3df44b28e751cf2384c01051c19fde475c4a691c1234d47be2c28948a34f251c4a580c7017603247be83f3015610dc8d380dd23da47bc4ab84db0f32150a8f7ceb1128e0a1c1e7914b1c963e028f6c5931292440603283670225469e75880ab1f2a252c02285f702b63e0414a912aa38339fc05d832b1ef946f64a091bca2bb45744a651bda37a253431b894f1d7247044b188a322fe469a8e0c637129e3ae44a58eab128e102c2048449087a111c4b0906b20c220ec41b8f83210e25643fc85f700d2067c8e08f811d3a47644ab84e1003e47a604b91b981563df28ecc947008e433400f802507f225cc7be4eb9a3ca112c4b151bd92963aac4a3841320fa1034208896322fe202c4378875237a28240e4895900d20fa40cf8ec31d72479646b88e512c211144a74eb9941225641f4894700d2067c8f0896322fe252c75589290d7e3ae44ab828323ca0ae44b0890922120dd44a451e5928e01a4141819f23ca3e041f890cca0c341844b051d39296199c2df89470b8245843368ef113720974135826d04c6474c4a091d91d5646e4209907d081a10444b1917f237a1fe44078f8312ae3e7c8f4894f038e08240c0816b1f020a2486683f11fd325844689061904e242a8ded17f128e21bc43a8a0912b201a41f491dd23be3df2755c80b20fa232a8dcc94b0cda253431b894f04ba098c31e820902e206040bf816b0c7646e48e9894123b2199c2df89470b82458477889b904d609b47558963114645fc35f86ef12523cf48de90611f063fa43fc8e7d10de440443a506192c64184468847ea37b258c8bf894d11461afc79e89290dde10847f4906111a211ec1f883f31d263e042078f7c9fd325344a58f83210e1fe42fb868110de21d42938a09239647747e74eab8c6e253c12e82630c7a08240b8818102d625044a3826b04da102c2048f811d5612247f483f908423df474983a49fd3252c12e826d04c63fa474e842707713aae12e863704c618f44a7820902d605c42048f81030205fc4a089471296) (ReplayFast.packedGroup 6 0x3faa9d5cf9d07954ea6302882f0c314e9e31b91d69f0b3e1452c52e9a5d22fba9d2d2e917e14e8e9748bf2a74330fc621539f987e31129cecc3f18814e6e6338c6aa733319c636539798ce31a2973d2e718f54e569738c7ca7274b9c63c52e5a5ca34d2971d2e31ab94b869708d7ea5bf4b7c6c752dda5ba365a94cd2991b7d4b5e96b8dc6a5b34b646ea5391a5d22fd29c7d2e917ed4e3661f8c46a71730fc6245389987e312a9c3cc6718dd4e166338c70a707319c6395381a5ce31fa9bfd2e719014df69728d36a6f74b9469c5379a5c6357a9bbd2e31ac14dd69708d80a6e74b7c6c85371a5ba36629b7d2e917f14db69738c82a6d74b646eb4fbf9f7e2dea9b4d2991b814d9e96b8dc89f873f0c5c9536592b625049415079a0f2252a9b1d261071624b29b0c631268939f67458e7d01c54d7e37786e90c6a09f2868c043009643444a3535d87d60fb47c0535b907620dc82f819ea6b320ec41b905f03394d5e25684ab12cd4d5603683e303394d4e9098206a6a322141fa88c2a69f25241ac80fb022d4d364ad934b8ec64c5a9a4c86d0c66252a9a3c95b107218b443653458b7e16e44a3806520cd4d0e2df8946a683258c7928f27124d4ac62e685b71f05465e406895aa67f134c270894701420372998c94b0bee3bb42fa511190164442999d3332662252422a846108c64cfc3cb879d0f2204cc1cf895b216249241d282dd05aa24ec4a38959106e465c934c95b217649a44365197906e3a5c49d8949026621fc22a89e908c2118c13e8271121e422c24292050f6a253c4b18f7f232e3e4432092b10ce6045c2e680b522fe3df41c19238a67f118c22a933112924ccc2308339025a028c92480dd1296251c02585bf255209c44ad933d9296202c99dc62f0be94aa64a590bb12b6202c2fa5339911e232a999c46308aa4cc44a4887f13d2118499987970f3a1e44099839f12b64a3485882d51276256441b890f0f6a3dfc320894f2116474e4ad827d23a609da999c4632662252443f845f08c20ce409693332176256c4a5880b26724c542df817f25514ce64a58667232217d2999d3311292118c43f846108aa04b419c845f08b6252c99986671fa23c8408b8e9f04fa0374071908b1c5e253c859894d018e3df417f82a5262d4cce8b093330b7e425c0ce533790da256a99acf6711954cce2dc894aa46f25247e384f1246d4cc643f833112b624ec22a89e908c24c844ac82d5262d4cbe2678946a65b135c2648966a657223c4b153218f824c82994c62b10d94c9e7b18f82a64b02bc7be4fe79fce2532991ce811ef94c8641b890ea63f08dc11f8963129a223c493531d8bea17fc3fe931b9de63e0a98cc83712b14c5e09c839ea62b16fc2dc85c3128e01940cf5313a10e17fa988c8870ccd4c3e2a8910ea61b4bbc4a3530ba2fe4bb4984c6390ce14c1e7ba8f82a60b21b4401917ea607258c21e894e9db73b6c8875235899e48d2770cedd1dc2443a980c94d0c92147c34252ff825a4bf605180dca5f718dc33852f99c623df297bc28312b14bd62a485511efd4bce2e290a0a5e3144c2e086370ce539360a4819f1c9a0092977c95900d2468a976c5c10b6245fa975c14d128d407e25c89469f83091c367894ca01b0ac47d8c2b512c93f2e21d84929f1703fc7be4f87899e13542698957014604bc19780dc9f9b06e40e1894d111e3f2684386869f773eec57a4fc39f863efe7df8fc91f723f4c7d98e0f1f6a3f347c38f8514b2294c7c58b55168e406c06b8ad29f933f247de8f8b16aa3f2c57a4fc99f162d5c8138b551f922caa7ddcfbb1f6e406c57b4fbb9f763e1452c8f871f9a3ed47078fb31fa63edc56c4f859f0a3ec48058a1b14324034515897514593e2e7c58fc1203a2c1c582901f163e26a459052e997d642ec5f652e7a5ce253c974895118ee08fc63a52e7a5ce258c63b86cd18e94ba663b920518e94b9e63b920118e94b966988f951a654b8e97189491ab60da46ac52e39ab644246ac52e19af63e6c6be52df9b1a256c4068d8aa5bb364c7cf8d94a5b34b644a792dd12c2374c8328dd0a5bb37446e992d925b7237c4a752d99ba63ae46e852d79b8641f46e2522f9296204491752d586ce0da491e529180da4a42956c88525594b4e26985bf0be94b464a4811502262664737c39f07463f6c73792cf9d323df2966c1c521d54b2e83e888f20a94b264a58629242d4b1e65486f719554b1665d8cbd0e1a1c0c4b352c38996259a960c0bf0182259295fc5b90be94af60a6819ea577255c7bf90ab118a3cbc38c52b9812e02ac90f52b7929a3a1474181e6a56b254409f8274a5671a144a652b1929e155c320910ea55f134c4a352ad91fe11da955c27512a14aa68cd80a1128d4a9e1ae80ab220d4a6e4a786b125354a967cc8f7ea54718f40e3894ca54316e4338529f8aba157c91d529d9bc6379294dc637221d4a666dd88851b794a5e31b9210a52b3cd47bf52938412253a948c3e303414a3e14e8964a51b19b43378fd113e242ba8e6c2db23994a2e91f89f910ed4a261ef8f80a50f4a1419888c2a50b128c92f528392b6202c931526ba4d6258a940c48512c549fe7c88f7ea4fb02dc17f527b96fe17745c052798bb2259a913d227034949de4ad880d24c549d64be8114a4e725643a48a030e8d49c61a9835f1ef949be25a8946a4db)))) (q (q (ReplayFast.packedGroup 6 0x3e1494c52659f0a49929b4cf8526d13eee7c28fbaa8cb1b5c4545463914e1e82a30c8ed11d5517e4768650a5b7095c2034fbd87de0b827dccfb91f79402e7dc8b0ea037406c8055265a4ca2c2a9b4d36916153ed67da8b0aa0173ed45884fbb9f6a3eea9b5d36b1bbd40469b58ddc9f5b36a47d653a59b564e929becda927494dd69ba8da0a6f74dec9be5013a6f635aa7c7ccfd1f1d4e8e67e93a29c1f33ec9d1501799a233927d9cccf19c94e0e6688ce69f433e8465c52e7a5ce32e29c4d3892705451e8a39382a7034e249c05019a28e4e02811cc0b1841409e6058c229f1b2f047c6537997824de27e1cfc31751407680e90269f7b3ef48115265a4ca2bc27dacfb515e14da67da93689fa737846f2500f945a403a9b3ca2d26cd4b869708d9ea6fb4df46b65031a6fa35a2972d2e51acd3ed67da8ad89f733ed47dc52659f6a49929b5cdcf26d54b666e692d89f5b36cc7d653a59b623eb27d7cdaf1f5d4dd66ba9374a6f734a49bd4f8f9a223e3a9d1cd0f1f1d40fe686903ea723342c81f503d9a1240f29c7cd07207940ee682903aa6df340c81d5397a72e330280ad01519614e5e80a8cac9f4332647d052e7992e3e827d5cc951f553e966498faa9f5332447d44fa7991e3e9a9cad3951f493e8e6458fa4a02b40547d15395a02a32329c1cc6527054e066319382a70b31849c2537f98be4e129c3cc5d270d4db662d9386a73331649cc539b98ae4e628a0d14127354e4e629939aa02b40549c95141a02a31529c4cc3d2711451e61d9388a71730e49c55145986e4e2a9c6cc3527194356619938ca73f30c49cf53a1985e4e7a899d13327414e7661593a0a02b40549ce5133985a405680a8c0ea263304c80ad01517fd4b8e80a8c029f1b2f5c7c6537997b23e3281ccbd520714dde5e99038a06f2f4481b513f979e40da81acbcd206940ce5e59034a287450c81952e9978e40ca80ad01525d1450e5e49015a02a2eba96fcbb3202b40545cc5373973a405680a8b82a5bb2e1c80ad01516e140ae80a8b74a05f2d4c817502d96a240b29b8d371205540a65a6902aa02b40548145371a02a2d3a813cb2d204d408e5959026a04b2ca48125299a532408a810cb252045405680a9020a5332c9c80ad01516113eee80a8b0c9f733ee47dd501ba0363eea80ad01515dd4da65799015a02a2b5a932d01515b53e167c29264a083379c82052d79bd24102807ca19201d4d9e50d900e9f5b3eb49b34faf9f5e4b5a7d6cfad26d13ebe7d79298a6eb4dd49b852e1a5c24b729bad37526e54b8697092dea6eb4dd48a152e1a5c244fa9bacd7926e94b866bb92e0a6f74dec9bb537da6fa4de2972d2e525c54dee9bd9130a6fb4df489952e5a5ca43529bdd37b1a994df69be8d4aa5cb4b946a4537ba6f645129bed37d228d4b969729140a6f734bc9bd537d9a5a4df2972cd2b25c93e8e6448fa2a7074e0c9b65385a70a4dfa9c3d38727014e669cc9394a7374e6c9735393a72631449cb539d98524e727c6cf8d26dd40e681c938ea06f40dc9c85035a06a4e8a819d03327494ba69748bc5206140a65a59028a0432c8c8104fb59f6a3f4a80ad01520313ed67da8fb2a02b405480b4fb59f6a383a80ad0151522404c52b9010a01f403c8058a2e9d733ae496d545d89b61384a2dcfd101b947667cd91d8a63b4c744a54e6f9c5639ba9a4d34912b53a7674e895aa3db166c8f652038b36480a90ad2151291430e861895aa233129c88c4ff184563fc2862c5f3218947ee26d91faa4fb3e5493e523789e648da953c323254d4c7e11e931ea6b320e49ac5111a222256a99fc4db267d46968d28960a8b3400c4a851c5a40a47128c2d18512a143367cd90cca8af43c44a8512b9f2a44aaa2ac6eb12a145ae8b58950a29f453c7fb54538416253aa28c205129d513e101894ea89b079c4a6544b891e258aa24c6ad129d511e3748950a88b21dc4ad54438dda2542a20c6e712a150fe351894ea87b1a944a7543b8d4e253aa1cc2bf12b150de1548956a86b248c4b154339242258aa18c583129150be0128946a85b00844a3542b8d022532a14c6ab129d509e344894ca84b1a1c4a654238d062532a10c57f1291507e4818960a83b1d2c4ac541b9f321ecaa0ccf910a153f3e05e8fcea82f3e743f954158e36255aa09c49112c550462468962a81f125c4b1540d8e3e255aa05cf9b0fc1502625b8946a80f24144b05007a0fa401a7c4cf89010150161398950a80709ec4a8540184f225429ffc5fd12954ff61388950a7f709dc4a853f988fe25829fbc5f712954fd62ff894aa7e717d44a553f18bf2252a9f7c58112914fb62be8948a7d712f44a353e98976251a9f3c11512914f962fd894aa7c7045c4a453e1823225229efc2bd12b14f767ca82fea7b70b044ac53d9804e251a9ebc01f128d4f56439895aa7a71c744ab53d18e32255a9e7c71712ad4c6e7ba931aa79b256c16d82d510da20044ab505b82ee416a9e5c1bf0c9625329e4c94f1de63bd435553c7844605340ce53c591021ffc46553c3817a02640714f039e06213c4b353c18e8a25629dfc0a9277b010c06e50659d7241944a751fba14a134c8fd8946a77702ec0638f7ca7733e543bd53b7846e09144a788d512c54ed67468e9524514ece429885512cd4ec6407886ca6373d8c98d53af9296421c2fe53ad8a26) (ReplayFast.packedGroup 6 0x549c9db887f20d5549e4a5895b10162544a0193fb21764aa4250928326621714a3c55259296256c40589512a0a54a4a95896112b61efc3dc9525276e08dc1238245129e258c43f88c3119641ac8309341111620c47c18f7f25ea549a92bc32f24ae0e9c1bf8f7caa4f1934887552592c21efc3e087b912a2500c9fd84a112c621fc4ad81af036242ec4ac894b1186232c75591551e4e223c4458f7f2a4a549c4a781b9236a4a4c0b7818102fe380c1678fcd874e396c9ef55279296258446a906b20c220c47c193310c9a42948c880dd01be02a40649527128d54aea9495052a563f32a96c0e3130a039a7e6c95112c23f349db887f24553f364b1895112962584a0190bb036206bc4ad880b10fe3aac46188cb22aa223ca0f922b236620c441d882711aa244c488894f1f9a427c8da9293239a05bc0bf83a727be396c701552baa522544a82824509424feaa94c13912a1549e2579418aa4b4bd44a78f7f0372152c8da55238aaa152c7bf5521807e2592857c511215d547e4a593ff13d64fdaa8ec94700860a0c03490c0aa37209c4189086aa330b541d3528fa51e50daa8bd37d202154562a3854f12cd544e6548285195554465d681731755543e141806927ad542e4a8920109424feaa82c94d12965414a85950f12c6223c465880b12b5543e4a8813922aa252c2509317074a0dec1c0950d1196543c4b0895b106247349a490c8aa1f2544250895b239a254409c894b219242ec86193310ba242949ff91b913d6251aa86c80b12b5542e43f8960aa134d249fe55078c7216c43375505929625844ad880b10fe230aa81c0a9128d49e62ea9278aa0317542ec917aa42325344a7946b0c6e4c6c90854ff92b63dd430694450eae259aa7ec8c51eca255ca5b8a03282953ee4a4921327c542c685894f98a262522a7bc6b7244a253c1288feca9eb0a0488f4e039fce471c7018e3d12c953ce307860b1f05410e8218956a9af4fcc99894d6a9e3258c900944aa38b475c8e294efa402258aa76ce291d163df2a75c26b209153a64a492f5230d425e2898515212e2522a73cbfb25462ff2a72cda522ce368aa71c9471f8e01b4937870112b14a3e14b928ea99705bca6551f1a39a4cda86dd0db23e13ac64a581631d623aec9fb84dd286d46864ac80692341538644088071185537e4a587fd118a3d9c9ff54dd960e03f458254db99d61cac67451a1a34225628d4c9631282223c8d48861119553667788eef2851535e7ab917ea757215c9d554d59ea24cda9b0d36124c53cb676e8f2ca9a720e41f290f8a9a320249a354cfa39a0b5499b94cd9012255aa65c05d033d4c8e1d394371d2e4c8aa64c88f2565531e84393f6a8df3f1ca3754c5929e416ca1d54c3873e0e8c74b9058a983230c462887d297f225c7bf54bb8ff652eaa5ec7fd27fe3d9c46354bb900a3e0aa5cd3031ff552de4ab87fb118a3d949e854b591022014379940aa967252c4079078a963258c41488331f0645fc84f8f5b24c152be4148f82a95b358ca448d64a9533f1c0368065295152ae4618f5b119152a693786f512b151c67c1917f28e1529e3da8845121d52963cc919ca9473f440588666a8e3222c93054898f9652228f6c94b099e4cf2a50c593129252844a380a123d95286a5094711295474e6d288571b45526644090a18ffe4282a38c95b099e4cf29b0ca09213d49d69428956a943164c2cd894b12920d9c85894a1094616fc4a3806525a247b404d92751d3e02cc7da896312920d9c49b936107ce44448e6895aa6c316fc4a39249129243ec9a29361262a51c44a7949904ba474aa50c94b0b7e251c2c989490b360d9c03285c10b625284968895b101618bc4a091cd292644441f390faa94325241b3845322324d1498a9471129d527e1d289c70745527624c84a72932258a90ac75b12b149d62c9894906ce166c93a9214a9331adca4c549b927245fc91f53719c7e03ac9b85499926e3feaa4bc8951f05525688b894ea927430c465549191161fec462548f8ff6523644a88c6a8d7253c832930328d5522e1438f7ca9131f247bf548193ce5202a43ce971ef952161c3838d12c9520e0e98feca02733ac3928ce89c1f33346648e0f2025520690f83a4a8ff1fd4a3ec88b119551ee3fa888b119d404e6708cdd19ee33cc9c8938f1a4e349480990311ae64dd282fd05f12914c0e35886bf260551e68bf8962a0bf47343ad905f25a151de7e38615033d51d621c844128e7258c35b894ea8e305fc0ff93e6a8df18540ce546d8d861acc981546b8c6e50a2a34c43d12c645fc9305467813602cc7be4fb5a43e4dc682c83a4a83b50747b693c0a53313a44b3502b99ae33c29b9ccd719d94b8e6578cbe9f4732bc6625141a2823e8a9c9d3931f454e7e608939ea73b30449ce5143a2863002974d2e9180144c65cd8bb0a72b2e6c5db501596e62e12814cb73171540868109028a72f4e5c80a939522834504899d13322624b8c8a1d14325bf4b7c96e9372a51b4a344a452dda5ba40ac94c9370a42b164c90a52999f764a6274dce9b12c13e167c28fb4a0373e1480d4fb99f0a3ee2805cf8520154e5e7c29396a02b3e1480a53959f0a4e528a0cf85228144ce7c29132a2633e1489852e39f0a4b8a8a1cf8522854b7e7c292dea6e73e149b952dd9f0a4b72815cf8520554dc67c29370a533)) (q (ReplayFast.packedGroup 6 0x547286bc19f21ae05ac7c0518d92c221fc7d8531385aa57828c7d58712ae0cdc4a8895b12c2209c418894b2bba428c06e90a50086251c8c78245129a252c2df9312a31f255cac3833712a20374021894712964294aee895b12c2209c41890a312c63f042df918f2626253411b880b27ca4f26ad093c9231a578e7b38f82abc355f41cf54f5879e0fec0a794f4abbf2b4c0648ad4abbb561c4a884a927f94a2e945895aabb700fc06180deabb333ac4e58ce8a5e7200c97955d792c63e0c8bf889d24c157560b7805f0341574e65486fb1955574640086f9281543d6a1b89c321e9573e6758ce9056e0acc4b255cda4723d7c85b5313a626252aae5d3af0ce218e4ae355c98826471aae3c7f910063e0aae2cb811fae2dfaae1c2451299570665e829b1975463e4a593b72a562534add908712ae4fd419b918eab7f3f1cabe95aeab7b198ca0f55bb92964ebc84395b993e64fd2adbc961276e48aaac0d58112c156d69cd8d251f4e4e3c6598cf519863362ad9c5231f9d56c69df8946ab5f15ec8cd55ada33626a408e559fa3c626349f155a98b6617147c1917f0ff2498aa92c94b27ea4fcc4019086aabb254409695872aba549425493faaa4b252c4b0887f2a4a25844a895a904b621fc096959f283e55f4ad6559f92c22544ab5959f12b156a64a8812d2b5155764a8812d2b0e557425493faaabb254409680a32b52258443f825b2aba507cabe95ad9296428c934895b10160cccad5c0dd26964d0c4ab555d92c2254409680a32b5255ac4ac959f92c2422c4a7894b214621fc4ad880b2b3e2534acd951b0c6e1b2caae559f92c2256c41393b7048e0914915957d2b3d56a64a884a927f9569e26990a512ae0cdc06e55a586ae0db47be552b91b62344a9555a3847a258aa9ad3b7048e54d2ad0d3c9264d567e036895b233620c42b49540aad720dc4ad558792a204e4ac3896110fe560cab5957d2456507c7b5895b1062252c43f895b1016230c8aa895128064fec851959f1f06470c2508962ab3f252c2d893312322199aacec5c10b623e0aacdc94b104e20c4acccf830b624ebaa90c0492a41565e3ad957aa687252c852804326864fcaacad3bb01cd561e4b0887f2b0d564e9dd80e2ab231b244479424ab1f258443f958792c255acabe9587283d5636569852315a9561e4a881392b06561c4a884a127f555ce60a9572ab171934a0c5589929a4eec8e384171ef9561e4b189510272561aab7c5552add561e4b0956b2afa560ca9c894f1296500c851958512b625344138831101606e475595531fae3fb2ac1c9612ad655f44a89583048a480411e894d129e561c43f86372166507c9158f551ed6252ca4bc94d2112541ca4b5587aad6560cac3887f12c1561e4b0957d12a209144e0894d283e25444b0813927fa56164a590a312b6202ca8d9552ab072584ab5957d12a2258c43f908b129e560646a922aaaff0d3c7be557da2121f0c4a4957b86c62562abcc88f119555de8d98958aaeb01949e34f9f9fae3e7c86d5573a7424e6c7d355718b8e251a92bc2d524ad55be881854b1f2e3dfaab6c7f52a7f2254465550592c22354835556b92c221fcab5895b2a0a254409c93fb1296202c4b088390c56498c83584a112c624447f2556b92b62584a82887f1296202c4b088390c562544ab5894d1186232c8aa888f112a258c4e09201047a253ca9f941f11b65584834908727e6502c3898957266e1ce498b82d512b155ae4b093b720d555a60658f7caacf1ff44625565a2aa0cbcaad88c4aac7223497a55619296232c9ff889520d1557e88191b4aabb2254a12555b9022255aaaccfc112c54a9629292a51ef954ee2f2953aaaaf3a641d35539aa722582aaacf8301ba4294998555390fe41bcaa8d1551185553e4a590872a3d401e4a5880b2a36547aa32c6d528ca401aaa6d05b033d552e7e3806d284155264ac900d1caa270c8f55547a3c24702aa2c4af1c21550e74191c6aa83258c887943b1df251c2837c94b2a3e4fdc4a390a520dd54fe4a5896120d64184418951b1f0653649ff4f2d91263e0a79fcf3f1e5954f66b18d6506fe0e0c7be553b8bc63e0a8fac78d23e939564ac93df238209fc8064e17a3d6470470b8e5512c954e646a922a9f633ec44b05537837e06e4a1e5533929645fc2d99532aa6b06fc0dc910eaa674c6c3049532a01b030405f900d277554ce9f284cd098e4ecaa98cda526ba368aa97c963111a4d044644e0381c654b47e6d1d512ad3ec69db922aaa57258ca94c23d129d54164a8896112965414a94952b10fe3ec44a48fcd276e41cc9158a0b12b201b48cd95259fa2549e05093430ccd3f364a4887f1296500c4ad880b118645547e6919b01ba01940c4817f214a251c9ad95269f9b3f4405089470b7e199a7d8c96110fe25448ad89471f621ee43e087bf12b201a44ad880b1fca230c7939155221a3dfc8e586670cda030405f85b10b821904323894f046e500c94990bb036206bc0b781812186259416d8fcc9f63258443f915b128e2544915941f276e3daca0193fb036206bc8d9895b101620c441d8fe511863c9c8aa8fb112ae1e4c250896311a6470c8868f7f1f0619143364fb1a39602fc060895900d246840218283059a48647d891eaaa5754a44a8950512962584a959525129249240518947233601b44ac8a0b1f0e) (q (ReplayFast.packedGroup 6 0x4f5c7fc91db1c2a38fc76182a1054652044b28f8112c638049d5564f9296202cb1a962d1f05591e051895b2c0e089485d894b2c8e39ac852964f1fb248b440593f322c2077c33181bd1dce48aab27d6071296028cb238e6b214a42ec4ad880b25524cc47aa86632456524c1b895ab94122562735c0dd01ce39acad5564d910a39c4461915501c656ae06380bb277656941ac895923662582b23c225266a581c4a590bb0146256cb0b9647245a43e441888272c96202c9fb93311f063d8c19995ab213d592e852833301b959264a590bb25525654852832b01b9591e11293352c0e252c85d80a312b6585c4058e5521f220c441395532c8e3bb47c18f671fc9591e4a592a9214a03748aa887f118539564a5880b036242ec0d79617110a58d4461915501c6037485292a91eaa524c504934b12b2255c03691e11ca94fa637a93e8ac8b3e1c4a3564392c241949fc564189d64f9a869d08721a558fe654828b195558ee843963aac53252c9ff93f72a3e4584b145353a6a6253ab14c94700ce58a2b1ec67f2c773e7c7f64e0ba336382c9f1563992c20dc487c56378176471aad3d5a7128d58d6442894b2662429406e91552c6710c4461563181ba039c73f8e331ef958b61fa888526a2232c8aa8f6720dd4cd64ad894b10164cd2975c06d099e4bacb145335894e581c4a590a3266a2584250962d12c558be41b895900da252ca8d93f7235a58a2b16c95b106e256403688271062252c25491ad2c524cc48e18f82ac53136c4ab84cf2c5158ae71791c6ac53251c058962789ba133cb12c9472c470a0c9eb56219fae4ffa99ad335094e2582b0fd5492a593b9e1ac836f1ef94cd625493351296256c405887f11854cd6254960712b642ec4a588271062028c8aa880b01ba429483793311f0621fc99a5607844a581c773895b2c322584b0b961527fa09f4aac961b26a221941b3920b29421bbab0ec80b1295586e4b0836721f15866b0b822510724d64aba9161128e47b49fe561787ce20ec4b05615844a1e743cc89572c26256441e8829106620dc4b0836724160e948329575128e08949fe827d2ab21214a38894b0b6647b2b09c2d52c0b0d8c1cf5551a9e606927a9c96107ea4692a38d47112c53b9e77384a712c14d568b085b326aa3e0c41489589dcf08944ad960712964d640a68947099e4584418880b23da4fc4a8d894d2c22500a771cee31dce443a834d15501b9534e4658a07119158267598fecab2b252c9ff93f3210e4294aca894cac1f58444a656079296581c05182252c1e58248b7895b101620f4415895906e2129ca6983f5110a4d44465915501ba41bc8528f6720d24cf2b04d60f2c0e252c05183e72aea251c4ad880b2c123d4c7aa95512679582611280a32c1e256cb0384a704fa58244a5880b0c5e0f9caba89472c0a553c4a65609aab23da47b78f6b105249b4b045605844a581cb07895b094e09f44a5880b07ce55d44a3862f2a3e028cb0891a508064d448aa8367074a038cb02920aac23556441393c8aaa34294ad3955101b95826a1d895906e25822b07d6071296028c112896112b6202c41c883b26b255d48b08947267a569c85280dd22aa21fc4615559a4025562b03c22527fa129cb03560d89a64f3ab05c28512ad582603695acac0f2584ac38eb910fe48aab02ce97277547f61b891fcac071904336560187ba05c40d04ebf87c23afaac3c9510272561aadcc94b2b724ffa9e3c069278d57fe98d93fe9e3f3c7c79492f4abfb4d7482e4e4d9c9a251aafdc63721115576aae894aa39302e47be53c9a76e08dc9e4555d8b7256eaab5c4a92625577684880deab0f252c4a8958712c2256caee956b2aba203c9a4876309520cccaf0887f283d5576ab589512b0e55744a4896112ae0cdc254931310fe507aabfc35b2afd4c4e3e0931312b157ce0b89292a31f0a2486654f587c253d2ab5c95112965774851958712b62584ab588311076209c4ac918f101e57cca8d95bb2b36547c9fb8947214a01a48c6885b0e22505c2548333113a47748e48963070246e28c6c95b12a2427c86292ed12c6127caf693fb2a53464ca9455f392c257ccac3895112b6252c8c7880f104e20c4aee90a3129a57b44b184a906664fec11b93b7048e46344a788fb2afa4d2c84f92ed22fe5684afcc63f27ca517433455f7997a271465d55f599520a4c65555f3ab0e256c4a5918f101e2584aee90a32be6546c199906eabe72584ac3895112b6252c8c7880f2bba428c4a695ed12c657cc976909f0ec612a419993fb2bc24632af9d58712a225344b0895b1296463c40788271062577485184a906664feca818237276e091c8c693e52afa5684af8d34b213d57be4e683a4aa074294269950301b957b64a8849f2bd709149fd55e9846e4fea8c7d58712a2463c25493faab97572c4a555e78b6219c279ec87f22b5401e583855316093f065c08f9f16fd463e4ab896112a255acaee894b2146463c7e88fc1048a401c43f8fe0a00f25344ac895b12c2401ca8e55e5975a416c5d54fc192c2561c4a8956b12b2255c19b95dd04b64c4c8c78fd112b620c44a590a312c63f048c6894d2bca4c2c8038947239601a4405894d1296256ca8d89631076566c84f889d23ba50ac79e95b2abcb25844a5958712a2256caee90a312ae0cdc12d956b12b24c4c8c6894d200e) (ReplayFast.packedGroup 6 0x55f44ac92eb2c524cc47c18f63213e4784199839eac2b252c85d95752b06256cb0b9335044a46b4b0a896106ee4ab487c920b118656ac3c8879d25d6133c2958535073e25644a391cd106602c40329249292656b408e819f1ff242f40ff84b12b16253ab0ac94b106e20c441388fb12b24bacaf15619aaea560c4ad9617044a5864b0a961b12c258749a85575894e256c4b0894b101655d2af2d5112bca253aabad5752176560c4ad883712b2252c975933511f6209c41884a92bc74cc49fb95e3119555d6ac1895b106e2564112894b25d6585caba9359128e45844a58831101647b49f894032a36583aac1d5830146256cb0b9335044a252ca62890106ee4ab487c920b07ea1004832880b2c5a42ec72a9351119658d48aa888f01ba41bc4b190a5087a4aa4a1f8f5500da3d4c4ac4e55ac5a531499a890112b6585cac1822506ee43e41fa80a31caa2532b16c94b12b6531499a89012c2e560c112837721f2202c051957527fa251c31793512c5a455406e90a5267a3d549aa54c59296560c051895b266a08944b088372afa23cc4ac806d2b5a0474a6281af0362554c051957d106e2564036919b0af20474adf833301c60374af083a51c7a38bc8528dfd059e3a6474289651efa38541fe93dd26b60a3c146916124dd554e4ad958312c24cd44798225014655f441b895900da56b408e94c5217623ec41388312aa5531641b895900da20c4b0b822526b209f40d0814f2ab207d4a625583ab06129c4b055838146256cb0b9335044a20dc480957d11f656fc4ac806d095212848cd811d12c6252c2bc87b90f7e202cac181af036209b4ac2958f129a3a7c8fa80bb2776385c87593dd051a03741478947214a16fc93751f5aa5a038c4ab90eb23ea49fa70bc0c1017e4eec73a8e16ab07256c112883712b201b44a580a3266a55f4ad688f31202209c41896172aea4d640d0894722c2560c7c3933cab07500cac1955903ee550299ac225266a256cb0b9647129a593441c89fb107a20ac41a896112b258e4ab0880b1295558644283f52ac152061fa8885294a52049a855619296421cab0564d92b6585c99a82251296593471f9643106e256440596069c7f252c4ad8e3f12b2202cb03d6071296591c4a6895b044a4cd4b0b964d2a6e546c85d962f2b0a028cb2593f6ac9b252c4ad880b2c9a581c4a590bb2c8e25344ad9617266a0894aa695a72c5e25849fc963912b220a45048833210e4ffc9fb918d04ba5284981935eab4f252c4a696170146569c0ef8fd912c24fe4b1c8959105228244199361275e421c2d8931527ee463486181fd24213f664a5951b066641baad3c94b22c20534ad393f2aa9b591c4a696072176256cb0b93352a9a58bc8d2554dac8e2534b03894b2176256cb0b9335044a5614051896121f258e41ac836f12b220a44199595210e41bc8aa866311855936b03894b2176591c4a6895b2c2e4cd41128e3f12b201b4b26896107ea221420083712416202c46188cb111e258c21e943f2c0e252c4ad933525d656aaa1fc94f1296028c8aa95ad01ba41bc85286790cf64fcca1f91611eaa5532b26c94b12b6202cb039647129a256c85d962f245a561271fd607129642ecb23894d12b646cc4148a09106625841fa88851016553ca498947016238fcb1a564792b6585c99a82252c8e593441c883d2a6e2562b26c95b1296202c112933512b6591c7b596072176585cb269643106223bc41b89592aa6252c7ec92eb2c524cc47c18f63213e4784b1493311f063d9c46789d92c093f664ac806d044a42ec7ec80a32c3e028c4a595a506ae0db40de95950b86077ab0fc959129606c485d81af2c3e398419593dd2c920a342df8946aaa7252c40588c31196554c7ef94a512ad554e4a59553014645547b39554ac9b252c4ad880b2c0e252c85d96471ed6256cb0b9335044a59341fa83fb12c220dc4188eb9276e25649fd806d1cd64bacb1491ad26624d6c7c18f9d1ece3d8c86b894f11aa462c206905d2c763b040dd8f809cd7256c1fa8961106e256403693352c8e4edc41883fb07fa581c4a581b1217606bc7b596171fb2028cb0f8e6b2b4a42940de80bb27ee58ec21080e2ac3f252cb0f89572c964fdc9988f831ec60cccaf85637837a58dab26d6071296256c99a964d1c7e48d4ad5564dac0e256c99a80a32c9a3952a9bc96120ca0dc49054f5390524c9c9b04ec38f325202b23c0a32c8d56ae4a590bb110a202c95494a511864cc47aa895729263f7cad55647ac8e256cb0b9335044a3b0c41c883d12c22564b1c83f5110a52944ab8fdf1186202c4a54fdf8f3a584a761c95b1296202c7618fdf2c0e42ecb23895b2c2e4cd47a9894b106e25641b892eb2456198c9f94ec39296256c405822512b63b0cb0b933521f220dc4ac806d2b5a581c4a5964725d6209c41890bb235a58a499893f3218e077c9ad8f830b7e253ca9b95351ec6251c82d93fb213e3a74aa34fdf9d86252cb23895b2c2e4cd4112880b1fbe4eac4ac963906e221fc91553ab92b6585c99a91b323493f7eb0b90f921f620dc7ef94a512b252063ce961312ad3b0eb23922d1c7f581c4a581b1217606bc4ad9617266a0894442880b294a3aac46191ad12ae1e74b09895923662824419936112c2524c200840306ce3e4c998920b293e0e7c26e84cf05a2251c032811d033e))))) (q (q (q (ReplayFast.packedGroup 6 0x164c2cd96c326be18b44ad56c5911a1e44464535f92c224f442289492c3e258ca82894f043248dc835941f1e6e1eec9af8eb92d8a02c405a89472c965b24aa690811ff62534130888f249a50fcb5894c92856256c9a38ef50ffe45fab64c949129e086494996c70b76252ab63c9b30c315b164a489612a0a253c10c893d20d63ae4b0f919b2d8a061494956c5927a55348458ffaad8721fc4b056bbad7618b44ad564b8706592ab60cef51f055326a64894cac970dfca448f911ef9492e29492b2a92b3ae494956bf91a63dfa827c87f0b8e413ab5dc59b0b2625244ab961306c60b541d389dd12c6258449e96bb2d7e21fc3338fd10a2a251c033919b27c2099c4d39494ad7f5aec2cd85931292255cb09836305aa0e9c4ee896312c224f4b5f894b2496251c267964aa497492c4a456bf844a0864a4a56bd9d2e46d2aa1ce852a855aee2dc894aa9a30d8c49e839f2cbe53444ad5175928245d2856c9590dea42b2b5cc95b266e565eacb93aaad6f38bc7be5261865e0e7a7b0cf611eca4982b5acb95173d5ace7ab8eed1f053ccea128f33284d51c64b1893528e15506aa0893512c543ce9dd90f301bd5ac6ae9895aaa0b24cca8256afa39a0e82b56d0a501bd5aae4a380f11c6a03ac4b2803b1fed5aa641c895aad4f4fd477a9082a76b4ed47be527d87fa0c8c1ad828d24f9440e5838b05200e440c4a756a59ae24b846d356a3928e403c0099366ad432b4c05e8ad4ad3f40b4aa3569da776471ab4dcc4f03e23132b4cd0a501b95a5e1498946a6eb2eb43038baaa2d3083c8b4537b9a4e4dec8189374ad235a4465e5673ad1a5a2c8759672ad2b38c48a75693a14a134c4ab832f2bbb577406e56918e1632eab47c83912b55a361a7837b07455a2e7be90eb06b60e7aa89d2f5129d57d6afa9513128d5a2604f8f7ca6eb35cc9ba553b970254ec5bf5685ad0a3e0ab43c893119d539e5fd8bfd29ce190c4a75685a0ea5a0e31f866ead032534a1389ff28454c1eae693072471521e04e80b5290d59fe1f190f8acfb24ec4ad52078baa17649039086ac232844b08567b84524d12b3cccbd0e1232eab3bc94d0c6e509a8f1d0db16fd48561f1921512b5417e4a4959720bd52a603289470b7e52a2b32d66523c559d618b967387020e82b38d21f074159be4a0895aacdb24e44ad566b9272258ab14c36107c658a2b34d065221d598643f9660accf0d8c8cd566586be484ab31c88507ea507ab30c8110f32230ab2fd1cd12b5597635886b7129a10344b1528987b64a2275bd0bd27dd391e7238eb6acb7100c895508f92a23fecaa69049027a0cbc118839f0742423c1b3835106ba252487f965b0132038ab2dcf7d243e3a0c4b186bf244a471a847c39f06ba0d449dd908f1c6638bc4a693030d6246d2b2cc32f00860392b2bc043277603a2b2ad197085e230ab29c043243159468d5894a9d7b258c4b0843920ba3af49fc4ee7815203a29d5c763073d458e4b09163229940be4b086b12606253c10f90e29f1b258c44687cb11aa42da9cbc37b0749574e8e6839e9c1f528c33390b123c30374852933ca90352048f08e0eac9f593cae99396a267593cae99132a5bf574cb2792dea5bb593cae992dc9f873f0c7c653799f864de27c2d5d31f09406eae9901aa4cb574c9325369aba64da27ddd5d31f7540a6b2790289f733ee4817500baba6402a9bdd1e126f54056b279014a6eb52049ba52e1a9024b82818d1e120614b968f092e4a283574cb279140a287574cb279142aa8f593c5bb5535ac9e2de27dfcfbf172148d684593faabe30d8c98c961ea503250449a83a525024fea735ce851d2e4662aaac87f0ccd5926aac908727922532b0fc36906ce507ab02c94b0b7e4cf2abdc7630eb655ec1cf4fd98c6e455a9afd3cb037248944a6888f249a4aca8c6c8392c2e0672ad3d07d084a2312852d0a51295553690089630d7e1adc4a69081129d3f9e8438fd71fcd592e99e895aac5f2214478906521c54216842894ca27325842539138aa6f25344479052ac0f258444290fb24620d747be560d92ae1bd4b064e3f833a06947068e5312c955868888f552925593685293f6ac8f0f9c931527faab2464ca13910f1e664bd270bc5130cd947d64a492f52861563e3ad895aab0b1e4444b9044ac5358a44b0558192c221fcac05553a0fa223c82e55219c8254829aac62f0ddd50fe4b1888f28693ade7608eb69cab16e4833562d8a3216fc33954c5929e50ec4fe943cac1f3f1c279819cac3b49347bf88972269562e14586f712ad3fe6675872919d1384ea168ffd1c262592ad5c6f127714dceaec9372a9f308b4a7c501d8f723f1646e923ca797070c9e5894e9f873efc5ca8fc29f73574c7dc8b21163e3f1480e55d999fe576468051e19a8a0cd46a3548192b63674b0b8d9a9f7f3efcb27cb6d22c22dbaae9ca552ba6255c4a584e114a5574e52a804b14a54076805901caa27544cae98956ab0758644ad883912c220f44ac9617044a560cb1c964f2902202c4a5564fac32256c41c8961044a20f44ac96172b0658e441a882b13f6593aac1d61912b620e42538960ac2b3cdc7bf5575911a3dfab27c0a32c9d56be7e395aeac33256c4a5880b2c3255d44ad9617266a0894b0a958312c20ddcb14c3f521f1560eb0c9615129642ecaba958312b64cd441b8831104e) (ReplayFast.packedGroup 6 0x217caff4f3f90fe258411383e32dfd5c2e43f8961044e04ec331865d110a1b8c37086df2df25c2c05181d3013245cc4a38f3f2dfa25641f196feadfb198c43f96fd12c13cfe43f8961094e2524113888311021994331865d110a585cb7f960727f243ecb2189591f2e0c6488484ed28424bd44a7843d12c63cfc13e92a912b6252cb56880b10523a2c7f3906eae17221443f89610dc604ec331970b129246944a491fd12b2585cb7e894706ce5b0a8d2c961094e4692b85c88510fe258411396f90dbe1b84371813b11061994331865d094e5c2cb88961727f243ec8d29231221250847a090a512965b949f94f4186ba0374073970722aa0ccc19793bb12c6255c919894d087a2314a89c8972a255c4643f89612e2203740738e7f065e0c944ab8f41242a256ca5fc809266d3d0643f8961094e220c87d91a524625bfcb03910927763e4405e942124e625349598f41297d5c4643f89612ab6251cb8896ff2dfa2562b88c3e32dfa2562b87c96127f2256cb8780dd214a4cf2b87c32f12ae48ccb86d215266d5c2e4b084a7044e04ec2ae970b27f2438c1f1835112b213b44a3955b029a037407381df1c6643aab85cfc7094e4194887843d0886258cb8390a52ab64aa44a3827d09d613b40fb81a12e130f8c4ac570781ba039c19290eb27765c1605e94c8ae07039c73f96b6aab7010ca9a955b12955be64b094a12df15c06abe93349e7f4c7c11b8f3f29915bfe43f8961094e0d8487d5617ac2e256ab7ec95b12964cf488884a72dd15bee8aa88bd2a6a0372b7cc9610b262524253836721c55bde4a588810cc62214456888f27fe25340dc908103be055cb1e5535a14a4fca9d2c949221247d28efd61723bd53fe7b794fea50f271c94356ab9c565aaa970d2e127493efe7df8ba69f733ee4a9a557daafa0ddc4b05371826225242cc813b12a142762cd909d12a152c650494b0add3133cb74563da0fa58f2b03c87f2c0d3d4e4198f52a79355649e455a9ab52256a982d30512b55a4e2679692a9ef1afca7b4e3b9c764dc2a4dd49b12b53b6e76d8962a79f4f3c4a4568fad1e2522ab8c0a32ae15416a828960a2d345a44a85175a2ea254280ed01d12c1540e26d9502ab2356444a651fd846a47f2a71c06529c547c6b0b91f0a8f724d4a3d535b90724d6ab2ac8852ca9567eacf8948a8ef4584a3b546fa2c251ba9b0d36112b552662e69498adeb147444193b8ade74a8c94956f186a2482c74b83a4addf42ec9b096ed908e4eba982ca1326095bae4a7823d087a4a4ab74c75f2d255b9e9ea8a13266d5b96405895aadc7202c84654af906652ba82cc837283d4b8e66c8cdb25c63352a0acdcb10fe376c80854d186660cd48464f2386a20d749dd52c992a218bc49c9454ab6b1adc92456b592a218bc4a09454a15b20dc3ad90acaa8f2234467502da01640948169547129a309caef90d51f0a4db48108fa920525ad465a8bb5198e40cc66e8c0519f230549c893a12b6a4deab0fcceb19d232f465d87250e123dfab6ec961106e24c491e56759e4e232aafdd5fb12993b6e1278edaa2db251c28c84d322d941d64a8862f20914f3e28c84ed27d94b1eafa92c712b152eea5d93cead1f164c28993eca29324f48a456e192a21ac4a2356db9022230a827d07d1d72244c92456a9ad525862924c96324024152a13c069034539fe06e8e7f01cd3f3e7e780e2ad3b25340dc969c9daf3ccc76b9426ada70cd419988c2a68f24f4b67965f268d55c67e880a12ae2199a76dc40d20b947168e2866cad77258449e85930b362524b5d87991db6258cb699249209e21fc4a396db20e6507cb70968f2946026c2da9075297652ac24e96752cbe4d1ab47c5930b365b84b6d89632d1e24f443f96dd0b262524b0f904f128e1e642cd863f0c8252ec46788c3259212743cc89490b9641d44498f651efe3c8c3dd895900ce53449f0832d281a5054b2f90591c6a59d2b47c93d10fe252482789472db6587c4a796a700ce5a3c4ac56e1adb63dc4b7056a7ad4e2522b70d6e10c5a256ab70c93d23795b7e83e842911915b763cc866f0cda16d483a850d0a2e52ecb438f7eadb720e44ad524992c2492441c895aadb3224c7bf505989a2137c8a752e399a657dc9715271870a2592924d6bb0b26166c4b092c910fe4922b3ad67524e2488c1d1837b20b15b5e4a6924d284558aea0a8a0327a149264a48961045e492271bce372c55492649e89492c3e49242e38946adab5b0c4a3568f927a256c404875b268d5b4e4b0893d2da65a3c4b0893d20e55b4e4b08f372d1e21fca0f56d1ada2258276dc96110fe3b6ab68c8450f6a48f2b67c80912b53b6e4b0893d1db641ac46896bb25925b3c3fd9074ad9f23443cc893d119e222c83a4edb92c220e44ad4ed99db23b6ab5dc957065e5aea7c5c0f51f155b3681f937b1a4a4d7e9c7903d2bb233bab61c949045e4922b5dc9570b26166c4b096bb12b25b0c43f935ead97103421b543f82b24ffab64c2dd268d3f164b087b51f894d7e4b08845129224f4b0f922305ba44444a556a7a7c2269c8cd5223874e27741cf56c392c25aec4ac8845127a258cb61887f20e623444a585b9244618a4337852f2d4e4fcab61c9612d7625644228957127a5b0c16e911112955b0eb618961127a5aec4ac88450b36164c4a483a710fe587ab61d6bb12b2)) (q (ReplayFast.packedGroup 6 0x53bc98186ef129618bc4ad54eba6e242eca7554ef929a10ec1fa973128b2075420188851296256c75593bb238d5166b04945929dd5cc64ad845908a2115c22d83f51376100c0ee88852e62255c8ea94a51c065bc49dd973312995cc6b9889bb03ba3f34b9a94a12e6e553437757378c5e252a7e6c3f5110a4554461880b12955cc622c845108ae116c1fa89bb08060774442973112b63f3470193bb129a5ccc4ab832f2e6b03749df90a52c0a251ab99d06523aa467440483a511963a144478f7d12c63e44717843d21564f8c4a7855125353f3674b96f1293e3f32b98c95b129626eca5083f508a25cb4981894d28e6075420188851d564eec8e3572f85aa0e7ab96c6ef288e42ec13e572b866a0e92b94d0bb034d532624c838107495c169dd970529915486a96952101b95c9e4a0895aae4b223c49b88c8a4030944900894d0d9e258a8dfd1bf2ab549d68e6875b24e95c8e096904ca8b3097c9b8893728b258244a786cf04a22532b90c25d217655347fd571f92c210ec1a890e2ac134dc412f94469c8f391cb0455558b7e5552b15d62b12ad5b2e19996caae3b0c949ee571ba2aa038ab8cc6291ff55c5e2c986eeae2b256c426917f295e1ffc99b571390125c327a0d1f1073d55f64b0883920d5545e4b18fd323a6545a94cc4e725315c36b0b970cac5358a44b0543392c642dc5099432a2fb199c8be888912c14426884957d12914f4e9e989f328193f9e7e38fe6ae233c244b34fe7a21204449f656efac2e20f4b6a8958ae0f4a4c74f94529e233354afb8cd2ac0f462c79592389da7203c4ab531daa362532b87d70f129d3d6699b8f59247d49fe317894a9dd34d0c4ab4ed1a39a4cda783cf0712c15bfeb2493feadab5b544b05701ac2e23bcb214f0787c65b561b090f89dab4dc436f95b1aab24fea987c94f11ba4c3ab87c8d50d6e443aa12c62f12b54a7e4a584cf1e7d427685296ad213a38a406e5689816e5a2279fc94b27e6423e85d862f27f9427685296ad01ba3a2c9925703aa6a5c0a844c8952111428e442887f2146427444186650cc619748478f3f12b65ad44a54f3f92c23cfc1a891629e7f458c4a886dd0db23cfc9b8929f12c20d9c4a4910906ba5534766894d0d62253c10d93f92c2e5094a10956f2e1e074c8da5425a7f2585c4b0836112b20d9c4a484ed128e45ccb87508f910a21fc8518951213a3cfc9b889610cc6423c1b3835d06a22524a1295b126062534766929fa14a4cf44ad55b1a146254443f896120ca221484e8f3f26e2220c331865d28aa22dc49b88ab12c610f44a7910f25ea3e5c7be809927e64294ad85425a14625444ad862f12953dde7bd9272a11f21fc4b08231211d56c676696fb81ce5c2eb85894c9d9b555c0578099277643ac06f54738876110ca39508f90fe2584851909d21f6252cb0b895107c6256c4ac89410c5e202c88891f10eb6423c4ab555781ba039c05d90eaae1714949594f3f92c2164c4a4836704665284871509da14625444ad909d0c5e252a84ec6630cba42748b9909d10fe25848518951293a253c10d8f3f1ff65534b858963244a43a44a6895b13b6198c4a3894b2dee47b4405895726864dc419780af013243cc22190df236a47c4aab509d90fe25848518951293a253c10d970b12c63cfc7fd922512b6276c2518663110a077c84e8ecd12ae4dc440496fb128e5bde4a584d326795bee43f89610436198cb7d96f711893b3643f896121462544a4e894f0436256c4ed8663213a4dc41978ecd2b61427643f8961213a52842c990df032e5a9a766d371065e47868f691e0a9933df49dd80cb29915c2e43f849912c13cfe49b9114a14721fc4b090a31e7e126c4b1893512b53cfe79f90a311565c2c43f89610276220432e895b126a258c4a582272a1657ac8444f3fae1621fc4b0822702764fec79f90a3115621fc4b082270cba22147668f792c5e590c7bb89cf12b62564aac893512c60d9c11e82451292253ca24894d284a4a7c76a87572a02252a766d5591e7e428c45c88b710fe2584113813b0cba221476690e321f6256c49a8963047a1214a14910f293e0e8c1f18f7b239a252c4ac929f2c1a5b52766cf3f214622ac43f89610cba256caac893512c60d9c1b0823d048a44d44a48959129e50a488794251d9a3c047bd929f1daa1d5c8bd4f3fa14622dcb85887f12c2089c09d88810cc6197444296172c863cfc7b78f072ab250a411e8963126a256a783c87f12c2089c9fd4f3f8276256c113893510ce258c9d795eb1299428e851894d02763cfcb0b887f12c2089c4428f0721f25c044a493f92c86252cb85888311021974b7f89591da2258c21e894f1dd2421c93f93fa9dd320a44ad4ed1929a223c768882912b53b464a5813b211255649fd50a382763cfcb0b887f12c2089c4428f0721f25c044a493f91d22590c4a5970b11062204331865d2bd64fec9fe89632ab208dc851894f2852443c7b78ed11dd24c7476992f51f2e2234b038f110992429404c97069e0f21fc2538960adfb25349dd90f32a5a38b48e355eb893657aa79fc13b10fe2584113970b094e252c79f89591102198c32e93fd27f642ec954926912b64a0caac96fd1da61d5c42f93ff1e0e3b2cb77894d2102253ca24942922f658bc1b38948addf42ec9d796ef1ee2258c8b49428adfb4ff4934895b2506) (q (ReplayFast.packedGroup 6 0x1e6419a8957094e0d9c1cf95d32e56047416896ab243e258c49a91a924d145464a590bb12a2202c97f85130f221e6419a879725ea255c253836727f64544aac89351166258caf59135260214a485e8586a5ff455497f80e3268658f485289570cc252a425383671f9a047294fd48f2e6e254494f8963093604cc8b4529fa91e5cdc1fa89bb110a252c94f90bb263d45e62d885c112b645fc7eec93510164d8294fc95112b624d440588cb025a223c94f531f92a2256c49a880b26c2232c4888917263e04b42538fdcadd7253cb75843d0302482a94fc94d277308dca015339926a4ce2a47c3f51296523cb9b89bb03b6077444293b90cc2196c289851d0a1e14644a3929f128e252c4a884a702724ff49fd954d217655644ab955b102256e406e915529a2231ca8989631ece4fbcaf5916b1f8e25344a7910f27ae256c44b85d122f2239c37b94af281656ea94fc951217a04e4aa6895710221e3484688c712c6225c834d5eb12994ee6a47918727721ef4b9b8951027226ec25393fd21760fd44a581dd110a256c4059513066a41a44a385bf253e58f406e551392a2423446389632bd645aca8953b9a91e461c1fa894b2e6e25444dd888527da4f3c4a3895b1016129c09c93fd27f642ecaac9069211a231c4b195eb22d625344a78897112a18dc97a867327721cecba25069910a0fd44ad973712a204e44dd84a727f64ff40ee833520d224d4459896322d644d489b894f0a5a3b742a88fcea0d342ec4a5895b101641a4b1a954d20de255c7a9875b24d141a646188cb0f221e5c97a894f265708dc11e932b1299544ea89894ca91f4dc4b9b895107ea26ec20181dd110a252ca47896312b6202c49a908d20d2129c4ad894b27fa3cfc85d92ed26c141a69b8853b214a41a2a47d37112a257ac8b5849b27fa3b544ad894b129a253c31b962d128e42ec9b8880b291e230ca9f967722aa03749df953512ae1d6cba256779296230c4658f27217625344a786370b1a164497885290a761e5cb3b95e325ea17642ea94ff2891523e4a5880b217625344a78637291e27dc2c6859125e219cc2d8924b208a2254ba28f830eae5c6cb3b852727ed5c6e4a7950124f21834a24524b9166492aa47c94b129a253c31b962d128e4dc4aa68957291e22cc8aa971b256644dcab4548f8eb6252c40590bb129e18dc822948f112e5d144a5880b129e18dc9b8867327fe156c88685d1221e3e64a5788e7296a5652ba2c5b10b8252bc7c193d52e873dd47b89428ae83129c9fe5737ae6e25044ad573f86325322b9ece2f23695cee02189569da31e344ab520d929e1ac431b929b269b3de4a24554d865e4efab1ed34312ae556c8b65735908652d2b98c94d1fda436c9ff542d9fee25e4a16573787ea2214b9b88c31296202c4ad54ef9016256a97bc94725ee4f5ab9bd73707ea45544ad94ef129a5cc44dd81d503b6100c0ee8401110a252c317880b2e72232cb9a80e301ba255c9dd80c1017e42941a8963d2e4255347fd84a7269a4c5c1d291111c4a47c41bc920d1c7d58f6405862f129a4cf49fb85c12c795ce69b8813920915cde1fa915512b653bc4a68403110a14fcb9b93bb01b20d4489b8963129618bc40590750dde232c25393171232473484f573792b60cd4a77894d2e6e5164b9c894f0d72252c317880b22321bbc7fd859312920d9cac18ed1073d5ce6840862f12955cde1fa895b110a53bc0ea91c71d56252ab8dc53f2e355cce1aa8958a9df256c0ee94ef110a0fd4b99895723aa529406e973706c225643ad8809214a252c99e862f27ee1744ab0573783ba100c4dd94ef110a0fd4b99895723aa5294071919d1012232c447896309325cdc89b93bb01ba42943c9973103aa4eaca649223074a3df4b5b8f91017a4aec4a5862f23e2482cb9c86b12a9a46d2b9cc7b92d6a5ce44a7908b23695ce646e96772a36243ab9bc94906ce4f8c7e6d6b707495ccea77973107ea26ec0ee88852e663f344a5552dac2e54b27e6c95b0c5e202c46188cb111e258cb9a8593066a25241b38499073e3f7c8e691f112b24444a96c83724155cd68aa9734aa7f1ff4a9f5569a78655a2943c367073d509640588caa2a30e7cb0991cd12b249a48d4c83d2c315cceb9981d513765cc48d4915125261ac4377942512954546aac894b0dde18bc4ad51a9a352252c317895aa3531bbcb9994ef1376556435f896309365cc435881d5236a253c8d481dd22a20cbcb9a895aa2a3258c200973122a249247599062a2a3100c4428381243e484c08089490a26461ca18895922120b541cf895b22a24a1a8d4d73329de5cc41fa89bb03aa100c0ee888523521bbcaac86bf0d6246d44b1894f0936554c82e941311923a0cb5b921f066a484ca9681011292144c8c3943112b24424b9751a9929618bc4ad5733ae66252aa77c94b07ea5cc444294ef111e232c405895aa9df51649b894eb2e6609bc4ad862f1d56202c377905d119619ec9ff951f0b7216c42e0894722ce591c9b093c7a78e2562b5bce991d0a5adab99d07512b55cc61fa973128b24dc420188852e6653bc8d48fcd0dde51cc35b894b129e256c755969c9f9b256c317894aa353419498186ef2352256aa77d73307ea5cc4a75937108ae26ec0ed8885087a53bc4a79303111e51ac4ad86ef278a232c31687f52aa15cceb98937112c6) (ReplayFast.packedGroup 6 0x421c76b542da85a251ab04c06503394b8e971823525c608a4b044fc592c223743da9406ac1325844a8893f2c1214cc824560992a218bc4a5567d8d1e19baab4cfa319be4b1c679935f19de5dbc9b790312ef635cc9728d7125c336b497052e3a5c655a44b0893b25c659f4b048963047a253c4b088370a2e14347e2961cac13258441b960923f2253ab04d2e312c2422cb3e52e3acfa2544971836712822544902960921614b8eb3e8951240a258449f91b11ff54b1e96392e2ac7f58fcb4f54e7a9ce58fc963931f2059593ea73963f258e593a899d4e72c7e44ca96fd63f25bd4b76b1f92dca04358fc8104fa1a58e3e827d1d2c71f454506a73963f22814b9e96392e6a28758fca739142a5d3539c9745379a6f2539c8115027a9ce4de4813577fa9ce3012bbed2c719655dee98f8d229f7f3efc5de4fb99f722e3abbccfbf177d5ddea738c06aeeb539c6045773a58e32d2bb8d2c7196d5dbe98f8d24aedb4c7c693576b9f722e32b5fc75b101e4f52901c88507ea19baa8bcdad2a2d5d8666e8cc319f25d8284bc327212d59de99b93311ea64fdaa6ecb0729ba59da88fc3f1079e0a241ef8153223d448644290e29c6b251c71a9120a12f0a1c88357699232232ab3ed67d2ad25da44a090972cfa5da47e8920320ea252ab3ed76912c220dc097967d221242c2b3ec961127e21fca0f4fcf92c603cc7e75665acca466a933d65d20c6253abb4c5170a1a2544bb49267094e12a4250896112c659f43da887f2d8a3dfa933c9510a2e143425384a9094225844b188372cfa21fc93396c52d7d5da64a8812d27f55d9e666938326f54afe95f894aab07438c754920aa97352e44a8532581324c92a40c87f2e9142fe85f8960a6f74c7c6668cc919c633dc9c88f8f26f652046928f112b054cee99d894aa3cb20d48f2576584de58628f1d1e317015d8e661976199b25b3698f96ccaddf20e4b77575facbe44241cf56cd99ea5b327e1c94f01e646d292ec94909e65082929c38124a53f267e4894ca1eb43d44ab53799f7e4de492e894f1f864dd45e1525d9f7e54449bc4fbf9f722e547df55f5a4f62e5a963d2c712ae57d492e8958a6f32ef49bc575d8b925d6e4408666aeb3126490f949ea007400c4a8575785aa3b4c8f850f792c2126487b5755a3823ff4ba9c2cf05b22592a13d161284e01a44d890669f733ee4b1fcb4926e22d1aa45d48b27ad429e2dc90a6a4bb4974b1f89469c2f18dc70b550faa1e251a796d0131ff23cb47bf5751a10e4c6c7b793d4a20325240509100ae9f24ec4ad574d8a26199aba5c36702395d2631d866cae8f221443f93f8a52b23c4b214f2b9e564a52984c5b1261145b64a385bf22d956564a7863725ea443ab40c6392d0155a6116813306ce42c2b8dd00f002a4d9a925d679258a1cc47bf54ff86c65a9ab3bc559129d57de6668ce119c6334cafb8cc6ac6b069c0fa93e6ad4b40c49728d732d493f3e07d921f1efa3b762059054acff59fc4b0563987c658e2ba2d16f12b141e64a5880f0c5616e483c55d1910e1734ae855bb92b61d6c41b9336abfb57f44b156978df65a5a98fcd212cbe347a7e6d559276e42dab1ed3ff1dea19c2980c90f283e235410a894ea3533be4ae3516fa2de2582b55d48f03bd5cae1a7837b075541a60a58f80ae07585c47a9642a3ff4eecb5b91fe9ef318bc377570989da5c22857c9491fa242baa67d4cf12b538c6a0f8f6b2455544e4b0922b141641aa97fc75b27565bae1b08958a2ab202c4a55287a17618b49fe558399864e3c66f8cf2a2df08ac7835621ac42252a8a8c43d042a4fe28e6d109239a488aaf4d5e912a154a61229528ae6f18b437754ed81ba53b406f548fa91e2524b9b8951025a4542b0ec2452c3a2532844c94d1e9642228ffc44323694546a479737137607748a891ff12a2256c8b784a727f545be4a4825b22de560c93491cd066a4a1a8b7c94912760cd41b392812336063c90551ffa2a2523c4a4973712a20fd44dd81dd110a252c8fe895b12b2202c461908d1276258c24d836727f6466cb61818f128e47fc90591cd090a527cb065151ae6e25444dd84a727f9523eb9b895107ea26ec0ee8885291e45448b79155094e4ff28aac95112b24554a3dc3350f32255c25383612e5d455685d915501ba4294253894b06c2256c1cf880b239a4fcc99885c129260f8c49d9281241545be4a59151291e2564b9b895107ea26ec0ea81db110a45bc1f1895b208a202ca3d84a706c2230c84693fd27f624ec4b196eb2ab208f490592ff20ca4a7cb1694292a26251c28e80690ce6067c2e094f2a2df4544a4789592e6e0fd44dd81db08060774442916f0b7238c433992ff12c64234405895a9c6325442898519128e556c73f80e7229e38c47be8f99221a3de44b1849b2bd64fec4a688970a4a44d27bcd08d1016256a97fc951093645a4af5915ca2a35cdc09c8950a53f419421e910ea91f523cb9b89510266256c94f894f291e5cdc1fa89bb03b6100c0ee888522a24bfc7bc8963211a202c4a54f79a08a51ec85d894f12a2126caf593fb129a556444b86371296202cb16894700ca0d9cad6811d221e51247bc959d0ce6144c8868f992e0551ee4a8947b112a41a44b152ff93765cdc4a884a727f945464a89151094e4ff28a8c951217645447e384ed035e06c44a5880b25fe)))) (q (q (ReplayFast.packedGroup 6 0x4ab27ffc8851ffd5c064429700afcf43acac957e58ffe20cc99b505992c21f0482c4e379d724c82b91cffb2e465d849028e36aec31ac47fd55c192ae3354ae09760afa330545cf97d0afc7200c2e293f2ab77256c40795baafc3358cb258d64afbf20dc888577f92b20d8c4ac806d05aa4702afbcce12bee335281ad0352efd5f7625492c8accf01b4b3357dba6c22562becc36305aa488aab3c88b2acd5f5e40594d725054e469c8976c9f4b3e94bb857d5acbe0e9ab66ccd92d995df675c9352a81b2ed4a06977ca6d31afc37756519296202cb284fb7a9f244c2932d2651f6e4da2aecc9630d9249aaae4c0c72b913e3e2dc8666a7474e8c7c795d919ed5516aa28946ab1b56347bf8ad30a4a2b52873d0e712a15f4eae39262afa32ed4819536f92b645fc8de535f9f464b1c66f8cf519de4d7c9b7976f2ef65a92bc9d0e712a13e9e6668fa727065e4abe7c94b1016553abe6c94f044248147be947326a55f2e2e393e990fe199aa7fc33501b954c6a988f9329c94d3e971934e9def405c816577d929e3134bb1939b2ef956be88495aeabc720c441395e29e43585c93157b3af664e6aa06d40d27414cbe0a6932eaf573e14bd55113905a21047c157b99d7211548354e5f9cbe5ee29f0c9510c523feaad2d3dd29f551f67c1908328f95ef68f08946a69f4d3c4b097bd2f8256944a5887f27c215e42b7850f24563ae44699113042612a4ac3895b10163c82889d7c120ea256a9f0d34f12c25f04ad2894b27c2084c096908b222642ec4ad862f2805444e9a789612f8256949f0812d042621fc7e891132b0e3ae477b5113a7c204b49a7896110fe252cbde97c12b4a3f444ad880b29a203749a18957222653fc4ac53e1825e4f844ad4f21a1ca3f947908f271efd3bdea8994ff12b14f869a7896112a221fc4a597bd2f8256947e8880b0c5e3fec9f0843301ba4d0c4ab95f122265a9c0368958a7c325847f289132a2653fc4ac534f894e128c09797c112964d3c2b7907512b55da602180dca69f3f448fe895912962544bde97c1269e256c317880b1ff65da49b0534f9fa247f44ac97bd2f825694110934f1296254432f888106ce44049f0919b128e256c0798fc70c5e202c875936122fe037485293430c02255c77b93e8af83250c4ad57c98b8a251a972d2e51ae14f869f1898b27c156964a797bd2b4a23544a58fd112b65f1c09697c904525f048848579233601b44ac883723f15f264a5895b2b4a5ef44a784a72f8f2544317978cab4b2584ad284a712a156964b084a71296256c317894f2f7a1adc7fd57bdaf7a5692be2c80f09a64fcabe1c94702a63a749eb57c192c221fc91554ff80da53fab04c14d2c1140568109014ac4b4ffca8f93f722c2251c85280672c495efe2d8866f01ba3bd48685465a8ca1b42bdec94312b55696ad2895aac47010cb1157bb9d1a3a649f155a592c656942508950ab4b5694bdd8961066a258c4a58fd10c5e04bc40580dd214a4c9cb2f922310fe57c2993d337213e4cc49fb8f6910624c9abddc49912c556964b1849912c656942508950ab4b258c24e95a4ac6f58dc4a655a592c2252c40590e49c6f2534acf919b1c6e56941b683572f730c7cac955cf92b23404ae7937aac7f1fdc84f5025a04a58fa762cec51f015e9603697a4af6f256c40495baaf6b48944b157b3a7425ec65da940da0663052b50cad315aa032cb5055f3888257ca948c23525215a5e4ab93d12d2e5032a30cfd122c227c4a8752e5aee64b92b4bc9ed2d2e4f5a804c6d12012518436957af911e534a952c8a11efd5a865698ad52b1a5a8495257aba0425eaabd6c353272d3dde7bb8618ad3f5a7c9c957aba726405680a969fad3e4e72bd3d0071f094e3e9c7976ea9f3408480a57a9a16a50f2bd1d24b19d54b8e28a894725c6256403385131fa25e8c4b097a929f25e9abd4d2e312b25e8c4b08515128e019c2898fd112b608d4bd28951128241d44a55107851a441abd1c515128e4b8c4ac80670a263f44bd1895b2f4e5ea2b79d6f3129d5ea649d894700ce5e9483a894aaf4b4dc4bd257a78266599abd2c36323355e8e114823512a2256c49d887f045e08744a7894b20ea18bcb41880b0a6214bc467933b27ee17047b38f8320c3236c83057a1a17618bc955579f92964fcc9fa8ef52b8d3b764b1843d1db95e76469922aaf373a6471b8f7caa2f545c4ad5799a1ba279490557979ed24c9abc6d78d12a15e564ac83e105224702bc6c933222d4b8e971895aaefb44c47d392e92efa4e7466493932f195e4ebbe8cc92f1955ceab9977caf2307147be578f9f4e5df46649788aaeb0d9c11090f6a86b48e4a1a88e32ae95e366719788ae6b1724b9a578b928e4d9c807800f00222592bc4cfa319be4b1cb66ccf92d995c6eb8d8946ad9b3e3cb6657879402510abc2cf9b1f015dce9b7977aa94f2374a5356d192c2234cb684fa99f525dcabb1cbad29e62eaa962c95719a64b1466e9762a4e30e2493856bb92a2258449e96bb20915d9e9cd8fa91f4e5dccbbe9766a06740ccbbf50239f523e9cbb99022ad0716c4b41578392c224cc46a95129c7703bc71d57819f4e5df2834c15720d1408ebbe937aa2bb4edc11e915ca9bb5374582502da72a40ccbbf8c1527424e1c7d4977326f65df47d3931fa7364e64626939d2a225a7e89892e8a163) (q (ReplayFast.packedGroup 6 0x4f9ca7195a4ab9357244a656418142251c052894f2332484cb8396c7030a590296ad2d506be5df2b5dc62d209612a425196baa09718b449f904b066621fc83c957101ba252c2dc90a5267941e649f95f1073e252c2dc93e1107218b497190790cce19cc4ab96132d92493c4ac92370c323dd48d4545fa8be1b4a9f3d3e7233259929f3c35301f64f9ab3ed67d1ff54a5e94b894ca7c3252c2dc8839127e08bc11a8229043a4f844a7887f0cde1a3c8355597b0260ccc4ab95972f7a24fc4a5862f09b6203c99356098b7e45f2b5cd5f1244553c68b394f0a16f258c1d2837f216d55564a585bf09a66012b06c957101e01b403289592c1a251abded7bd1fa2028c05089472aaa252a707d65d2b695ef6bde959f9016252abded8132f7a0cdc4a5862f26860372bded7bd0c5e252abded8132f7a255cacf8e0f127e0cccb5c4e0fa6b220dc4ac806d10fe4584333893f2be2383aacfd59f0c5e252aacfd7bd127e604cbdb895900da567cb0b918d2c124584b7b8946af7b24fcc0990bb2f7a0cd446091fd12ae4d0c06e51fda3fa230419a90bb10fe57c4abd839f074a389c72b97b7266e427c4ac8827106201b4bf88e3b1d325c8c333866d22c23bc4c08935b22fe3e0c70f89631ec6252c993951f23b6251c709828d1f695c8e85d894b28ba4c9a8fec8c1066a42ec8fe92fd12ae4294abd9326af7b42ec43f98132f7a5c8c333866d1de25eec4ab83371296202c9a180dcaf7724fc85d887f1012233c404887f2f7620c419996b8af7757c4861833327555c8e85d981323fa5c8c4ab51fd866e603c97e5723a17624fcc0988092b3e24fc85d97b712b201b443f8809119e604cbde97212c2e209c41896191ff65c8c8b0819f1c9e47f408e8e151c760ccc97e80e3073e37f4ba95723a0fa42ec33993cb0cee58847f657bdb0265ef485d972312ae0cdc4a5880b26860372b91d0bb127e2024b9197bb1062567abddc93f217621fc40488cf0666252cabd85b1218547f649f95f0ae4724fc85d97b712b201b41b18e0f90fe466c28c89470666383abded0bb30261984bde972312ad5ef619b93bf2f795c8ec09887f127e2024bdb88cf12b25c8cb0c959f86665ae2b91c06d20fa21fc7fd90490ade5c8cacf919b23fa253c079910906da48acbdd904ea9ff4a8c4a75813b0263f4443f80a30142199c4a385bf1295604e43f981312a208a44a594ff27fa256c49d94a51016255c7ef97f72be2607aa7fd81312962544114887f12b624ec40594ff1186255c19a9816b02721fc49e98133036252cb30895712b624f4bfa981ea9175feca45581b927a21fcaf8895ab027604cc0d895aa9e7093c4b1581b929624f443f981b101653ca841d5072105604e4ad887f127a255c8ea95f130260e7a7efc94b10fe46cc4ac895b1fbe381aa7fc9510452252c43f93fd2176256c40588c3268653fac0fc80b073e0cd4461581d8c6e5b84336856f25195da6bb48946b037252c405862f26860372c0cc68f0cd942be8579602b02f256cabd894b1022252c99f90c921764c9ac0ac6370cd9604ebf990a501b9604641b935926b6256472797f11c2a5d4ac07d155268560364ad893126dd434e4a590d3298d41b61fa896111aa41b2c05c94b27ee4fcc2de8f9ea35746ac4a55809927e55f2c03c93321cd6016c02894aa5ab0d8c4ac893f106e4b52c02c80f267558363ad960cb0070e7c1d2965f243e526c4b153b1a762255ac00d05912b15ebe49b97aeafff256c4a091109f17159c7c557fd928246729a8c94110164d428edc4d3128e01948ed811caff738d408e4ef79f4a3bdabefd7df12b15fe6bc68962a08341f4b2e88c4aa2f545c820529da53a41027e9cfd320815fdeb2f9348a91b1ff4a4657f585aa5fd44ac53c18dee4f0285bc8d50d6e42dabfad65f2fbd5fce4a5893d2cbe54344ad862f264d5f7e49e97df12b55fc61b1806d0239428643d90a0a3db45840a691ed128d391eb2f9326a9e70cd44615785af0a53cabbbd6db12ad4d4eaa19352a5af597c1cf5041a0825f0496b577597725de273dcb891f715eeebdd96b71cf63df2bb8c337277d50b64b088dd280d38e671c942caedf3e7ca2655ebabd625429bbce851d164922921cf7324854b8682a8eb39d66504a972d2e525c14b1e7be841728953a7e74f920a9f473e8c96350398c5e412281dd07d22a54d769ae91bca98f252cae394c6a6e717bc43c5773aee64dcc81d577b847a09f2b11d623128d39ee73d80e2a07740ecbbd5779aef240e27dfcfbf26ed5db6bbc93769f733ee45d250299f722e8abb5d76b174540868109028a07f40fcbb6503da07a5dba7d5cfab2ee140e681c9774a6ef4ddcbba5037a06e5dda89fd13f2eed3e2e4a48f8b27c55d56baa8958afaf5f5c4a551ffa3fe253ab96d72d27f54c9e993895aacef59dc4ad5281af824a02a58d4b112b55bc6b788960ac2320c4b084f539ea6256abf2d7e512b55d86bb08950afc75f8c4a55667acce2522be2d7c512955d96be097649f9b09147e64ea19d42391a857c50f215d42267a29088ae335c644a8515189364542bf7d5eb12a145268a48960a2b345848ac57edacbe1d92bf5d0bb03695fa6b2f82de9e435f0479057b9af825ee2abad57512c15e66bcc8960aba320c4ae84e359c5638d29e9d3d312ad569ebe095a6a3fb47f44a452ada212) (ReplayFast.packedGroup 6 0x3f440519526a163236c46e90b0a55f019495794a8a99752544ad4fb7acba41727a8d593129952ae43f90e529563d447c1539fa7424e7c61392e924f63eda80ac33506664392a9dc11d27c601948b64fa19f7e30748a2937f20522ee489f8c1921aa4db47d5937920323e847d48ccd270640845cf8bb5206630549d0939b2f0233249bd8ce32f123fe49c9953b2029579e31f95e6a947202c317934f0cda199c7789560ad733e74831567b901e4c9ab43c7f52d0d5f1e0a481531f01468e31386b31ff5565e2d8963ca92b04bca4a959730264d3c43f91a3127e252c88c97c704da12844b191f92c2e5864b3d8666af8f565c4a5880b21ca0cd449f887f119618bc8d197c712c65ae4b2f97f5264e255c26d84d3214a43144a394a301b9565e1999596a6b74664ac95597ab2e20dc4ac8363127e4d6cb09839f12ae597c4a5862f101e4cfc993535ba3465fe4317894aab2f565c317894a9e57258c46a86b7127e18fc320917f23163cac91c5597a3465fe449f887f2be20e7c4a5893f2cbe4442737d1972cbe4cdabfcc4a9093a5fe28d1c12f23460cd419990e51016252a8d1d495129e08748d18e6f2b2d4d664a5880f09b64c9a93fd555128d39be8d189571cde20dc4ac8363292a01b441888272c2e253c10e893f24fe45849ac935b299642ec0b4935310fe2024a5294d3203e251c05097f101da5d54bf98ff7051a03946ff96b72ea60e9abf9c93f1cde209c418927f292a253c10e916126b242ec8d1895710fe20dc4ac836300da585c85297f32fb25d9280fc87f0b6e4ac4a49888b2cbe5d96b5c8962a6a724fc7379495129e087493f916126b242ec41b895900da585c8d1895706c620c4413849d12c65f668b08959129655542d892ed101e251c7c1909f1f3a597cbca90d6a4ff4d3c8d189571cde209c43f86670ce649fc4a595032f3d5f56bea909ea34739bc41b895906c6525403688272c2e253c10e96132efe468c16a97d90502251c1d3935322c24ac47ce90d6a6a7258c9a79495127e4d4c35f927f1ff65d949f45353906e256403683632c2e0b549ef8e952346251cbbf828504fe4d3c4188827127e4d4c43f86670ce651fc7c18efd203e3e1c4a55353929a4d4c9dd96ad2676202c4a5535389524d3c4a7894d2412087449f887f0cce49fc828904921fe4d4cbd24e6f90fe39babdec43d090552166b194851ac939be0978e6f2f7a24fc4a5862f101616c4b224e6f825e39bcbde893f2be2253c10e9813269e5ee433993cb12964cf4317880b20a2232c9ff91b50cf203ec4a68f87128e5b0cb1a90d925d6129cc005635a14a3b32737d7bd1cde04bcc094e6f825e4d3c333866d1de25ef449f894b0c5e202cb22d0e5066a59144b196b9248f597cab05645a5da4a0abe9d4d312ad414690282611ff55ef649f95f1292a253c10e97bd129604bc31790512fa659142df85b10b82251c03280b12d860474acb90d901e6491c196956b1cdd5916bde90512fa6252c317812f127e57c419994b3073e5fd44ab57d3929618bc09792e3127e57c424e84a309525f4c4b1906b21b219cc46896c32c8a5e7a828c94b0c5e04bcbde92e3127e57c4a4a894f043a199c82891610b6217044a380652fa658d4acb919b023a0cb4bfd9313248e39be84b941eac6b24fca4a894f043a57c4bde894b025e18bc971866722c241444a380652c6a5f4c33692a30b62026c0598e6f301a530ca6a89629cdf253c10e893f236a39bc7e794d5acbe5352b1ad2052e425c5cb1a57d38b621274251896320d64bb446897d2a4bf087402e80f7023939161d2839f1cae39144b2580d9d7210f483554d5a9aa526cc06965f24be255a9a9c0b526a6550ca4357bda92a253c10e893f066604bcbde934f093a128c254896320d623444a5862f1ff6245493195c70b62199c33992fd214a5e7aa4ad4950b72252a923d24730055256a4a887f27c220e4316893f026657c4b3395712d76466ca539737214218642bb95af0ce61a3c48750a18d161a443398579121d529e2b9856f0aea1864339869b121d5aee31688392d7621fca4a9667294e24fcaf881331f8e01b4032861912b2251c3028603214243b47c183350fea574c4658f5f10f155c643f9570a94f5274250950512c5599e43f893f2be2525409993e1129e599ca5396a71c6e047407d80f3129e422c41c90eb262e597c934827c9c6f52544a7908b10fe4f8441c862d127e3f1c036810f2d8e256471b9450ad4f599ca539495129e422c43f893f2be204cc9f096a7032209f2a53d495129e422c099887f27c220e431684a7294e3a6cadf96c6a94f4d3cbdc96f30ce5599e43f9570a92b18b441c887f127e41247fd94952cce15cc2b786190d1619cab33c93f2d7621fc316904d292a57c441c8ffb2ae24f848cd96671f8e01944ac8619128e529c9d490a10c061a2c34890b521da19cc48787f51e3a1444b6c88caa3c307543375495927e18b441c93e110fe41247fd9205292a57c48f05495929e15bca4a92a30ce54786ab8894f0c5a4134b5393e300ca03cc07d894721d64782a4ac5730aea5b1ca4a890ead775aec2dc894aad775aec49f862d209612a424e89632f26253409784a313ae4d3c9f0883920923fec88b9205129e4824ae492d52c82037485295a529f6538c1fe917cab4b15d42b9923d2d8e5252a71c12f269e))) (q (ReplayFast.packedGroup 6 0x5d7cb1f8956afab18bc4a54f5ba60e462cb258f5b2fa950fe26d9330ab8b57144a54ea1a6e20cccaf04fb7a40a3eda836c3f512c224cc8364ec19d823a847c0522192c252544a4893f20b1572e4e6975330030e241d250d9a92a43644a452b787420e2495b55f7999a57daa20c94f0d6e253c4b09495129224cca9c88d52882157ca1d5761927a5d82a51c93f20915346b0b8839106e2564108906300d2067aa65c961299625247e1894b06665344a519197117e3e1cc0054a392c62584a6589491e4204e4a5153c7ac2e20e441b93c6a947252c317896129962524a6897170d62253c9028fc309b6255c2c9833312c63c84a5195cb041e09f491082d526325fda910c96112960ccc26d89572626133c4a383a124464884a1f951b210e221ca0f543f9296136c4ab84cf128e25849ff943f0cc23f9cb138959106e56f286bc4db12ae25249f694311fce3b3cb13932d0eae2562ae5d4a31292252c7e184db12ae4c4c31797170d62253c35e86bb099e251c2c985132d1e50c498493111f8e3b3cae58f83265a45842dc8f9d109e084484f936124c6597c8e789592c2e5a3486b828323b153467e1894b0666258c4b094cb1292528c31790a52e72037406f8e291016534419990a52e72037c06e896121524242790c96129463f0c4a5862f21fe41249b890a50666037406f8e292122534405790a92bde22fcc0054d19fa225844a593112b9627ac4a380ab2bde256443f9058a623170498850a99296540c83789572152421aa51c94b2fba12744b157dd8d7e5f727e1c94b0c5e58347e1513d86a244f2b06c94b0b621704a634fc3929618bca9252b7aea625941c283a0abdf0ccc90f849d2bde59caa27d1b51362513a751c5930a2650c2ab8d6bb12a13bde9738ef6acd352241d24f8b9fa225849058f8b2cd1479e3209418ad775aec4a0895aad77256c4a596bb12c6479c31790e8a3cf479c8cb894d2d76258ca4a896106ce04bc4a595711d460f8c1ed95af12b62564b2f92150c5e529c9b0895708a64bb4197980f267a4ffc1d390db292a2584317949d129e4d3c4a6905124124adc7e1557192962534ab8949512c20d9cb06920b29464372b06d1e72c1a256c097949512c20d9c8cb96bb12c655c487d94d1073e252ca9390f9085e523c31790751e424284a5097bf12ad58364a59197129a5aec4b19571292a25841b3812f269e583488c895b129e18bc83a844320a2528495780a30142549c8cc8947110216fcaaa951f241258f44ab917f213e4d84b2f977f074e3a9c7cf92b6a3cf52544b08367025e479ca1b846512b6529c4a55437a3ce25344a59437294752544b0895b0c5e52744a788850946202c4618451269e5ddca4796bb12c655c41b3812f2a4e528c336866720ea4144bd2925f2cbe4a8c2df92ed0a7e05a41d391b5128e4d8406e80ed008200e49148e5b12c950de4a5812f292a25841b391e7110a5ddc1cf950d2cbe55c4905948f2d76258ca93943712ae584c4ad89590c5e41d484f971529425efaa1bc95b1e4322144a59527025e52544b083672eee0e7ca86965f2ae2482cb5d89630c5e41d4aaa909f2942251c9769605aab60372bbbc33506660cbcbbb51e7929a479cb02949512c2256cb5d896306ce04bc4a595af101618bca53965f242a3c8422983a712ae4bb4c07933d286e3a047e1d49512c218bca4e894f269e55c4097907520a23fec904853d1f865f3405280dcac0b52544b083672ae243e486e91e7292a25844ad934f2d76258cab88367025e252c88c880b20ea18bc4a794a1255e028c04a80a50142549c4a388812c0a55542df90a512ae58f499182d522fe5f6a957c94b0c5e202c097949512c203748529343267a255c98a92af03fe5d2a8f3d49512c20cbc4ab91e72c2e4854888894aa3cf55c4a4a896106ce43e4ab8960da92a25844ad832f12ae0c641928335025e252caaa91192c1a251c4a780a124265d2a850d65f232e4282a53d5af0c5e5d5487795d2ad7752544b08367025e1264ab896bb073e597ca538885291e479cc0e894f21ee56bc4a5581daae252544b08367025e60728f3c94d294e2214097949512c20d9c24c96bb073e597cbd6973f2ae2252ca8691e72b5e482caba83f323c2600c9ad55afac2e4442abac12f292a25841b384992d760e7c4a5950d294e523c442973f2f5a4664b2f9571241655d44a7968312b6428683a862f29425584a9a80dca94f52544b08367025e1264b5d839f2cbe55c487c96172222252ab5dd49512c20d9c24c9571066a0ccc1978957129652544b096db21f6585c90a9110aae3525411a8960accf429429e80dca7c352fc4ad51e1910a52544b094472092481498190bb129a252c9dd934523c139ae06f8e6b01b9600e4b094a12f314bf644188cea90f133c02389469f9f52bc43c54d58d623de2a61ceb52085603697d863725d7428c33956c3910a523c3335787af0e41229e5c885291e6052bdcc16f034d5916a47866caf4b253c33690812de550d64b1948928694a1616a9284a97f1d6ca5f4f87899e136c4a38957008e3f52933c41124cd5d960599096a6d324e49b457d98cee232abf9d4a126061bba7e1c94f038a3f0abaac80f2e195afeb5f895aa92b52544ad57f1a92a256a80fd1610b7e588a9a9cfd10146199aa54cf691fad4ef619b93bca3c3475c8f091c6aa4f) (q (ReplayFast.packedGroup 6 0x425684a894ca55f22343c688c4a33f467c58357cb92c25fc4be5851912913dde4ac882f1eed5efe832843d2536253c2ad980ca41b156c906959ca9435aec4a850a192a208ac86451e792c2523c8f350a990fe4882aa4ce971d220e92b99cfc72e1213b4b999548aa330cbca8c51d992b610b4be0888523b227044b1888f284a252a8ecc8852ab22704be08949129a08dc4a784a7095225847d8895b276e41843df906b10625504a9792f4a81b253c7e0976328194b7e57695df25bd5036a7c940cab7b19043385627960e548c582516992a204e425091689fcf21f43df922a9eb75b349be5543aa864c92bcec7b92f395e560349794ac7f04ac05f80deafab0a3405593d6af4f406c8128b89173e2ed49ca951129f25e9c4a757b1a6da4e1c62693a12a225ec2b66cccb19863384b665023aed6406c8128b89173e2eecbbc8c1d228a40dc60c90d5270a3e948198c1527424e1c9f29022a37746ecac953dd81564f728e0c95906b60b5413f91c0a4af26c40d1553399be33747888cc29e5740fc9af52a5a6e20e92af9c21f2be55f8689797e112c53bee471910eac0f0d84b6a89bf229940267758f430d2a40228f3c961046259fa770c35509053b8e4a78ee31dc24bd48f351a5a34a55c2b87c35d06a25f9aabec5c70ce13f2e1bd8fcaa7d70d548a64f319292255c3cc859309b6461cb1585430a923cc44a494e9217a56ae44195aaaf374dc409c9442b00f4dc404c9670ad7b0ea44d183a2a9833c5c78a881121565302bc1d1371ef93c860b99226ad3f253c62795112d3d5e3e9c993992f1d59c68759670a0f72584201835d20f548b646188cb0a8219ec9fb578992b20b54bc44e2f92c20f8c1b090dc9d673acc9244f099e123d7ca3257ab92b618bcbff8f0d250541ee4b0821b20f546061b091809d6f3adc4a455f3abe6253abc4c95906c24682ae0d01b204a40a45dc913f183243549b68fa917122e7c5da9033182a4e849cd978119923efc60e914526fe3e949bc938125ce33349c195f727465704bc491032f55598e4b084a3240a1afc762902ea0075f0424e900312c53ade97a8eb6a8131adc49986eea33f55bc5824ec586ba0d444b1921f1dba3df2726ce4d1d8a467aa51c62f2945582e4a5880b267538469b89284a7b70ccc98b53dfa0da597491293df129d52fe41e94bea7bf086c0ef53e5a7364c7c62797a729f15366a6c93e49d2b25641d38e9527be4f6c7e38e112c1650229e6c83127995b76b6e8960a15b25643e090acadbb1f04b6e506d87ea258449e906cac9716e44a5506d92b641b41fa8961292a2524442922112b2592c9b885930dc212a41999663104e38bc9168f21073e57741a790a51f860fd44b083fd129a564c9db81d12b924c92790c3332cbe0b544ab894b101e540c9934e2f87ea2584836964b292a252419984a90dc24dc4baf956b12ae252c4079503264d598e1fa906d2c962584a4a89490dc2598c4a5564bac96252c31786eeaabf557c4a74e3d895204e413e566387ea25849d89662a59f481490f89630d7e489435b9543259e46d2b25c3f512c252544a4964b2cc641b436d894b276312a419981392ad65d7c9d8564ba0da481436d83f512c252544a483fd0952592c35f9225129a38f475c922d22120ccc09c95c92ad60e94baf89571d2e4d6499295929c7b592c35b894f0d7e2534912906d09520fd49028885244225640ec83fd07f646d49498e1524ce418c0b494f7238e057c1998e3d2ea6031c717564b92c60fd44b08827299641b49028885244225644a6840d07fa04e4b1b95ee9c5f256471796b71efa0d3c1d4506da0da252c83a895aa0db0fd44b09495129241b44b1859306664dc41fe888512b648844ac95ef1cd20264ac9894d2c96209c790564b87ea25848368963110a256c91089592c961274b3194cf1d41592e4ad862f129541b60ee895b20da592c4a7894b07ea2584a4a89492f063ae4b5e9807129a06e42c9833326e207641fe83fb01c6564c063834f2592420448a9293236a4d5c933979b074d5af6317895aac970fd444289592442256abc1c94b2f060fd44b09495129248b4442951312b2256c3dc87bf221241b44a7833326e207641fe862f300e25340dc93571d420e9c20f964b240a5724b4e979b2d794d5e4ad965f05aa3b4c84f5783910a0fd44b09495129248b4a89895b20d620c4b0b85710ada165c2c7937110ba216c42c885510a645fc4a5895922120ccc1fa89612f06255c16a931325de547421593570b664faabc1d503264d4fae9f58956a0db0fd44b0949512920ccc9b881d9110a2354a9c906d2f061adc88487bf0f7215b42af85712c2e25644ad957d10625c3cb039313074a255cb25917f0c7e1abc0b98efb1dde4af4708564b87fa592c91c93632bde122c2448f91254a58dab03c3f512c252544a488852a725e0c4ac895b2e1e41b446a957d0abe0ccc2c7937103b20ff424e96070c5e252ab03c95b106252544a487b90f7e442435b88d52c0e3cac35753eba8124fac14290a52311581e4ad88312c2e05ccb038859257a54cc4a352bd80d24af2b03c95b0d6e2354b0392391efe592c7c883a724ae597c4ab909f101e252ab87c3f512c241b44429495129254e44ad88310abe1efc88486b711aa0ccc9b883fd2e1e50ec77c8f6f2faa45fc7c1963f093a3d6ab1fc95b2626) (ReplayFast.packedGroup 6 0x251ab03d60712c1400e2549002a88351044a85117a282445a8d1d1a312a14f4619a879e9f4f5f047d350d9a1b22542af9d5f3129d513ea27894eaec35d844a85667a6e2599abc3d78712a16026c048960a0a35f048285295910a4a5272fce651cbd45468a88960adbf0cd4b6f54dd9e32537299fc3352be30d9cb5856259ec65acabf8c95b094e5fc2878d0f112a146461b39274a2bb49d4be652f192b621ac431886910be4a0c4a54f5f8b8256747af95faabeb40a4afa8e7aafe32584bf8950912a13b0e4b0821521ed5d2eba588c29e6b04e479a5235a2c2075c3334f359e6a253c845821104f93cd679a87c112b248d474a8956a46b48d440490152ebe5ffc4a5578582ee5e12839d10d1dc63dfa91ac93b280a4ff4aac9235276e08ac83952359e6a1ee449d894d0c6e48d47e8851925c644344a388972e16472c1998e02a46b253431b82230cd9542643f9195292a24ec4a5880b2a120cd40969235106e209c418895904523b0c9fe93fb21765924a93964d01b948d643f91952a1204b419a9495127648d4af0965f25e148d643f91952a1204b491a894f066a252c4059495127608a448793fb11aa236c9db955912c6457472d8f3f232219caa84c94b101621fc49d88c3119e4654a4a950912b258944ab812d246a57c44a7933f2dfe4f447b292f12d525a0c81e52f1845249a49fe56ff86664eaa99fc333267d5426405887f1276230c8ca94951e6a416441b8133045a0d9c93a9508ac4b24ec4a5880b10fe4654b128827106208a4036894b292a04b4a9393fd27f6407c85d96feac4b252c405887f1276230c8ca94951e6a04b474a9527066e48d4114890f129e4ff49fd88db21764edc9a19625129a037497896489e6b2524096893b129221fc79a8229232a525491a894f27fa4fec85d9559266a507c487952b11aa4edc4b1894d22ba252c4058e5b0ce64ebc79f8fd1281612cc4a3806506ce466a99ac94910fe4654a4a893b1e6a08a49fd9559246a253c99a8837104e20c44ac894b2d0656041b888f5251a51c431b95c2ab03556443f922b2b0256dc4b1915d292d3cd64a482291e6a252443f813320be44249464f35929221fc8ca8133246a253c8849495127618fc31b894d1e6a4d043dd89591e6e4ff49fd9559276e091479c8827106251c279cd0bb1292533c03692d09e6f08a44a44f35a21225243da8f351e6e3ce44ac8229129e252431b894d0c7e04cca4a93fd27f642ecaac824528764c1c9e6806d25a14d0643f9195026648d44a786411efe18dc4a6887f232a525449d822927f655649db824512964d044b1880b2a8d48d6a4a82132469417e4a4822510fe4654a4a893b1296202c09996a92a12417cbaf8957066a0cb44614e9582720b5419795e0a8074bd4aa0574b9016252a9a7c03f0182037ab00c80b12954656250893b12c646544a7908b2c024d3c4d684a709525d2c10890731196244493190bb28055d2eb00893b094e41cc254934f12c63f9448892630c5e252a77ec1b90cd94d3e405894a9de3199c778866cac03252c4059601232a253c4188827106e585c8458963269e252449d84a9273e51f47f288c31d5625342d88f27241219cc8e386451dfa26b4333894d11863e9c4ac974b094e2564bce90ab1efe255c7ca954d05aa4eec1a78e94ae971e5ca3d979d1efd58068ca894f1062209c8458963269e252449d8fd10a324b8c4a3894b1016580485d82691f4e03748529331095251f2b00c83712b220e4108894b00d258049e3974b231a19bcbe38f9d207a3bd49ff862f135a500a8cac9631296202c46a934f129224ec25384a91fd24c8cbce88cb11864654793910ca32b51f42d89194a69f08a49a79495127626b425384a10952258c7f491f9129e252c405939f1196470c4a6959d0cce4ee4b5490bb20e6244494151f99276258c7f491f9107220c4b0c894b2d0651f2876d77701b94d6e90f8f7d08924b2ac01c95919fe404c81154dda9ba589c4a451e1a12e5d6277bd3851ded55d6b2f90c4b03b252c31585b9275d463e8318181231d4b8e28992e2a2230194034894920b22562b0ac3cd079e418aba5d617106e5d2a78ed06b283e3c74b0a574ba84e2562ba6d74d0cce4b8e9718948a07b209c81e57db92b247449b04fa788665a9619a88c2a07b20c47c1525b83025142ae7cfbf204e40847dc8bb9227e307c9c092e7173e2ed48198c1b27164dfc7d290172fa230549cd938d2f024db47d48cc92b9e54cc70d925b2d9940fea47866aaee7594c4a6502ba05633d4bb9903f207a5a928f1cc4f129e54447df8c1d201640948148bb9227e30649c5937f1f4a2bb4813938125ce253461395df23c643547c2936d2fa253e47d4939b2d3e3e9a9cfc88f28494ee69dc8950afa34084be8939ea1a7252c26797e321a54c8e43d883120d55f364ac83e32341494e9298f7caf2b5e544ac55e39296202c26795e2ab5304e44a5895b266e498cb2f88472d2656a49f957b980b65ee2a51d4a312a13a0628995e6a87f252c407943eaf0b05b4bc2534da69a443ac00c12b30014836859920d30295cf6719973cac27419421e93032536156ca214e5ba1125672951d13723715e968ea90eea28318b44ad56bba92a258411696baa7274e4c8a09007189d50de442887f22995d263c690ab221a5d22753c93d12c15dfe1bd83510745)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47449ea94af2dd547764ad90bb23ba067c831840923a2256c4058941213d47767e3806502fe5a3c9de8fd10cda508434f96f2a087251c884895b2cbe0d9cae5895720863f1cb4793bd012e4952821c94707e210f44ad819f02de418c20491d12085572e19992fea087597c4ad880b128210c4217936125fe410c4ac8957053a572a7fbc9611296256c8b0826d04ba09ac13190bb101625047fb85bf0b8216c44a391dd087a38d48a89747241658cc75594931ce24bfc8e8895726c2256489480691efa025cb114e35887a250485d97130302063cad789572cbe495471a820d1c7338b471c51dd8b7e251c4ad8941101625844b192ed213e4d84b23895900d24774b1788852da93fde732895b1282252c40589610b7e17042d889471fee258c976909f26c22564b3f962f91864ce419a947b129a4bfcb298956acff25844a0894b1016258c9769647110a5b527fbce6712b6250421e8ff72e8e5c4cb3f95ae9fef256c40588c329260cd48e7567f92ae597c92a5353a6a652544b0826b04da256ca4c895906ce5aec442967ea6a7256ca4a896104da09acb5d93531fee5b0c971962eb03b03749d5980f12ad3f6e40594c901ba58ce19a9632ac5f252c99e880b299258ba7fbd49512c209ac136895b293225641b396bb2cfd479e4ad94992fc958beb4c963301b953268528f3eab23091411e93629fc722047f152b19f064ac4bad5243a4864ac2a50cdcb2a2d40fe442903ea6c74d8c09694a0aecb0dbcbb25363a6c656444b094c9129a253c31b962f23ce3fdc35895b112a13fde4a6894f0c6e5324ac889612c5e3fdc8f3c2330cdd3fde4a6959126c658bc7fb94c9129e18dca148961129e18dc832866f291e0d9c871562f9fee25349b1959112c2221411a962f28d60d9c871562f9fee2534ac8896126c625441b38235129e18dcb1795b1285158e64b082352c713fde4a6894f299256449b1895b1fee479c7ed8961046a60744a093fcb03b25344a7895b1fee252ca64959126c6479c7ed8961046a607431793fcb03b252c405981d046a4ebc7b7860f1eea4a4443c964712b20d9caf8919121f65a927edc9612176252c405981d27fe3f6c4a397c512ae0d9c19792d72ea13f6e85d89611296202c9d793ff1ede183c7ba8fdb031618dc8d288850cdd3f6e4058065046a067c9419751242a24d4b2f836712ae258c7ed925125a25dfca338fd92ff56076302981ca3cf256c8f394b50c5e252aa5ad1e7217656449b1896104664ff28f3d59126c6479c4ac89611fee25344ad94c91296202c9ff975129331d6c87795f09fef25344ad93632b2253244a78ff723ce52644ac51e792c20dc48f3549991021ffca4c8833128e52d4a0580b100ca05344ab828b00864f5a7fbc8810c6e19ba975d2eb0ce14d8ea509591094e25827afd2e30ce55646a84895aa993252c2dc895b29925426a84949512a15326a649590ae8725344a786372e863d7abf8c80f27ed53264b084a72ae13d2e7a28f4b2b8954ce6649532ab2316fc4a39591014255c409680652992256c40785c112c208d4bf8894f129a4584ad8936306b20dbc7fb90a5211e253c31b895b2c9a5834ba88f6a9fef3fdc73f92f901cd4d8e4a6894f12c208d4ab8812d2b6253249b190650b7e251c050806512b6203c2e097f10c6e4584ad6958324164d34a2496171ebe416cb9493d4a6c716fc4b0894d06ce251c050812d00ca258411a894f0c6e56b4ad8910eab2316fc4a380652ae2258411a894f129a18dc09680a106ce4404ad695912b62443aac8c96120ca58bc8b1948f1c2d3daea1497431ed64f52ad8c6b12b615ade19b823500ca010c05080e9023a425cb5b54c992ae53244a585bf0086251aa64c9572ae2258411a97f112b6253c8b0894b0b7e251c03294c92b22258c24d9363208e5eb41b38321138e0c54bac977f2dfd4d8e4b09571129e5fc4ac88963093617042d8895b101608d49b193372186585c467836721f54d8eab881332fe2258411a895b0c5e42ec4a7959112c6126c9fe54458b7e251c84f94452176585c72a559192b6202c4a686372b224bb449a85e7213d53262df894700ca256c11a894d0c6e458419a812d2992396c1b384a7293e5eb44b192ed111e24d44709362a99304b411a894d0d625564364896309364feabd6c9472f5a0d9ca64946729155fc6ab8895b2fe254244b057f182660d9cbf8965f25e20cd41cf52f192b65fc4af892f112b21d6c1978956adff519cbfd52f1929a253c4ad97f12be208b4b2f863725e23f6c4a083e312965bfcc09893521f6479c78389630cda39b4a858f8aa5e308b4bf892f112b6466c4a596ffa322597c2df89472f9a5bfc4ab519b918621fc442967eb00f02bcc0357d7afae256ab0dd6bb2c353b8e2878ee29fcf3f9c4b0579daf3a258299ad14121fd445e88b8950a0c341844b054dd9e2a5372b54c9611d7248aa7b2c961104e41aaa92d10906c2507ab4cc535066a3f44b4c52b7929e48043685005929a253c0e39004a0475e9c81150b1a1622532ae5d5cb256d5f5e49a97d6ac375254b0d518f82fa463aaf1ca112bc53b8e78b8ee2a6b34d644ad4ec589463b1292ac49924a95836b0695249e13246478453e7a7ce2522b04d06d2c115dee107977aa6474c8c4b05565866655927e5cfcb12c53ede35b8fb6a30346044b057d5afaa) (ReplayFast.packedGroup 6 0x16fcba29343243a251a963c96106ce2524884916f12b2253ca7492f50b265084276894723963c8cba24f5792b625044a5880b22de25649b0894f26b244e44b08f570b7e16c432f92ed128e459cba292c7294e0d741b38f232cae3cc48e554a792c22504a5390f8a58f025c4b192b901564b1a9acc95b1282252c4058335118623144428f570b62430c8b789590eb60cbc4ab500d929e40349ac833312c2252c86685bf2202251a866c95b12824334b96894b12b659ac2df85c10b62251c35b95b11296256c40589611f96534484b91c7225a392475894f112ae572c26d8e33213e52a49fb54f192c6256c021978901d24d8495c94f09d635d5494491f11d61425e4b080d51e464eec84b90932eaa255aa68c9612396594c79193bb12ae5c3484950cd92c2252c4ad86e30b26202c2df894723963c8c1cf91f121265bc49dd5359929e256c4a693630d62252419993592e5a45ec4a5935912b6202cba2c94f129a1ac44b0974327964d84ba2517b929e1ac47e8855b0c6e599c9a68fc2a6b325044ad566bacba1034b3586eea01b253c806935922e3252c4ad893f12ae56ec4ac97cd129a45c48b0917b213e4c9c4f590a523f6251c03497d512b624fcadd895925da57bc4b1517b9296256c49f95bb12b25f344a691712cbe1d843ac83332bc24eac1ad834f27763edc8bd91cb0b7e251a8bdd4951292252c2c9971709b650c4359912d27ee177c8bd4fb79fa24b8c0715359af9a25348b8895b127e55ac19b93592cbe3edc7e892e3268603727dbc95b22e20cdcab5893f292a4d0cbb986df286221fc34a922aa6b3252c4ad9161266e427c9938837106227ac85289592a1e54747e895e725da258c206887f2d524742ab5d49512920cb4ab5500d8666253c8b8895b127e252c80689572b9638cc9ac909f264e20c447e89eb2a06517485289472d0619b4c0a80dd25da190c4a680970156258cac4840d08764742806c94f292a25244ad894b262640344f58947008e3edcb0b88372f113ede8b8895b127e252c99b92632cbe5dcc43f890f11b641947db88512b395dcea4a8949127e5c5caee500da92a2524989917112964cc49fb895b0b7e17044a38ff72c2e20dcbc44ff792b624fc4a792631ec63e0c46d887f121d45c64a5880b12b5397672e91711fee256c49f894b04da09ac85d900d2ee6255c40783331df95dce4ad893f2ee60cb477e500d9296458472e90bb04d609b47fb91712f9a16fc4a385b10b82256c0d781b104ba571cace8f9d201a255c8668885244225644ab91610b7e251c49f833726863a54a0f94d11d4a3f52806c94d12b624fc4a595bb12b201a4806932727ee597c7eb833321320e7c746835b2776454c88584132f2140364ac8f9d12b624fc85284db243a4054730834f2d5a4eac80690cf2c2e534474e91eaa19b458472e826b04da3fdc8b8894b2b3a3e744ad85bf128e52544a4893f066e4c4c866887f283d43364ad893f2c2e534474e90ccaee752544a4893f06665dcabe6d4951292256c49f894b2f9a203c2f989571f860cccbb9c8bf262638c2be6d4951292256c49f894b06663bf4a6586bf2e2e256c2e0959d210e2134b26909f1c87597caee4efd92b6209c99b92632cbe3dc477e4e5d9fee256c4a5880b21ca42ec131826b04ba09b40d881af1fee45c472e894b12b6202c49f83350b6221fcab0953f2cbe390cace4efdabc248f272ec94b12b6202c49f8e5d20fa3f92721d5e11c6139764a6894b12b6202c49f91610b7e17042d885b910fe3f9487289472ac20cd4888965f2bc2507cb548e312c2e40f4a3e819f1f3a3d9c82a905d02de53449fb8e5d1d3a5a6472191c723ae3bf28b8c95b1fee24fc4a5826d04ba09ac85d9171101616fc2e085b110fe43944a395611d560cd4b2f92ff12ae4ccc8e8936126ca2564be6903d28f60d54ab69772a2e342ec135826d1296256c7fb893f04c609748b88e3312ae16fc4a396eb08de202c99b965f22b95bae85d826b04da252c4ad8ff7127e098c12e91711c66255cb75880b129616fc4a385b10b82258c21e895b127e42ec99b92632cbe459c8e88edb081610244a6918f0b7e251ca4a8949127e0cdc9a195e12546164cb4794d528ee483c8214e3392b6203cae59336a2e35bac4b1843d12b624fc4a591612c2e20dc413883112b245c47198957101e427c99389eb214a251c03497d50b6256748e88f9d08165344be183f1012e3b847be4e33904e45847195171904e4584ae589571c6716fcace89471f3a447ca6856eb92965bac4ad92ed1c6616fc4a395cb12ae597c8b891dd234138ceb0b9364add75bac4a551dda2e20d844ac517192b624e440592ed26c13fde85d826b04da3fdc8b8896323ba256c49c8961129616fc97696eb2b96255c719880b26c138cebc48946add7256c97689391016427a8eed61712b624e44a592ed250545c64b0894b12b6458412e826b04c645c444291510b7e38d28b8c94b0b7e25848b8894b12b6458412e826b04c638d2821d255101647c28b8c961087a3fdc4a5895b035e06c48b0826d04ba09ac13190bb22a245c490583f307e244242df85c10b6216e44a3904323ba255c40796eb20c64c54a3b819f2d1e01a44ac8e33213e59dc97691d122ce429421094131d1a53b2719d1090dc624e49f78ec5066604048e58e3304195bae4ad8f9d0812)) (q (ReplayFast.packedGroup 6 0x8dc4b1894d2b524e7c44797d70a7a4294ab28e42ab530cb49b8895b129618bcb0b97ff26ca202cb2f9275108e11a423995a91f865be44a380472bb959164429644a6a3488c4b154bfa97e256aabbc65528794a0694090e2a5d74baca1857f7895238f409c9349a7f63fde4ad89411fed39767e892e3299203727fbc94b12b6202c7fb8e5d04da09ac9a497f712ae0cbcabb5633910a58caabbd577128e09ac85d826d1cba3fdc9a893492fee255c71493bf029a256c99d80472ee61b7ca4a89491dfa4c4c4a593ff1dfe09742898ea327da3bac7678fc7265a5eacb0b88312a3646cc8d0962112b20a0ca87910528723a3cb448e891d0e454a714c26b04da3fdc4ad8e5d04c621fc7ab57f792b64cec4a584db214a577419a833321c94d2685d8e5d27fe256c99d8ff704d6597c9a4909f104e20c47b18f831dea5fdc4ab901512966014a2e8670aaef39744ad933b12963fdc26989572fea256c72e933b129609b41359692afef5fdc16a9576a6a3252c4ad8e5d2176202c9ff9351128e3fdc4a5895b035e06c472e826d04d6098c85d933b1dfe46ac269895729920cbca4a89491e7a134c4ab84cd1d96256cb5680dd262638a47e880af2e665fd4bb95733a92a25244ad86df28624fb47758ecf12ce5eaca8d894d2e6643ca9a8cff71cba09b4135826312b642ec4a593512176556c405887f235a0cd419990e4a35b03740548f56a6a3252c405933d0a8214dc9a8887f23593fde4a5895b1cba09b413190bb12c24cf47fb854126a23af4b2897f327f1594675e8e5d12b6252c4b090bb1fee4cf42a0965126a214f49a9894f1c6a4da44b14ebd84ba39744ad894b12c242ec40593ff1fee4cf42a085372ca2251c90b895726a214f4136826b04c646b475e88c52c36253c71a89631e1a591c48c972c9e1b41f44a6896121f2482479191c6ac37098c135826d1cba252c85d895b10163fdcb28933d0a6e14f490b895712c215044a39351235a2534a6486ef26a643e4b0d92ad28621a341978f2322e603a29a9ce5d12b64cf47fb853d21761bbc35a9651128e14dc4a584d710164ffc765896104d6098cb2395af07c64d4c7868959220215348c34e3592c2252c4ad825d04d6098c8a8818b1c693af64a6894712b6202ca64896121763af4b35894d0822251c88f895b101642ec4a7918f11023e7c37792091e0a57ccb83929322165f1c7c093bb20d20354a878f932eca19c495b89589d7b0cdc4b0911f129a10dc1e68ebd129e22047cf92091fd93af64a686ef0d6e258c75e973121b63e040dd8ff50ce146b69ac91ad0152077ca7f8672a6a322149a893589fef09b472e894b04d6098c4ad880b29924cf44b0825d1fee39cc4428fdb119658cc73c96ad1c8638a4b7893bb1efa253474283a508b24b2a739ce73128e517c4ab8e5d12b64cf44a5880b12c209b4135826321765a4c8b7832f2cbe47c44ac96ad24d25f9487c88292f9e3c8c4a64e73a8be255c1368e5d129609ac131895b1016532485d93ff22de0cbcaa6895901ba57747e8965f24d258f47a9545f84da39744a5826b04c6256c40594c921764ffc4b096f72e26251c87c93f91d22256c405916f243a25644a693e10ba23d4a7fbc26d1cba252c135826312b6202ca64933d12c242ec7fb945f12ae5bdcb898947066643e49fc8e9127fe252cb5694ed243246e421b894d1d0a1744802545f9fee09b472e894b04d6098c4ad880b299242ec9ff933d04ba0cdcb5680dd28be25247218e732f7d4016aee90991cde52c67a989589c87390cad757bf81ba38a44b094ed2c8643e49fc84371d225bf47be93030ba23a1437783a121325efc73794b112b1517e72e894b1fee4d4cad791a49fef39744a5895b101609b4135826308623fdaa7fc64329fd51a68329468a9db037487c93f91ce63a44a7652b792b64d848c3917f1dd63b9434692b728be40127aec91312c54fd69f993f51eba5b029efd15112c541a6981894d0822104cb2e894f087a258ca3a94732d1241a49ef4ff7910a41b47ab50d7a46239cca764f57a6b2199c7e894c901b960164a59503300947568ea839eae5f0cbcb975359a5c6199a929d73d1ef95c4697f89569e1b3c34b88568dad1a494a806c93d292a25243e095e1299e256272ec26d04ba09ac13190bb12b6252c72e900d101625049ac8f57264e4cc49fb965f21ae0cd4af085c11fca3fdc85ccf672079435e4a5895b101643927abd0bb04c609ac12e826d1cba40344ad93591296202c4a7916113d6251c7ab90e52cbe525419a96990e2a57844ab80472ee61b7c35b86b50d6650c44b1868d239e0e841cf95dd06f6435cb4490b89eaf252c85d826304d609741368e5d201a256c9ac894110163d5c43f95609eaf16c44a55359a176098c135825d04da39748069358ac4b427cab08f692c494d664a7935912c2256c4a0894b10163d5c4428eed12b20d841cf965f05aa55844ab93312a065a0a776c95b1282252c40588851186232c7938eab1dda14fc3cb85390a8253a499f96769ddb252c4ad880b1dda4fdc85295752bb93bb64a5895b10164d842f48eed1ea659dc9f0965f2d62255caee845900865f248e84f57a6b225844ad89411296202c8b789591eae230c4658f27294e3f44b4c96770b7e4b8c97f89472e760372a53d13912b625044a5880b294e4b1c3cb879312ae) (q (ReplayFast.packedGroup 6 0x50ca8d2d50906de424aa19c0a1277603a401c83671c8954b6199952d2a1250cc8d24e9faa120d6474f543387e61294096822d246a4d8ca8496f127765b0ca9dcfd125c6038aa96c4a52d1256444b18935094a04b41f18959293208b44a59639ac2e423c4059336a46b1294096822d246a423c4a552358666252c252812d2d1256444b192352c2e0f8c4ac949910165b9a91ac4a52d12252c0969509045a48d44ac83712c7201b4905888503f2549c08e5235a46a12940969689046e253411c95912ab208b4a849499234a5bc41b3920b074a0e7c0fc8e572a5a466492f953b12ae50cca9056b7ac2e0f8c4ac83672d7e0e94b5b8956a46b3d347a792352b3a252a91ac4a52d1208dc8d6cf4f1e9225344a5880b275d50ce252822d26924a144ac908f2b22258c97196c325da3f72a96c9630706202cb7394af2a5a22748329432a50b0d84942500986ba424a750c93525055a064a685d12d014dce2f69372ad73585ca5796b9244d5f5ebeb9054ae4b25641f197889f8718bc7e190a52ee53c5e97186370cd93cd619995929d9f133c9f950738b7e252a777d20313e25912a4ad495129224f4aac908b2c9257643775449a0fa10344625335a66a2542987c227094e4322a97d13f206e2f0c9ba8bb49eb736b44ad8f4d2d2253947ad54c190fe5302b6fd6df226d5306a60952f129e52544a48ed909421b849b8893d044608ac987941f20d615b480688db0cce3bc419a94aaa61f53041119495129224f4370859326e24c3c3338fd10a32251caad80dd2f4a256a987d4c104464c3ca4a8949127a3b6425086e10b264dc4a2488cb202a256ca24894d106e209c4ac909906f6252c8ad959d128e3d9cb26921aa893256c405894aa61f5304a97894f292a252436f893d044608ac85998150c6e156c2b5856d0a3a4c3c9a69449283e44947778f552cea3e0c3fa895a9fcf3f440549814a98353044a555d9aa564d34a14855f1ede243aa60d495129224f49b885930dbe1b84a978ed909424d247fb90cb2eee25344a7953f241a25344a786372c5a251c054954d01ba255caad94d32982396c44b952b2b2954be76c84a126e208f410893489db31b7c49e94951292258c43f8ed9129e2354a9795d904565e747f39072abb352544a4893d10fe3b6436f8963129e2354a978ff726e25ccc13095d9129a256cb8b8ecf1e6a4c84418882712b2500c1b08f171e2a5cbc8ce8956abb3258c76c894f11aa21fc3709371127a223caec9725119621644ad4ed990fe4dc4108908b2e654c0611b9732ae4b24f4b92890f066a403279ad1951e6a243c98093b72e6549b68b09804a807500c4a753c781c2268c07357178f8225643dc893f02725c5c2b693c7232a3cd4b998e9511e655644ab86ef233a21749368ed8a78f24fcbfb95590dde18bc4a55717827224fcb8b86e10ae24f1c25483332ad63a844ab9009235a4584c028666a01304e4ab5934712ad46b649f97170dc215c49e397f7027212a43e089591d424f34ab5895712965d5c9d8880f033a209c03496492a3e251a9e3c1390f8225643dc9109232a3cd474a883112ae534c8ce91d51012597c8618ef1278e251caa285b312955c5e09c893f2e665564377862f129543ce49f859321e65c5c87f92051fee46b43dc87bf0f82256480492351c793afe75f819ca46b12a48849205127e52541088223045609944a7956b28124b8c91a895712c619b477896031c961a3434793a71efe47bc8358fc7207a1fdc38283332696036c06a9696a01346b43e08959127e43cc87f94a5232a3a544ab51ada35a24fc87990ff1fee5c5c9028593292a40248ca8ebd129e4b8c9f68fc7245a5d348998ef122c251bc30a94ff231a069ca0f83df08be252c9b28ec1262245fa916c593292a24fc8d6894d21e65c5c87f9009245a3af44a792e327da3f1ca1894a512ae3fdc90281b923da5d2c8c687970f22507ca919333289d3af62c990f3127e5c5c87f91ad20123fdc971893f292a4fb4a188fc70d2a1a34487866d23da4632804d205127e5254108822b129e5aa47188ecf0d6650249719009286148b649f90f321fe3fdcb8b92051c7946b64a5893f21e65c5c8d6880b245946b649f90f321fe5c5c358894f04224814bfb50f38c5e252ab46d2570339494616a925106b65a32b99d349232a256a89ed13d12c13b064b1894d02d6418c760841520b93ace75992889d0f25044ad4e89929e18dc364910e9fe72e7c5d08b9724f653e29d3d3a70c6e3fcab44c22d025a4d22899d2e30cd95e3e9078ec49d1f3a3c4b1849f048a088c9fd52e99276533a813cfbf201640947c290211f722ee489f8c1f25ba2e845da903318364e2c9bf8fa5204e4e04973913125d2305c9c6936d1f5233349c195f72fa25e3c96e913125d24e74899927b184d5d3eb39974f299d3a3e4b182451fee088c71e54399cc639a404c9592a34320e44ad51b392c220e499657ab926a51fa996c96112763cd4a0f53939f7653e489892e9273a4e4a767c961280e28449155509aa12256a9a4d34904f93bae28c894725c63f4406e894b0c5646fa751d525073d3bfe11594009c5359d4405894aaceb59d4461519da1564672b7cc87f1fca19dc3374e43a92a3cf44a453f1a32e4fc2bebd20f243d56a64ad894b0c5e5d544ab83e312b226dcb0b8ffb0dde3fdc9b8827d2306) (ReplayFast.packedGroup 6 0x456c4a3822b26e2129ca608fb70dbe1b842c98ff72692472c980894f241a2534122921d1e46258caad83a5215e50d2906d571129e225490655a9aae21b8ca7696e5209a456c4a39363094e1b842c993711fee0e7c8e595dd26023c8cb26894f129a3d9c90653639016256ab72d6e511953ede1a896f11f6e0e7a826d48f0dc641348519776a09b55c4a76904d129e4d8c11593710dc6129c73e94c10dbe1b842c98ff72b5253bcb21906f1ece428c461980d22c2195cb2585c12aa250a2c06d5710b264dc49f996352d3260344a655a9894e585cad7921512b64d94b2f885f12ae4d0caee53638dc64d8a7e6d5af08ba5ac29b1d4ef2146232a826c4a726e208aca7686e31fee5dec8268963129a223ca7790a3119553b6a76822b0dc6129c9b184231f9a5fdc36f908b2b524fe2a76d57126e20ccc2c9822b0dc6129c9b184231cfa53b43708fcd1d063a2c992909d2fee07cca3d91612c16256a741d5710456129c19984231cfa037c8e580e3264a3a0c84c950d12b23ba68b68ee89cfb55241a8839f09063edeb2f95ae9f9b55c411593710b261b8c2539363084653b47e6894d20fa0cccbfb86df0dc2253c7db80a901ba39f431b955b24de428caec8e5a9f6f55c44a7822b26e2164c37184a726c6108ca768fcd20fa0cccbfb86df128e3edc745926f216e4c9406e93c31efa3e541ae965b074a0e7c15284871f1a255c4b1918b12b64bd446a88472ba25502937c333094e08ac89c93c31efa0d748049193ad6256ba9e1c94d278618dc9594fb7aa1255c44a3822b26e2164c37184a726c6108ca768fcd129a0ccc37096ad1f6e038c04c80af23263c1c89c89591efa13b47cb8e83074a0e84884965f2a1a508497a86fd24de50742e2954ea32755c44a3907d066642dc7be8e8307424264bfa8957215a256a85bd13706a242da7e6d07d06665fdc253841303ca038c992835122720e941bf8fcca9db55c42539363066608acbfb86df0dc2164c9b894ed23265ab48e589470b7e456c45f93f2a32755c44a7907d03ca25348c986370bb64214b85920d110622047bf959511ce57eaa76d571094e4d8c211833304565fdc36f86e30dc2164c9b88ff721163c1c4ac95a929de53b49fc9343214a07dc4ab92bf244e45b29b1c22b066604e4bfb955926c656444ad935592824d52ac8d571086e2214ac8915b128e4b8c7e880dd1fee08ac9de8957242a2044a9d955907e61b84aad964d0ca61704a4a96f127765c144a6896312b6460c8bd5363aae208ac1999591086e2214bfb915b128e3fdc7f596c322b23f844b1893726c6256c40592ed2c8e06740348fdd12b14d8e317895aa8f741b40ef52b1a212585c239941e9e8b0cccbd250a9a1522582975d5092842443c9758fc720ee08048b0819e9e8f55c428c8f471e8a4ac2ab1d56312c152664a0895aaac710f424c93f8a6bb253c4b0821f12c610f424c90f720ba39c49ae816b2fad4f164a889411ff624649e2578f929e258c21e978eafaf5f5c4b152d1927224fc4b18961087a087c8c053018422232c09c9301129a223c4b184a123054c06980904d094e25827f1c4a32c515af60b781692ea649c4b5e57af89461264bd78962ab2341b421b566faa122c7aab8d509129149862539260aa135424ab852d3a5a6252aa84d50912c2129cb37532f934207842a1932f03bd59be4a5950912c20d9cb3753778d7e4dda823c94b0b62411a96bc95122823feaa5ed4bd12955a26a7f944cad7745048df53f5a14a4fd27e7d17f1f9d59bea8489612cde08b4b5d8950acdf59bcb445329a652256ab37d66f2ae204cc96b950912c256bc90a965f24c2255ab37d66f2d132544b4492d7031e04b49fe5689aae204b4b44575b8b825d6ab93c95b1d4224d4a70917ead1354244b0895b2d12202cb9390e320ca4b5cb0b9349211e5564ac889631fc65b9c7508935129e597c423839f25a20cd4a70908d118a55044419562ae4f54244b092d707c625644ad972712a204b4a4c961710162214a3d893512c65644bd093d5255606c40d7818b2fde4d8c4a6968908ae3aa4a47973f27ce554c8228335074a4e5c8cc811d24be484c9388e7522b63ff2aa9c9632b2254244b0907d2aa62254afe884b1fe25674337547b825a256c405908f266d5c9e96b96172e4e256cbff880b2cbe55c4b199316a42b585c90a97fea09b08dc9a450479dea4ffa96bc95b25ae04b482389510c5e413296bc80b21f654244b095712d124d24ac88963211a0cd4b44880b045a423c9a48fe3129e24d49b192d721f60e7c1d28e572cea5424905906504825644aac947b1cd642949a18e2512ae1e4ca938e032582382c77193f3286b4bb4a1a52d7a5ae58e27f1d5592d1224d41169509046e2534a9b888f273e3f8ca349120a8f7202c0968335126a08b4a8492e328f615044ac839f23ce3f748f892ed22fe43e43008ef5207d5a2625295092d1208b41b390f9110a54b4096894b27c6549c08e53e3845a04b4a96968906ce5424252894b21f201944a385bf2d863f4428c93e2ad13252c252812d07c62564a4c96172d1256444b1822d211e202cb73552d894a5a24ac88963025a08b4a9691a520e6251c4a5908f25da0cccb5b51a5aa5a08b48d28ff7268a252a8d2c22d094a469474f952d2d1248d49b18241025a4ff483981b11296251c98a8e150666)))) (q (q (ReplayFast.packedGroup 6 0x5656aca9570a4bb542492e5299a53255c279ecf3d2ae15a3ea84968ea2934524ab856f5adea55c2a73d66f29cd4e96a8493a4a79f54249e75103a20655c2b07d60f2ae13f667ec9570a3eb54248fa562dac5a55c278fcf1f2ae1401e8039570aadf55bcab85313a62655c2a8ad5152ae15406a809570ac9f59bcb2752ddacde4b728a1d66f22854eb69d69570a6434c84ab853dfa2b655c27e7c5132ae14bd697a9570ad73456cab85157a2ae55c28c3d509230d44ee89d9570a24b5424892510da21a55c288ed11d2ae138ce2749570a96f139cab84ea58f7a55c2a18d509286142f685e9570a8435424a104e418f6e55c276cc4f32ae13f9e3df9570a5471ee4ab84e0d8f8255c2a2dc4ed2ae15a4e2759570a8531644ab852418a3a55c2b59c5712ae153f62b59570a4e715b4ab852078b2e55c2722c58f2ae1394e2c99570a00b27dcab853098a1e55c2ac7c5192ae14f462ae9570a8c71594ab84f258ab655c2bf6c5512ae13c2e2a49570a7df54249f753edaa124fb27b0cf611136505aae6d5cd20793bfead18efea26340cc81a8bc326ea44c2ae7c951219243ce8ca895aaef704e47fb86b10d7e253c4b184a12ef5469e11391faa1ff55c487f8961234e43cc4ad51a7a1fe21fc4b05567846e08447db52579f8e458492b946eac7f432c83a50ff92b643fc317894aa1ff55c4ad190fea48b252cab8966f12b60cbc6b79245126e568c6429075259218bc40593710b26481498186b728e6603c576894d129e313cb2980df1d9a58fcaef9511087a251c9dd8c0d1c86455c80d85bf22b63e546ed902521f6128cad38dcb118a559c8d39517111a246448d96271fba4a0c6b28b952dee547c8238f8512b247048f28cd502ba018c5e195cea48b256cab8894b066a24dc83295a320ea4b24317980f26e2164c2cb93030d6e51cc06f894d129e594c9dd843d128e55c47ca85bf0a323b348ad975b2a1a22bc969963d12b645fc7ee909f248a3c2cbf68f250ece518c9e855a3a196252aa76c35d080643e2865ceaf0c5e256a72bd50927da51bc3334eaf9d5e395c9aa895a9caf55c472b89470dc6164c9b890cb1d5e129ca7691970456568c73e91cb2b1e48748dc95dd01ba2534065965f1fa202a4984975b200a430ca155005aae2129c9b895a31cae251c2c991cb0456432c3718e7d2b1e46e474280dd01523f4490e894d261253b48cb9004ab1f55c4253937104564d2472b89470b26568c2cb858f2b1e53b48cb8ff70086556c020964d0072255ca3785b920ce489c02d80690b82394c4ac8e451dd244244a69207210e49cc414895aab4755c475784a726e208ac9a48e57128e1b8c2c990cb2b1e53b48cb8ff7066a10d419797772aca530494a93f922de48c44ac95a3214a556cb2694fd0b725acc91392410caa07dca1455a3aae248744a68897111e220cad195949caf55c4371859326e2432c253958f29da465c1158e5709a6255c19796932d5a597cbfa82d512b64cdc87c8959106620a4791954f1299395ea7691970b7e4fca865d571110a53b48cb90cb26e2164c37197771cae16e4a2d4e57845647ecab8958f110a523c8ad89471fee08ac9138e57129a432c37197770b264dc425394ed232e472ca2d8e5500d2256470680390186037495191b91fce5bc44a78ed92c2a56ec4ab4e0daae22214a47915b128e3fdcac7822b29da465c86593710b261b8cbbb945b1caa01a44ac8061244e3834a3785c1239639047298e57129a541c2cb858f1d4a3abc25394b71c8a442471995dd214a010cb26895b2c1a255c903882924e538ce2e084a71fee597c168895712b64d84a498e332d725d0a72bd571110a432c37197770b264dc4a47915b128e129cac794ed232e08ac7fb8fb72396090c0608f23254a4c5c72b945b0b7252daa2dd6c32a6a516aa5bd1611caa018471f50cb9d5e4d544ad51fb894e04e49a44eaf894e55641158139269157f60b595fd1d5e418aac7c95b0c5e563cbaa89572c2e53b4737919723f60cbc86551fbaae2256c317958f094e08ac2c986ef2ab204e49a450cb894e04e49a195dcab1f25044ad5203929e0fc4204843d20c6489cb7985b9240553b6a76895b094e08ac9aa95591f6f04e49a454edaae208ac7fb93710dc21b8c36f84a729da53049b18fb7066a5ddcab29633065e53844418f0712ae256490a958f24624a54ba390eb12b6432c4a6888f112e258c21e9594a197255c86591fb12c64cc4a5b8fce9f6f55c49b194ed2982129c37186e10b264dc41158fb7110a3c1c4ac93df129a3ba48c990f8a7bf55c4a7686e326c64dc42c986e10dbe53047db93df094e08ac4428f0712b22204826974721f63ba4829929712b651a44a7946b242257ec7b78878a52f55c436f93710b261b8437194ed29824d8c7db93df094e08ac4428f0712b2413487d8ee920a65d1c94a88810b2e256ca348757129e4a6ca809296a09b55c49b885930dc21b8c9b184a72b5e4854b2f8957268657729efc4a704562214783895927be56bc90a965f12ae4d0caee53dfaae2220c44284a7252a43ec774894d111e225c9ef95949dd355c479180df23963ba27dbd57104564dc437184a729da53047db9363209a1b842c9915b128e5b94ad497e512ae4c044ad57e5acbe5c949a1921d2fca2534a8390c2a41b46044ac5301aae21b8c46187932dca) (ReplayFast.packedGroup 6 0x557c10f90ad094653ac87f8333073e597c7fb90bb20924a94bc9894d23964ef47e880ab23fe53fc43f866ca77b256c9de9667129659ec4ab4e0f927e256a76ec96309460e0476e555faabe24f4b90555f929e39be7fb90bb2f1a258c85684a312b624fc87f90491ff653ac878965d2e7e25341998fcb074a0e7cb2f91bb243e0fccb6591971cde20dc4ac8e1112ae557c8f492d3128d557e8cb90bb2cce4c9a8ddc94d1cc646ea856c4a31fee42ec230835106ba256c49f90ff1ff65c84a758333215a258caaf894f21e25974707894d2376487a856c95b127e43fc19994eb06c23fdc85d9793129a3c8c8e580df128e42b44ab93431016252aaafd0bb1ff6256c1b089591d8a557c34b887f2641557e199836112b20d7423a8461221242ecb9e955f128e563ca2d8e672841557e04b965912ae56ec4a54e67ae7a399caaf8e2d01c54a6e4a7929b1e4a6052bc7cff721765c84878978eab932374915580ba14a602a743ce8712c2252cae493710272528c4ad55c9ab923a1c4b0894b0666256c317893f21fe03748528fed22e212a4bfb960b240a1704bcd51719fda41ecae483331d0e25844ad893f21fe0374852894b0c5e45c44a7906d093a5ed44b1947b1fd245840a6979f2c5a251a836d5c906663a1c4b0895b127e43fc06e90a5129618bc836960b22c25f34863894ca2e342944a5895b0c5e2584bfc880b2c164d0c8b84feda0f657241998e8712c2256c49f90ff01ba42944a5862f042e088c0e7894f1ff643c483092052cba202cb058fed20de1784ace55c98152251c05780991fa23a1c4b0894b2b92256c317893f1d5e256410b8223129e4124bc695d312c53abe4b0893f0c5e516c70688372842085c111923d129e1a547fd55c992965724317895aab935724757895b03a641ec05489471d0e25844a58333101624fcaaa922127fe5ce44ab89592626550ca0f8e312fee20c4b2455c99d5e02a44a38e8712960cccbe084a9093a256c4b1862f2fba4b2435b97b52e7241444a6894f2b92601483d962d264a255c9108fe92e0e2564bcf961502d605c4a7a90a521ea3e049338ebb29053abe05489470b7e252abcdd79b12c2252c199895b2f9a202c49f894d27ee3bf47fd93c91f6d3a1e4a58e870c5e256a743ce8722c23abc90291a70946252c199906d12b6202c118965726e2394c36e8e7d129a52e435886bf129e3ed4a3d80dd03824d0c76289572eaa120a7dac33312c644dc2518099015e3b147da4e7d9d0e252c73e85bf128d39f6199906d1d5e48148d382312cae4dc4251894b0dba39f472994391d0e256c405906f0bd202a4bf3970f303a49f4b3b89589d0f08c474389471d5e48148d384a312960ccc836895b0c5e202cb05951f235642942698957235a2564b2b93712cce5ba40579617106620a441b90872462435cb7e5657acae4122b74c95b0c5e4dc436e96e9266d46b62518f0706c23844a514e8792b602a4199960b2cce3abc90291a71296595c83a895a9d5f252c757862f12b53abe4a58eaf1d0e51527b1d6e712b5595e4a0895aaf6b5f0424e97b528a9550e057809906665ce482494552ba6481484c8963259e1afcaa49542aba74dc4af74e39a1763fdc8244eb9a1fe53aca1c9672a0cb419475c8960ac57255c26587072c5553b685d8f0712b2252c7ee8e8122fd55c64268fdca4c321fc4b095a32191464e446889712c625341228fb6a147597c98b4efb929e5fb477d50c192a24504824507ba0f621fc4b0507ba0f6568c98790c12146464c4ac9261279e251c0a6907b0446221432e866322e6077c4ad95712176129ca59894b101e56ecbaa9535027248c4a769630a18341ecad1930f12ae428c8c9895924c24f3c4a3866527da3f1c02190c1050e053483d8223110a1974331917303be38e44a5895b2ae242ec25395d302720cbc405835101d24ffc9b096571efa3d8c8d68e85295e5abc99b55d3a176010c111895b23f604e4197880b2a9a03a4ae993f327fe15049979337235a3d4a930d07b2b46088c4ad95712212129c09c90a1255a42ec4a5880b2eaa47c49308956a0f7428c4ad957120ea252a8c9d19310fe25828c9c95b2ae2428c8c995a320ea252a8c9d1930462221443f8f06a327129c4a85571af82428c3328885110621fc4b09571044e568c7838959230e464c987894f12c2089cbe0895b126a258c11e907b087a4544ab7925aa3271994851887f12c255c411397c1110a3c1c4ac9187116e22ac441865d0cc63c2c97a97ed12c2568c11397c112b624d44b1971f23263e5c1138139234e4c94a6495eb2c3a5bea8c9d559044e47ea8ecc6191e0e3b644ac557192a225044ad5393893609149a4566facde4e4cab85717ae2e55c28add15b2ae13bae7759570a66b4cd4ab85027acde409aa01d4032ae13fceb378ff2afa359bcbe85709ae1255c2b09d6132ae1467e8cf95709d033a04ab85509aa124762a06d66f2819478eb3791e2b00755c4b379802ae935d24ab852dfacde4b7aa91d5232ae142b68569570adbb5b74ab853b1a76255c275bd5091d6d408eab8966f2045557eaaf9570a7cb55c4b3793e4af4f55c4b3797a6ab8355c4b3795c0ac4f589cab8579daf3a55c27d0d66f1f41416682c9570a9f359bca7c5021acde4082812d66f2049407680e9570a17f42fcab8516da2da55c270bce172ae1)) (q (ReplayFast.packedGroup 6 0x4a8cae45253af4e40cc60a93a127ca5e046d68f5b26fa3e0c7fc9022a20f031c88353eba8e64faa883d3bb23d20cac1b59106a6ef48149dd894d26064ddc929509386d6424ab05d5a32c16252c83a895aac17568c87f96f31d0e4dc4251960b12964e9c4db895b0c5e5d547fd90f129725e4c4ab9205129e3b744a3958f2e12455cb0491b7205e598c884810128413b761998963226e253c76e91e92cb14e9e4a5960b2b465bcc9d397990c5e256a9d3d60b1296568c9d390f10c5e256a9d3c94b2c16128cad196f3129e087c9d393f9297218bc4ad53a79296582cad193a712c61afc964895aa74f252cb0595a3274e5e4c76253a78c5e256a762c94b1d0e2214b5c894707e2253c10f8ec506a24e9c9b895a321fe5bcc7fd920524063b749ae91e92cb2255a762c94b2c164e9c19984a32b465bcc74390bb2e4243c4a5c9793129e258c762821f2ac6483c44283f120c65ae420492e1128e4d7482e83911d5a530abccd0f12972253c10f9798ac1743fcb05894d12964e9c9b884a306663c8c1cf965f2ffd582e4a5833326e2472cb5689470b7e582c4ad53a7a1fe0ccc25193712de6585c9d3894f043e4024b788e11129a4eec8e596ad128e252c2df960b12b538464a593a7129e087cb0b84a32b465bcc7438e11217652e4bc9979927f24604bc7888507e22564a8390631f3a52bc4ad4e11ade6585c25193a7129e087cad18e1127f252e4317895a9c234e9c4a7821f1c22585c25195a32de63a1c44283f12d72541c4a3922720c63e744ad862f295e52e490653a7ab464e9c4a690f1129618bc4ad53a7a74e252c317895aa74f4e9cad18ffb2cba481425186b71f9643fc9b8894b12b60ccc2df85b11016251c8e59219277659349538f53051a25629d3ce872b463fecb2e920509461adc7e5896321fe0ccc9b893a707e60d7421b839f232e597c4ad909f1ed25cf43338671110258847f7573d86663f44b9e4e11ac2e185c7088959107a256a9d3d59327763f449d386709c23450487f833309464dc4ad196f306c238444a79607043e0fccb6197992de23f44a5c8f509c230d84708895721fe256cad192d7240a450419984a326e25bcc88b90f12cba258c7e591bb2ba640240cc81952dee4cf485297d4ade75bcc856883912b542b6b7988f911fa23d4ad18e87215a11c4233821f129e4a6c4a6895b104e0ccc41896e12c7e10dcb65965d2a8251c47928ef0ac7f42b423395a32de623e447e8463043e253c4ad96e126e211d4199839f2cbe20c4b1f94550c5e252ab1fd19712b63a1c902965d0db2427c8e8968312955b86a51894aa537253c94d96e0a15b5bcc47e8e87215a251cb5c894aa15b252c85696f32c2e58fc0a9819d00d2256441b895aa0cf4b04070563fa15a5bccb0b963f20ce01a44ac883712b558fe74396f311fa19bca7f8667215a585c91388f92b46128c199963f12ae5d3ca2e895923620d844ad8ffb2e72120c41388312972499c4a6545dade620dc4ad5267a40a499ca2e84372c764fc2ba7d74f23c158feb0b895b106e5e22ba7d6f311f2568c9b8907512b54786b7988f92b46478483a895aa3c35bcc47c90ff066623f474386671fa211bc251839f2cbe46c49de56f390fe5bcab9ed6672c1559664a78963087a5964b9e8ec523c15bceb798e870cce5d3c1998fd12cce582c4ad574fab46256ca51894aa36346c44ad56f3ade65d3cb1f96b3127a53f4ad1981928aa252c317895ab0333a1c43f9819121d58fead1895b2946252aba7c93d12965d3cb1f895aae9f252c49e95a32e9e5154317895aae9f24f487f833309464dc44a585bf128e5bcc90286d92cba1ac435b8fcb129a258c8dd96532432472c4ab89772e9e40349dd8f2312b20fcc89596b127815bceb7990ad129e3dcc2359257284e251c2df894aa4af42b4b79894f1ee611ac92b846f12b23834867894a9ee7253c7b9932112b6087c49e91612de6568c8568fc728de069c23983e307be418c4ac8f9d1296528c317959d26e23dc493a923ea643253c7b988f7264211cc1f1894b219f25644ad893d2b46528c9b89275219e48ea990c4a3127a43fc4ad83331ee623dc832821f2b46120c1b089592642252ca5185bf0c5e4dc44a395bb12ae010caee532186c224f4b2f923b219e252a7b9c93d2de642b47b99321284e251c2df894aa64324f44ad895910fe4c827b9c3e312b6256443f9320a19f433c9458f732b39395e7e88e56ade75bcc2dc894aade74504b79895724c6383c4ac95bb1295383e93195a32282412419984a326e25bcc4ab8361268e0e7a931c93f12b55bceb79893f12b55bce4ad91411d0e568c8249371250a256476c96c70c323fec902887f0cde4c843459065129e087cb7955ffabfe498a856d0ad1d0e128c70794eb06660e7cb2f90bb12b647fc4a3958f1cde258caaf88bf1de23d1c3fa903d2935557e4ad8f63213e23f44188ef122fd39be8ff89471d0e383cb908e6f12b6557c10f90ad094653ac199839f2cbe3fdc85d9049254a10f4b3d8f5909060fcc777921f29fe38aca274f59ab1e42ecb0b83e303023d6491f89592de638349218670acf73fdc85d9049094643fc19992a529d65c84b3d921f07e6120cacf91f0acf75cf407151ff9c1e42b425194eb21fe0ccc1cf965f1fee42ec82492a523fe258c95c93bca3ff3a1c70797211cde) (q (ReplayFast.packedGroup 6 0x2584a4094612df1439e4a5903912b5576e4a590ff22e62584aed894d065e4d3c9b894a312b5576e8b989611296576c9b894a312b5576e87f832f05aa00fc06e95db264a0d3c4ad862f21ce4d42a40c96110fe52048728ef12cea55b481e8f1c9c0b252c702895aa38b2534743840d10fe4712702c62f2c16258487f8337007e0b54b9c8e0528aa5cac4a686bf12c61274aee572b866e4d3a702c03f065e0b54254934f12962534702972b12c6256c35f862f2ee5381601f832f01be3814aed80dd05aa57f48dc8e77128e4414aaa895aabfb00fcaed91c901bd45ce11895a31d0e256c4a090ff22e64dc4afe8947029a02a4aa696ab20f6255c7a2880929a6599c99d894b0b8216c431796b52186489488a92fea2e7256cad1894b2073250481c4f01872249228abc94112b5485e7b3959ca347515437795a329822582b22c4a11f6d5516aa2887f12c2568c6b79645190a220483d8c0d12825ad487f9049234643c435b869315da481c4b18c4d225e2e5490b85b122ad551643f89612b4655146ed88811e021adc94e895b202245cc2d894e51b5a4df28b9c87f12c2568c780895b12825ce487f868b12ae204496989472eaa2204adc955b22e63bcc98d80dd28860cd4a6f8f82a8873dbc9b24f01ad6a256a90bcc4d2c8a35bc4ab8c85181a252cadc921710223bcc7808aed27e613648ab92fb0c6e1ac49d794431e4a4d328abd007201640948148cd312ae4de44a68c272bbe40647c292e720422e7c5dd952f2ef2307c60c914521aa4dfc9b68fa51f52405cafb93a322ae4e6cbc08cc92a6633e4b6692c52d2218347c15157a00e402c8129021173e4e8460a913129f23d2cbb190b517865f42b22ce450d6a510abecc8852fb25912afed77b129552fe8a094beaef73e24bbd8325015e599c4ad85bf26795dee4ad89411ca63e249b8862f2ef62534afe91572b465ad4bbb9439046249144ab8ecd06a251cc86e92cf23e20e9a766ce5326e218bcbbd894d301e3b32922ce531f124dc4317977b129a57f48ab95a32d6a5ddca1c9205242a540c86e8f7d2776491483e91c72d3a48944a7896322325f8c99891cf2185491683d88caa1bb394c9b8977b129a50e41188351226e51cc4b192cf074e597c84f93371232232c44288fd21b95dde83d9776a2af202c4ad4f899f12256a7e0cfc112993e269b8862f10163e248ab8959248a258c24c972f25a6255a922cf3d27be22147c495a32d6a1adc4a7915712b20f8c10f8e2f2aaa49144ab51579f12202c31793df27f222048ab9555208e547c4ab94b1093251e49b04f89ab465ad4902915729fe4f7c9fc958f110644241b0835d12b2516ca10868d129e087cab791b5087a258c405862f27be22048ab904722fe4d82a58c32f26e20e7cb97965f296157f6743975522b6252a9fcc94112b544c69ca9130ab574904ad55803b00636b49be4f41929652e681791092c16568c317880b21ce5ad483a977b297243c49029371129e087c1b0835126ee0d744ac8f4127f20f7c90a964723e2255cb38980f065e483c1d08181030605bc0b495fd20c60e247c4928e9e83202c43f8fe52df220dcab69675121e19dcace866d11b24432817d5a3205e252c317880b21ce528c878896326e2253c24c97bd202a3d02bdec21f2f7940be817862f129540bead18ffb21d2445481753d1887a12648b153778932129c8738962aeff0e7cbbf80e506ba11b49bb52778b8e563c333536fa6de45fc93b91889deb4194a1e55459b965d5645d960aa313255c141804305aa0cbc8c450d192c224f4a0f4ea392b65ff44a08809066a4f8499b89592cbe5ce47515769af821274254906b237a258c48a8ffa9ebb49c482a52cba1fe5ce48765549aa9258d276ec80b12b55deebbd95a31ff5601e1b0972eaef75dec83d86bf0d624c0cc03577b8dde5dec824580792c612649b892051d0e08c4c03895b1dba0e44965915511953b7687f8f45226e1264743973f264a380c9bb9155080647c4241580792c612649b88e8704625dfcc03895b09325dfc87f8f451c06488c1ae9376a96352c4bff4f498dde5dec8244f4f9e9e3d2487f90bb1fee53ac7fd97772c0a3b744a686bf0d62421c4b1894f1eba255cbb490d112c2037406f91370932086c05793769ebb20448374edda1fe42ec71c94eb2eee4fd4b028edd1fa202a44a385b31eba037c76680c91f325d544ab96db1022540c8558601095e551477a93d128315d5687f90bb29d65ddcb028edd1eba3b3405489470b665da44b0913712c65d544ad4f5da1fe42eca7597772c0a02a44a385b3214a4cf44ad4edda17638e4bbb96672662202c4ad56059e9e3d3477896b92b3a3f44b028946a7eb3d3c7a68f491d0e3bc4ace8fd10cde4fd406e5769a9d643fcbbb97692fea3fdc85d8ffb29d63d3c7a490ff2eee3b744a686bf210e258c86892232bba12649df895a9dbb53ac87f954d128e16ccbfa977728723b747ae925512c65d544ad4edda1fe5ddca75954d128e16ccbfa91092446258c4ad97559d0e3fdc85d8ffb1e9e3d244058eab2c4253da7aece872fea3fdc85d8ffb29d65ddc915895b10164efc46592231eb95da67788f3d1fa25da2be7d439259d4efe743893d1016232c82c89592212507c418862f1c6243fc9df8947069e5f3c837894d1ece58d4998903ca74f56744a555c992c2) (ReplayFast.packedGroup 6 0x541c97f9560a607250431791a30d62253c35f896321fe20244b095a326064854a8e94b9043e40e47e888852c664dc475597af2efe3c0487b4e21a812250470289571012252c31791a3240a38849e38fd121c25ff446290e5110a196432f907d12c2576cadc95a3129a058481c944d1e4a44748a68963255e1adc886894f1f324b328a6c62f12c2255c90a888522ca126487581c5129e5514a1e90652b6a0e3c8a655db92c21afcaed50e1ae724382710ce0512ae00e4aaa8946a78f252ca0489410c5e468c9028e0512ae20249e38e212092568c4b094811fca21fc83e91d70cd938867108e1d1c3e38647028957278e5554bc58c0d129650244a0862f234648145ca94611012334c36f97d9129a309c704911d1e8a0c9480a95651106376c83e97e12036258c8e986b7129e4b7c0b08b7f289a589c7dd9208a5bf252c8d18b95170256e4b138fbb8b722f0a80dce0519a6252ca0489410c5e468c36f8c85278e303487f8aed28c2406c8128b952052388470e8e1f1c32255caaa978b1f7640845cf8bbb2ef230749bc88092fb2309c8a2938925ce382488e83250632440c96e9395206e306486a93851f4a405c7a288832fc240546ed95652c664dc4870894d1ade251cbad92051b96459448e90eb253a3e44006901125be05845c095b922c216c42dc914f229653945e189592b161d6c9e98f2f30063dfa96fcf91181a250487f8aed203640948148fbb20422e7c5dd9779183a309c8a292dd272a40dc60c90d5270a3e9483e8883129a5d6c3178b7f289a4b7c0e294ff206a253c626867125423054af3954526da45845e193a129ca2eb47d4914f27ca409cb3795f712b233fcbc08fad1f463cb4a998cc919ea33dc79557d9928218bc8d1948121d25f64a5c89629c13388470e8e1f1c3238144ab93c72aaa5e2ca04894b128218bc8d1920528c2334c7048fb3207655927d9c941129618bc8d192052d12220c4048fb31bb625845bf8c27129a55544a380ab012e54f49b8975b181a2e54bd3907d118a5e0c4b191d32c4e2f0c2dc92bf2c7a1c548f95783882e5e0abd3c9410c5e468c9029689110620247d98ddb12c21b7c6428c0d21fe2bb480d902520523eec8108b9f17765de460e9379184e45149c492e716fe5e9c81b8c1921aa4e147d290172a7a35bc9b8975b1b965134a7f86710b6216e4a728bc320665ec460a8fa927424f94bc095332c4e487c24c909925fe256467f9253123e427a929d4e5253a494c80856278dbe321487f8aed203640948148fbb20422e7c5dd9779183a4514bd39037183243549c28fa52f623ea4afb9033182a4e849f297812a6633e4a7c8d6f1b96258c7e992af0d6e4044b13894f189e5a7ca8890271f46593c8158facad1319b475596889f673f9443f907d2d1219b2704c94b2812250431791a30dbe32149e38c0d21fe2bb4a30901b204a2e548148e211c3a387c70c8e0512ae5554bc58fbb20422e7c5dd9779183a4de4613914527124b9c4a689470156025ca9e8d6f19a638240b08cbb170256e47d997a70b7240dc5e18c192066435460a93852f624e847d28fa927ca331cbc08cdd2d9a4dc470289572aaa251ca04894121fe20246e5927f243658cc80a8ddb22ca545a9e3c94b2812250431791a3240a43fc702895710124f1c9b880e701be02a4ab2894720fa547c33d894d02c2454a9e3c94b2812250431791a31c0a255c40493c720923d24054910b128d386e87f93711e8a037a9e3c94121fe4f1aa04c9412812258c70289571c42386c70c8e1f21fe582c4b0833329965354960894b2aaa3de431789470dde00e48e28fd120cd5356a65894d1ef3252c83a8f7929aa48144a782112fed532eb05896121fe0ccca0489631c0a255c9b8927f018212744a6894b299618bc4078efca81338144ab893921fe0ccca04937124fe03046fe894d129624e4b05896121fe0ccc06e8fd11d0e18bc40793112fba4c2caee965f26ae4c6443c527f9c0a255c8e5927ea81324e4a0490751295502649c960b12c2252c31794090dde253c90282112fed4d3e4ad894b0c5e202c9b09571108e4f147c180dd1fa258f2996cfd101b94a56832929513b6437a8e4c0c3239138161978e0521fe25044ad4e05929600fc7028959265a4d3c06f80c5285e5a044a686bf111e50ac2ed91132b465ad44ad511392c221fc706911321a150be996934f1296253401f80dd1fa238144ac8963285e256c72bc62f101642a4ad1960b29725f64a2a542f9282256aa56d12f295a258aa30cad3018a2b52996d371129604e481c895aaa3b568c8d190e92fb2576e7a08962a1db43fc9b890ec9c0b38144ad4ea7a2e63a9a702c9411c42386c70c8e1f21fe00fc70295db1fee568c4b094c1129621fc4ad880b26aa54748ca932d21ca4814a308e952c2e0cd44a6942f2582099472b80e0aa3b576c70295a312c253044a59355101618bca8e8f49221748141118e211c36386470f894d2582547c0b0910b244a59144b151c392c221fcb3a91c32f3a567488693e8abb7576c87f90e726e25cbc1ad832f069e57f2873c95b2072252ac03d371300d576e87f894b2bb6439c9b8832f12b618bcb5a9051285e4ddc9a7894ca85f381440590ff007e388470d8e191c3e2584721887f128e3aac141806928c2253496080dd1fa24fa4336916129fe50bc700944ca8c3))))) (q (q (q (ReplayFast.packedGroup 6 0x25444a58e43110a531c9ce96db217645cc9fc894721fe53aca868f4f20925edc71192a5073e597cad7920b043e253cb3389632572558472f4e2392a2252c8b98e231c860d84738895912a2252c7218885298e42eca8688cb20fa3d3cb90895b2fd64d840db91d125b63e6c7ff4e2392a2390c44294c7273a42ec8b990ff29d65434465907d1e9e5c847118e2701ba256c1cf8fd106c21164bad97daadb7252c4a896db2176531c9ce8e43110a541c4b0893d2346394c9b88edd119654fc33d906eaa7f258449e953f11965be433b959d0cda49cc718550792a242eca83911b28a9541e85d8951298e43a44b18e43110a45cca8396db1ca64dc49ce86dd0d62256c40597d9284a3f4433d86772c9a19bc923977eadb7254481c895aacab22148ab96552db646229cece43110a2544702894112b54e664a0895aa63f4b74805902524ca40845cf9131182a4e8498f939917864e749ba85b92e6a3b649d495c522854e1e9b69387189e4e848988c149d4b3a94ad55793972a252c64293f327ee4afc7b38bc32b3a3fe49ca4e4392a2390c4ad979312c248f449e9473217621fc82490a929d638144ac90991fca037470d8e8526493f964a890bb298e5e4c4b0893d10fe3814a75895b214a45547f28efd12964cf490b93f69c87252c4a894c72f26258449e94eb217648f443f8e0512b642a44ac909928e6202c7218f4f1fca439477e8947238644444b183812572407caad80dca03f256c40591612b3a558480f8f672cbe255cb26969521c1397eaad80dcafff010c8f480dcaf275e4c4a697ff1cbd5ede4a697ff92a242ec49e887f1c0a53ac824895b2ffe0e7c1b08f2312b25edc4ab980f1c355ffe4ad89512176531c49e965f12963d3c40597ff1062524a72fc94b12a242ec8b994c71cbe258cb33894f043e3c1c4ac893723465e1c729937127f2251cb1289571022256c9b0891925da5594aad934ea5fb3594bf0891b0f264bf2b12d0bb12a2531c8b98e5f12c6599c4a793f9128e087c7838959065e010caddc9512f0e394c9b8893712b64d3c9768fdc9cbf5e4c4a690bb12a251cc72f821f2932558c9e890ff29d6256cb89835d12ae4eec197980f01bd397e4a59793129a2544a63895b128243fcaef91732176253ca758dad1b96376cb33929d20223134897947327f2202c4a38b951cbe4df4add921b214a556c021964d2662255c97f9625266d56ee4a894c727f2250487f8aed200e42ec6b78c0d28e63214bd2832f21d65514b518bad204e2f0c0c685b92dde476272fc94121fe25346d28da310962144ace955b2435398eaf3975b29c9599e49b86b723454fe679e93f91c715e4e85d895121d2258c7a0894112b53d064a88f4112b5531e4a894c712c2582c4a0895aa98f254449e894b12a251cc85d90ff209253aca6389632f262534b338e63128e25dc90d4e639d0e3cf2b33c95121763a1c824894b0666599c731915b0b7e22fc9f94e6392a242eca6389632f2643fc4a6894b29d60ccca3995931cc6412472f89472ca6255c9de95bb2cbe5a2c4ac54c790fe531ab4ac94723d25a54b454ea7a32e203c8c454c792a243fc74394eb217641244a583332de651ccb5c8f4f128e256c82c895921324ae41c091cb277a599cb2f91cd2d16507c71880bb1062531c4a64e65a39a216ca0f5473a8e625447328961127a3a9a732ce651d2e3a44a39896112a242ec952893d20913996a3989611f32254485d8e65259e0dec7468e9912c65e1c499978d26e25c84a278ea7073e21fc4b0893326e2394ca7f97d32cbe42ec3368fd12b1e4ef44a357d390fe19b47e8910d2b1e0374446894700865f4a967c95128e62584967893d10fe3812967d47312c2254449e895128e653ac84c8959259e41644ad52cfa8e621fc4b04ea790fe3812732d47312c239a47328e6112a242ec7538e87259e25347fd97610d7e48144a78963243e4d6c800841d1f7a252c4b1921f282653acab283a12132389cbfa8e592fd14b3e4a589511d4e53ac85d90491ff651cc4b08e691cc2256c40592cf2f1a258c90f95b5299a0e8484c965f2fbd4b3e75397211cd239844a7821703724b3c8da8e93202a4a92a66c335065e5334a245473a17625448b9947306a25d64bc393712d9e3fec35b894f043e393c9528e05110a21fc8b14e059e8a256a727c94f2e423e64a048e9906f20df48da945129fe393c0c0816f286e25943368e27221a252c1cf888d2ac95b3e4a889372eb32544bac8e391282256abacce691cc2258c90f835121762544a399371254a5d6419a833312ae5b3c4a0895aad9f42ec7fd924920fa5b3c462547392a210eca398963126e51526ffc80b12b537f6405895a9f8349ec7e0523d927a43fa7afc63720f63d7aa03d407142a48f277bcef7142a4072710d2a32fda508277bd2a328595026a04895a9eef3f4497180e4aabb2564aae85b91db23dda790cefb0d5e087c7904f3d9e7a5dec4b05597ab2e252a81bce872c166054ae4910ca72b4de49ca903718324e2c9c49033182a4e3477b5409929650244a08e210182253431791a30d62253c35f8963240a02e40618dfd1bfe38144ab880926063f94872887f0cee58b44a397af215244444ac93d923924d6c7cc84a12e9240e405490eca7b3251c055828d27b15ebe4a0862f10124394b9c833510fe468c8b997af2df2) (ReplayFast.packedGroup 6 0x18bcb3391a32e7248143589637129a4efc4ab879324da4bd4ae492232ce644241ad834f072655fcb5493bb2b26562487e941122a63f440e68eb52a963afaae4c95b1016385c7a297392a062584b2f9326a77f258416a93bf244554e64ad905912b2385c4b0953912c6572487989dd12a23814a7590d912ae4efca8c50d992c25724879895112b654e44b1849d1016232ca7590bb1c0a43647a78e172a06256c70b896120de4c9c7b391cd207a507aae4d53912c642ec4ad905912b257247218ff726aa202cb3a88c3066a4184a52879712ae3dfc7c8813924a141864ad880b1c2e088c83089612b0e04e4832973320de4c8cb2453b1848a3eda9aad35512b625849d8951b2c2e4ca47218e1704463fdc85d905912b24184a3e96a92b0e434c4a39111257a202c9fb833309b63e1c4ab83cf05060f34a438e4ca8fb256c721905912b251f4199909aa8fb256c4b093b11062390c70b82231fee54e44b1906128fa4c4cbfb547dab0e1214bfb53b19c8625844ad90bb2762507a9aace431c2e088c7fb953912c6253409c95ecaa7342ec4ad905912b2418470b896111aa54e4835883126aa2544879822328fa4f6cbfb9313a1760964b24931312ae136cbf853db92c24d544a8883122122354ac3833327b604e474a97f703f64d5c4ab95592c9221648bf950329b151f64ad939f129a202c70b935512a2088c4b090f311aa41ac41896172a724424830905928fa230c99883352a9250fcaf1930d12ad55264a89587027255229aace872ccd385e70b935512a2252c4b090f302725014aac8fe70cda4904c0a922b283e3ec44a690b121656056c0a833326aa254409c896121e65d7c9aa895112963f9c336896121e6385c09c94052ab241fca31910f276e23cc4a6928b2e8642ca7f3d35512a225848798e17302a04e4a029559066618dc31f8641129a47dc9db8fb112c641ac8848fe72cd257344ad4e17a6aa2544c0a894b12c243cc85d89b512b6416483089591c2e561c09c97f706665aa498995e12212255c9e69357074a203cb24848512c64bb4afc917e9c2f4d544a8895b20c260544a5896121e6572470b92e326b23a044a693112c06571ca1893c91fce3dfa9e4c9511296256c4da81392b3a2544af6934912c655649db93c925da3d82a18ce17129a4d544a892e312c226d4879922b1f6250c49b893fab02b4d544a895c9302a4674b549197136a400c4ad894b2b0e3dfc40587971185465e9aa9815233a54e44b18e312b92465c4a686370cda4434b3a90831295465e4a8813923ed60569849602a33b4d544a895c912b62584706895921e6467474a8956a007256c4a5880b2ce94d56ae4896126aa400cc0a8fe724e6580c8cb8f7eb02b43fcc0a894d2bbe309c4b09355200653046428dcb1ade2bb460695c926522f0c6ec922b283e38c4a9c8963253a44bc80890370cce19b477896031eaa1a3c34d86a1295657148d18bad189a42ac7148f7f1f2a256c31794e5172e36b4ae0937ca06f400cae48e292219605680195c9302a38a48865003a6aa400c4a6863721666054358903724e63ccca0f8e3112963d548435003a1fe0ccc9aa937112c2400c4a596b92d06251c8e580c7017655fc4ad90610c5e5fe484c839f2cbe4f349ab93bd1f06213495c8962a007256482c895aa6ab57244b093551fce400c33396031efe465c4ad90611296258481c959d027255ac7689686a32f59d476e894aa00725849aa8e0d12b25724ac7910d128e400cb3a9197231220444a5500392c24d5470689592b92400c4ad90612596255c74a94a312954b2eac78947221a4c247e890ab2d0e252c317959d2ab64b2a9aad22b1c6250c47e8958f26aa19bc8b092f712ae256cae4930921564434b43959d12954bde4a3895b0086416488892f69c5338a44ad5355a4561a3c4a5935512b550c6a18869d0cd942c67aa90b0a6535414994895b12c246548d95809a1e64c5a74dd5cf12c154164a895051d36256aa82c9512a0a60244ad5505a18249cca8286672d6625448a090bf12b2258447994cf2a4954168609273221254147c7894aaa0b54147a2895aaa0b2544743861720d641948a090bf12b2533c3099455240a43049b8933524460e9c4b190e92a0a51044899225129a085ca6992932f9e255c0c2818723815496832952512a24504a2a920521824dc4b6386190d22253c10b9293244a258c9118f4512b55636ac695df12994c4e1969312a65342ec85f895912c2252c994895b10724654405941f22124ba473288c3066a4c5a732c94b2176258441c93b0a653256c4a8894b217641246ff8e0526e25c644b0883930124a0c99489151cca258aa63ced91d6d390e7218885298e254485d894b27f2258449e91a31e9e48f44b1895b2db7258440597ab119640f4489906aa47b254472188851296531c9fc8961127a3d3ca7590bb209248f4b6d894d273a51cc4ad880b20b2256484c97ff128e3cf475c96351c8d5ffe1c0893d12b6202c465923d25725ffc06e89572c9a42e475153f992a24fe44a0895aa7f32544a63894b22e64fe44a390bb2db625349ce8e43110a51cca7597211e9e5434bdb8e5112b6388cb2f92ff073e255c79193431eee5a22bdbc94b12a2390c44294c728e64e74b6d90bb22e64fe44a394eb1e9e5edc22c839f2cbe388e4a690ff2a1a5584aad921aaf6f)) (q (ReplayFast.packedGroup 6 0x3eda736c961218608ac253833506664c744a78e6d12c6256c49a88c526563eda736d0c312c2129c4a78333263a0cd48658e6d110a44f4115823d087a45449e8839b2556060490790ea9cdb253c4b0822b094e0cd484688c712c641f4995843d20aa0e3c1cc8ec327a24aac0c08e6d2fad432e86590e512c1430e98e8333066a25448728961065e255c90a90c30932528c4a7821f087a5d1cbfe895aa9470ccc19a8951065e255ca5197fd12b5528e861895106664c7419a90e512c2528c1978957242a221432c9563208224dc35b92af1df64432820c951208218bc4ad504192b6254498e8333066a43944b094a3065e255c90a90c3110a558c32c84992d6a250481c954520823c9477a9248aac7258410f9562a187430c5e1895106664c7419a90e512c2528c971832f12ae485418c832522064c2492094ad2b1e251c5768963211a24dc32c88c5255e223c886894d1f32577c7be96a3204e446435b92f511c6390c7905027990a25444b09173181a2e544a79511189e376c6e58d6f204e545a861d4a3065e255c192831912a24c7419983350b724504861896321d25e1c8469667126e2534a7e8f2524e622044a788c523464abc840907d1236244c8868f9928363df49dd81c5289a58847bd8f6d0c31430e1998951263a0cd48728961065e255c90a90c3129e087cab193992c65430e4a891410b72528c19789572b1e251c98e8333066a43944b0917321862214b2a94bd12b25cd476c93a92d09430e4a8931d06660cd48728961218652647a050c392a245041999667263a0cd48728961093216e4a51832f12ae48544a690c32182230ca7091a329be51247928659216a4924832843d28794926a1b838f2491430e9cc8950a9470cd4199931d12a243944b094a322e60cbc4ab975b12b62504317875b118a565c86154a392a24c74199833521ca25848b994a31e7a251c1978cd312ae0c9418c975b181a376c4ac8361283e5f0424c9119073a3e9c1cb95a72c66258c4a7979512b6220c6b1902f23a64b2410f862f129a309c9028e2f2bbe110c7be93bb2d460714bb792dea83f4c74199833512a243944b0895906c23404a518d6f22e63cf44a392071c8a507c18c83252206402c812832f12ae48546698aed2eb630349bc8ddb190a372c4ad96b5128218bcbec97a5118a58cc4a68c27110643eca1b960727d6577cbf0969b28da253c7be8f85172a565c80c8e632a8a1adc7c896a3204240a45cf92e7175a4a7496e8bb92eea54bc8989011183a306460a914521aa4e849bf936d27363e947d49781270654cc6d690c326fa597c9bd96cd2f4648a2a51c9512072256aa0fc95121fe25044ad531d90220cbc4ab5611ac224c729fdd3f327ee45acbf79743129a4f5431b960d0eb254049a651f792a247dc4da95eca65321fc49d88c2a12304e4b2f9090a0b33f4497180dca20f441c199813923953a1e911960b12a23a1c11597ee9d0f04e44a85223a4463a1c4b1849d12b6416499489589d0f3a1c4ac905912b53a1e994956712a2488c743894b22b6251c03493fb0666507c4b0895b20b2528c31797dd26e24fd44a691cb0176031cabf92ef12ae5da4418917f26ae46bc9da83a6a653559c4a892231d0e4ca4a0f8e17129e252c8ad89471c86509c3338fd112c2256c75394a30c5e54d48765223a4463b74465907d2cea4fecb69953f2ace254470b895b129640e431796b51c8a41bc902867b1e0a3d9c4a6946529ee174cb6d545592a2515482486771c8a3c22911c95b2ace5ce44a8862f12953b764a5880b12b554fea9f8edd129554fe4a5895b2ace25448ad89472cea232c9fd96d31c2e416483a862f2d6a25649b88e452a7e4814b0291cb129a3c24b6d80bb018e4d5c4b1957f2445559e4b08e17129e4fecab3894d0272084487993492ab208f47f4958721924194b5490bb12b6544c8358f652212252c4ac88312e5e575c4ab8f4d101e566a7f4c95b1fee502470b894f02722584879932904224d2411e8963047208ecaac9567129a507c82c8fe91e8a2564aea97531f86252aa0fd3fb1c2e253c4b09617283e41ac4ad906526ca0844ac38ff72e2d4d969b29617283e49cc4ad90751295559e8799566a6cb385c4a79365042e199c4ad96171e8a2584a0f8e0d12b24ac4bab94cf12c63fa482b93a6aeaf385c4a79365042225444ad862f12954d969fd961720d64194ac393651d0e199c4ad8f4512c2507c706895925625d5ca6789631fd2415c9d357578c5e252a9b2d3fb2c2e41ac832958712b63d144b0941f1c1a256495893650c5e252a9b2d1a3299e258c48a93651295533ea67973924454fee4ad8e17129e43fc4a8821112c243cc82c895921923d1485d894b27f64ac4bab9808a7f7385c4a790ff12a208444b090f3219242ec09c95e9129a4fec11e89631fd2434c4a3894b273e41644ac91110152521cb065111a65244449ac91611c2e253c87f8951042241644ac8961033e418c7188f65104e3dc488491bd25de255a831d59d2c1a3e7426d833320c6255c1e78f86a90f133c26d894712ae0534a43950e9c2f385c4a55383a706405c7888cca9c2f256c70b95392c6e258c74d8e870c5e599ab1bd63712c243fc4a895391c2e088cae75637aa72385c74d8e872c6d3a6e4a882231d3558de4ad880b118659d47558f451c2e54e482c89592652) (q (ReplayFast.packedGroup 6 0x416287cd371269250044b0893d10fe5412b36d14107c60d84b36896321f22534878893d24165b54b0993caa1f359b44b1980712ae0f8c7299371228243e444297551cc239a489495ef23423a8a87cd80712ae0d841f1937121f224f443f9347246748ccb69839eaeab45cc4429277128e5aec90d566dacda445a789cf151e264434336557dab1e55f2a5fd4bf1282256aa5fc95b297e5d54440887f110a45048b991a32bb6253440495a321824dc487f894b245e4afc2dc931d128e4294adc92ff01ba3f44acb937312c644dc90d5373a282599c8bf894f26e6087cb7754bfab4643049b890ff22e6450444097550932256ca5f8963101225644a5922f257e4c744a390a501ba3f44acb936f23e6479438a9490a34f41ec606548f9bfa4afa9b1c95b20f64d8cab3893b12c14d8e9b1894a9d972e7c5dd53639da64d8c98e8ecb291e45cc253822320f604e498791a72176256c94096e52d62428c99b93272c2243149ff56b1894e43e4b0b96b1266d4a0649d92809d973b4c8b9907b06c22564765894d12b604e4b00930f234e4ce485d95591296258c8b4894f0c6e4224b168f5f2b0a16c4ba18e5b285214f4a5793d5269a4fdc3ab9500ac5b252c83d894d129e18dcb1689470152422498e895b20de553406e85d112ae556ca5797432d7d56164a6894f0c6e42244ad910920f64b8cac28f5f27da4e942d897430f2e5bd4a57926a9d97256c1b0895922e63b2c09c9601261e42ec4a5931d1dd13b2e4a58ecb046e253c83d8ed32726258c49a96c525c60d844ac9109094e088c9b196e30f2e47d49b8853b211e45e49f94ecba0f63b4c9c98963126a5b14971836112b244248b984a704464d24a009371129642ec8c393ed22f24d8cb718fdd1c664aa49ff86730f2e214c42a8ecb1dca54547bf5393844604e49c94ed39da63f8c4a58ecf2e0625348bc81391d1d3f8eb81894d1d9e252c2df894712b63b4c9b184a7044641ec4ac97251fc60d844ab893b26964bb47438962a697256c98e934b213d5c0e767894b0b7e251c4ad86570b823b4c9b1931d22e6129c111970302724d248fb916b2a165d0c7e489592e4a3f8c1b089572756540c9ea88f9264d3f264a7895b26c222d4a948fc910524f543ab94030eba540293cc94b27ee58344249278a4d71cec9ea570392c6252c7678ed3291e4bb409c8963126a129c11193491d425564b81926a9d9f3b4c4a59363263a45cc253822320f604e48d3895b1d9e4fccbb88e5d29924ffc339894f0ba219e48b4896312b604e44a5931d044641ec49a908b119e58a42a089592d5a03747ee9091a1225c52767c22322e6256c8d381391da6252c9b1931d291e129c4a697ef12c63974a648ecf01be0374057906f12b642449dd8f632c2e58449184ecf92963b3ca6493f3128e3b9c2a0853d01524cba769d17321764c3a767c94b0b7e3b3abb8c6372c5a251c7af86732ee23b4c72e531d866a0ccc98e92612652256a8c0c699284149866b79261225e460467f833506664c7486190cb190e39b4803900b204a5c345ca90291d8649ec5c48b9f17765de4a978c1f211a41ec6068c19271625841158ea502725fbc61290d5270a3e9444183252d422bb47c294f9270e3ea4afb90ef21760cbc4ab8fd9110a459487596a3263e5e04a998cf92722256c4408f9129b633cc9c7903126f24e2497393831992334c6ed8dcb2d9a35ccb3c90bd2aba2f0c995929d20223d6cab497632cdd4cae846888324c222148b290eb1f223dfc73692f51d864cac4718e88acf3372c44b9679118a330c49a8cd9253a33bc9729010a9b7255c31b8ceb19d2404c7fc94db0e463dfc9d7960d1cb658ac26c86c50d8e259ab66d5332d9a587c9bd4ea59cda5c34761908d20f6498487790bb12c24b8c97d8ea5065e255a752c33506664c7486190cb12b608ac09c84db2c1a20a4b5f97ef2a1645acba14ec3a18649844b0822b094e25341228fb6a11b460467f90ef2e1a2e549308e6d12c2376c98e83331b960cd4846929d20223b0ca4791651d4a0cbc4ab4ea5a91e0ccc19a931d118e430c4ad90bb0456129c86581391d4a45b4af5814d129a18dca46889725ea58c497184db287e461c9fb94af285219ec9fd5631866a0ccc98e90c321960c64192916923d2077ca859631269a5674a644ec386660cd498e8d6f200e402c81290291b5a256c89790c30456432c6438c0d2d063b0c75297d7129a309493d8637291a3c5c8538b890cde56745768bc3173e17047fc832f064a5a84bb68bbb29ca334c7c28c1d26fa53e49ca57d7a186129c1228fb69d870cbc4ab5181a1de49844b090c30456129c98e8333066a0f8c8b78361230222147619065118e5f5c1978956afaf0cd4199931d2186432c09c8ea52fde542c4a688972b2943be9308e6d12c2430c11584a7066a0ccc98e90cb12b245bc8c08885291e419446381392fde4d244a68fe1112e457c92092f4ae1b2584861822b094e0cd4199931d219604e49fe5403929a18dc9a695faa4c32584861822b094e0cd4199931d2196258c84688851102220c8b789592656498494a90fb07364ff44b190bb12b624d47ee88c5108e24644469402a4c3258c861896106660cd498e908d0456256c49a926121765c348775261894e4982907d2e3230d4cae8618961094e0ccc19a931d0456256c49a88c52656) (ReplayFast.packedGroup 6 0x3f164b08fc52446253c49994f2a41f3c6478d90bd241e4b447a189512da2434443f8960ada3258441b895a9d1321fc9114f439e8604e48bb52d1a5a225448b99221241e3a2478c8f1b217a5b444a393cf1e7a252ab68c95b12a23e644a096d126e2601c4ab894b10221d6c3179677214a486ab68c95112825682968d20f269308ac7db520fa41e129c80ec95122e65f04b05895b0932258c4a5862f10164c748bc95352b75483ebe0896110fe488a744d2211e323c6c85e92e31d125fb48fa920f28424dc44a8874322ee5f04253901ca2ef25448bb93489d134884744896325a22544b68895b094e258446996dcada3253c74489632da23c6478d90bd25a2254485d821125c65b9c9f693712bd15b9e4a5895b0e861cfc40596e6ada3253c744896325a225441089400a5a324dc87f4e89929e3a2487f97c125a2256a744c9511d122584b68887f2acd3a264a8849b129e085421e83e31d125d1c4a593592d724eb44a394272a464dc48b55221929648849b8813912a240e44ad55239e323c6c85e8f1525c6461c8fa952328a246d40c081c72e8e44ca76ace432f8238e2910c95b24423b54ad18c851d1230349bc8f9b19fe404c78d94dd2016409478a94ad128243fc57695df1f0a408477b8fb917765db489f8c1d18324e2c9c492e71ade252c5ca96b52ef6087c4a78c4d0d624dfc6138fa521aa5ec49c18fa920464dec5c08b7f1e965e040b1939b2fa22eb4bc28baaaef73c6478d90bd1daa4884ad1894121fe56844a5977b128e4c745ca8d6f2592258c24c9767190a3a246068f9b29ba402c8128aed2bbe3e148108fb92eda30749bc8ef7177644fc60c938b27124b9c67f90131e2a52b476c8e572eb63aac613843d1f9a4354bd8894f270a3eacbf693832842408cb0781531f813b6678d8ed52442568c4a090ff2b42252cbbd8947263a5ad4317880b1ade4b244b197671db23a246068f9b29ba402c8128aed2bbe3e148108fb92eda307477b8bbb2c1633fc78a94ad1fa2037402190a52ab659344ab8cd322c2197c33e971329a6067461397930036403c96e4eab928e4884ad196b5240a4b244b1849912825d9c6428ed91d1230347cd94dd2016409487f8aed2bbe3e148108fb92eda30749bc8ef7177644fc60c938b27124b9cb05940919fe404c78d8f15295a395cbad8c2721aa5ec49c28fab2706408c8168b8116fe3f0496e815d07be054c9b3900f2e8e06740088eab00c23d72ad0d07512955d9e24c8e429dab4b244b1922112a208acbf751f59e2a3c648fa52c9a5922544910822b12b63c6478d90bd1e2a252c4058ed5094e5d9c7db931d027242ec11b9179129e39748fa4ed5a442256c964894b101625441158e8926e24c7425395e91daa423c4a78fdd22f24ffc47188471cba5d6cad0545b9e323c6c85e97ed28b55d9e4a884a721414b264ad92211d1230347cd8cff2026537480590252b4624e487f8aed2bbe3e148108ef7190a5374805902520423ee4bb68c1d26f22eec89f8c1927164e249738f1b1e2a52b44a592c90d6e1afc6b7894f189e309ca88937f21aa5ec4be88fa52ecd516ea2d958f28413a268b9936312a1488691091492da3258449d895aa293258443f95669e87258449e896110fe559a910c96110fe2544910895aa41f394c9074ed99db23d0c8a489509e873b64bf68f191e863c6c85e895b2da220f44a782371d1208547db4e89a80e2582be8c94b172a5f4277bcb95173d3b6676c8f191e3642f49f7942126e23f44971894b263a0374852948f12a25b444a88cff1dee3a249a4894f216a531aa47c94b2282523a7cdcf191e3642f45e18ed91f364504b47914927de50849b88fd1129616e498e80dd1bfa54d28a4d7ed129e3c5478c95232292568c10f9173228242042518dfea103253c840914122e658f483889632f0e3c94904894aac7b46d4a2894ff030e5d1c33785b9129542068a0824f210224dc4b14dff929616e4be08499218237fc4ad936112c63c94b1e93c522fd48262dc894f22823b6490494532d8e20f44ad4f9b978633fc7cd94c7129e3a264a88ef702722544b6895e8a98f254477b94c7046e254477b8f191e3642f476c97ed2842531caac824512c6238c77d865b181a3a246138c87172a35bc73d4ef7842208ac4a78961108a3bda7cdc95117863b6478c8f1b217a3d2c7cd82110456253c4b097ed108a388446e942d110e1964bd44f9b9786254485a813912a25b449a454c792a23c6478d8f15298e4dc4b689348a16b252c7a58b7f1db23c6478d90bd1e2a5564122823703c6258c4a788e32fda531ca1d942126e2184485a8fd125c63e6c0738dfd30155b46be084a1094e5b444b14e7ba9ba402c8128e7b17122e7c5dd9779183a4de48a2938925ce3b648098f191e3642f478a94ad129e3134bf694c72a5e4dfca108c191f4a401486a938315da4db4aef8f851f5253e49bd91312ae53c9e7948f2722693bfe77f8961280224f4b3690c102724d2277fd66d28023bfc8a090491282256ab36d40122824dc49a4966d21e243e44a6566da80225044ad50f9a8024dc49a490f92cda25647068e53222e258c93b8885297e45944ab832f2ca6251cbbd894aa4ef258c8b99277128e5aec90d96df1f9538368b99141127a5bcc43f88451c1a3fec93b890f128e236c34a967d2d7649742da94ab066a)))) (q (q (ReplayFast.packedGroup 6 0x256c4a5880b1daa0634ad084a70b724c749b18f569dab4dc409c8ed512a14b5e11582452c89394e729895925ae4eb49f4960b12a2252ca5985bf128e01a4942895712b6203c252822b02724ec4199896325fe4bb4a2254b3a50a255c96b93ad27d2582c4a8894b094a08ac72989591f32256c09c908f101e52cc88392d3128d4a169d693e925ae582c4a88e5312b204e494252d79ca64fa496b895122e6455cb499725128e3e244a55693a75a4b5c4ad90751295455e4ad92d712a2455c4a7969312c6599c317894aad275a4c98e894aad274b5c4a889572d2655544a35693a7d21264729895906c25a4c96b8951254a0f8cbd2943720ca455c4a797ed12ae20249b893ad21fe4ae44a580dd0c5e5514abb9534af4b4fa424c9157129e255c404969326e2394c4ac8361275a4b5c4a890ff22e65e9495292ff29ba251c95c894b01ba18bcb4195612a69537696b89512aaa255a8abc95710125a4c9b893e91ca625641b093ad25ae2544a04915707c6087ca6e9767087a126487b97bd2e8e475480a82d930025af491381a5128e563c8ac54dda5ae32149f4915712a245cc6068bc329ba402c81293ad21fe577c5768f8520423ee4bb68c1d1dee2eec89f8c19271654445da9033182a4e349c28fa512ae2024b4992071c8a258c817947f2672309cbd893a11f524e8c627939b2f0257dc6758ce90e5e1cc4396894b0c5e5ad4ace86c325864fcaafbce531a0257dca998cf9272233249f493ad25ae254487f8dad12ae20244b19339184e474c7e98c8522ae45cc6068bc329ba402c81295df15da3e148108fb92eda30749bc8ef7177644fc60c938b27124b9c9c18d6f1b963c6c78a94ad26f6545c9be8ddb26d64a8c469890f25b220c44138faf2b8a4d7ca7c8b952d3d4e8e4b192d712a2599c317894aa05f4b5c64293e922ae25448b98c0d178653748059025275a43fcaef8aed1f0a40847dc976d183a4de477b8bbb227e30649c5938925ce54445da9033182a4e349c28fa52706087cb4992071c8a394c4ac83611ade334c4ab8dcb07c63404442887f252a43ec86f902f1bb6309ca8b97b127423ea49d18c4f2232252a9d1d5f72746258c87f8aed1e363c54a5694dd2736539cbc08cbd19764dec3868ceb19d23cec398924b276651b491c5693a5ae25449d6904912b618bc4a552d792964fa42538e5312b20f8c115836121f6568c9d68f99263a4b5c4b19693128e5c944ab92591022487485090a3262e429485d926926ae4aa44ad93311eaa45fab49d3e9094e394c4ac83e304560d8487d936327bd4b5e9f484a704564ec29d6d3e92f82256c9d68951045624d44b182451f6d4eb64a0895aa7d32584744893b12b545264a8849f048a45da8abd15702724522744ce8912c145268ab914926c64b8c4a585b927d2258425393aca293455c4a59149254625849b192d6a293452472989591f325a4c4a3921b129642944bb931d291e472c4a893bb26c60a341ad971d110a602496b8960b0134c7472989593012256c315883925d15a4eac79692a5af455c2539349263a394c4ac8f1525ae258c78d9157094e04e41b096692292238cbf797ed046e556477d943b0c7e4c1cbae8eeb12b54b5e8ab82450936568c09c9176afdf455cad1813912b624d44b1822b2fdd4eb6729895906c2455c9b1822b07c643ec9d6894aa2af25448ab8951228245248ba949d1ca6256499a92d72182445c9029371300e255ca5f9276a2eb258443f893d244545268a48951228245d49b89499209145d64ad914912a225048ba920f128e5284be5907b2a0952868a4895122e63e244a5520fa29225444a093351f325aec90d5149929e08dc8a4821523f545264b0887f2b42256a92cc79924b15a4eb499148ab43258449d9222a15325844979222a2935fb4a104e539ca645244a890a912b5394e4ad914912a2394c4a095a09ca745244a891731f32394c4a38f3d1295394e4a88e5326e2486c4a590a5008618bc4ab880f0eb62504b3b5149a29208ac90794a11f8a253c11b8fb69f8b08acad1920f294204e49fe822b21763f144a5931d12b6516c4a39363241e52847cc880b26c242f490e8139214a25dc774981d2ced42f6ad18f191e3642f49718e8123ea5d6c9b8917f2fde258a7e2c95b241e528449a8963048a4d228a4c95b12c224ec8a454a1894e12a42508dd92941483e9078fc5244209144b1893512b548864a891571f8b3f149079221276e08dc900824b049a2544a0483e3043e4074a2c8e4325ae511caea980706c25d4c4ab90fb24654ede90793b712a248144ad96b512954ede4a797ed1f8a483c9108f191e3642f47cc8f15048a55644b188e3276e1cdc3a1873d0e82506ca4484a706c250ec8878eb728423dbc77c9371200a3f44b34949f2aae0cd44ab90a529754ede4a7920f048a258c47195591f8a5fb49108f191e3642f4a1d910f1df24edc8fa942126e21cfc115894b12b64a2c98284a7211d4ede4a7920f2ab25fb4122896311c6443c9db86590ca604e49718fd128b6251c9078fc524423e6411583e312b6380c25490931e69380e4a58fd11c06202c9dd88c306d60a3419a969927ba542479f53b7929e483c122896311c63c6478d90bd276e21fc48753b7906e256a7e2cfc512c220dc4ad4fc592c2483c78c8f1b217a3f144a893b7280d3f167e2887f12c1) (q (ReplayFast.packedGroup 6 0x25044ad560bac16256abd9c94f189e5444bd9560bac1621fc4a59667129a2584ad1960b110a576cb5a566792c2599c4a7821f2c1645cc44188812b46376c8a0917526e24c3c8d3888521fe5024aef9165214a45544a5862f263a5ad47c493432bb6251c4ab8cd3184e54d402096bb1fa248545ca959722c23954a138bc32f72558c91394e5003625644b18169201e1d6ca6b94852c4e21e441495c4a2cb25848b9917522ca251c79e894aa2cb252c4b09667129e376c8a08dcb22ea4dc4b05888521fe18bc405931d01ba3f44055809722ca258cadd89db2a2e582c442896122e618bcad196b52bb6202cb33894f11024cd46b78b952b2e45fcb2355bba1fe582c442917526e2599c4a7862f101625848b9931d01ba02ac04b916512c6087cad191411e0e56ec4ac516592c212648b2956323e259c2b33c96122e6568c8a0917526e2582c44290ff129618bc7c4966721e2251c4b1894d22ca486c4b095a3129618bc878894d1ca64504b33896322ea4464b5a931d1016582c4419371110a42949a1953512ae551432a921525fe558c95d8f911e1650f4832916306ba5e0c90f95b49fa33f4432f953501b945d68ba95a320ea252a987d141261e202c4a5530fa61e42ec7fb894f293a45d27fbcdcb1fee582c43f91751bb65d9ca8b8ff722ea5d9c4b1960b20f6221485d8ffb10fe576c987949d13b622046b78c8529d638e487f894b172a3e2498e89472c8e4bb48bf9535265a565ab23d175043e582c44191a721fe591c84f936121be597c4ac92ef28ea5e540348957235e52fc97e919f1786478ab05d0ff24464cd4ad191732c1630346e59055240a563c4b186bf0d6e25344a78e5320724dc436c8d6f12b65eac7a294551c86276c4a5915b101658144a388cb118659d448c891b221a591c84f9361250635947f5866d2cbe2564977903d178653fcbca806912ae376caf991df0f26545c8cf8b9523c551564a5922322e640e44ad960b2b1e258c82a86d90d6e253c35f894d1ca6456c4058947119659d448c910d2c8e3fac333942722f2256281cd2232b46256c81c894aab1f252c82a958f26e25154358894d1ca6488c8b9960b21fe4c748ad9137128e54344619675221a580c855973b2435563e4a592232b4641d44ad5455a8aa252c91195a326e241d44ad5455a4464154b05894b28aa2474a8688caa8ab253c911917328aa19bc8b0866d2b1e251cad19767129616e421e94d312ae010c71154d3a4464c74b0594d3242a41f4b464e23a44645cc4a5931d28aa4164336545592964154902922322e61264b0595a321fe4c748ad9137128e256c317880b2c0a232cb3a867728aa388c9b0964725fe5e244ab505592b6488cad18ffb0c5e252ab46c9630932502410f97b92d1a0694030816924e241541d0940f04a6396471f5187a5ea461a765d0292eda30748a2938b184e306493d913f17123b2ab79d10922495e5e85d92692f2e427a8a0c95b2282128cb79973712a2252c405822b066604e48fd908f1fc245bc4ac8fcf12c645248b5894d129e5c94ba18e5d25f55d0e4a7894d0c6e55642e097431f915c96b9b936312a13f3e8a084a32e6e2544b798fe122de25641158fcf1296256c09c908f0666202c49a96b11296256c1158139211e3f7449a91fb2ab2202cb928ee91e7e5324a9b96ad212203727f0d14109465cdc4a88139066608ac4a5888507ea3f847ab8962ae4b16fcb924f5792b6423c4058f5727be5c96b9289469fc35cdc4a8894b22820fd4442822b23f65564251895b02720ccc405914922d63f844a792411cba54ec3298e5b269a4bd48c9970a9f9f5cdc4a8813922825cdc4a8822b1f9e0fd49718431085e221425191771fc23e1c4b1572592b624d4405917925da5c94b88909e9f0f256c49a894b211e202c7c38f3f22f24bb44ac909f06c2428a7c3d2e31f0e25648bc96c29f9f3f3cb9b8951129645042518139214247ecaac8ed320a55cde8a0973712b5414e8a084a312b6423cad191772de63c1c4ac90531fc2258c8bc8666a0a74504251895b211e568c8bb880b2de63c1c4ac88bb11622204441936120a657b4af4896329da253a829d5a3129a414c8bf8963226a54a48b58521249a421c4a788e72b295bce8a096f312a204e48a096f312a2128c8bb95591296256c49d90c9211e4614405833310fe58449fb93ff214a3b4c84585c120b216c44a78fe112c645fc46a8ea1104e51c2b08c93b2c2249a4b2f90a325fe5d7c1b08957121e2564a95964925e6251c02195dd1f9e4d8c988514192b6258443f95a0ae6f2504b055335990a568c643530f9fee390a891c951042a448ab50d5df2d4225329d6c95b275a4c3a864c22b1d114eb69d697c1128224ec4a8896104564322987d3ad261e3a2499a97370456066c4a891412c16515c8248ffb2cce2534902896322825ce4744971924ee221443f94bf224e255c4a5832f2ca63cf44a357379d125c64b9b93711dfe4ff494395a3240a3feab8cc4a712a24504a4e57379d125cdc253895122824122b9bceff21924814b9b53359d124eb499a90ff0456129c864530fa75a3a248b9930f12a14eb64a593ad1c865f044a897190d6e258cbb39174a75b252c2dc93ad1daa21fc4b04ed592b6252c85d93ad1daa064c0c68885094e5bbc956931d26c643ec43f8eeb20ee47648c08670a75b) (ReplayFast.packedGroup 6 0x3b2c8148bb9227e306486a93851f4a33349bc914725ce4e0c4a6937b281a3fe47c28f831d022bb2a56d12f295a258c8bc9308a7fb582c944887f12c2129c4a5822b27fa22044059261110a3c1c4ac907b21f63ba4a768963048a5912b58c95b10fe252c40596b124c24d849718fd0a6c34a248a0907b10fe2584115894b26c224d494e941512c636b4731937d2bea0914b2255f5a512599c9d6893512c644bc455887f12c2129c4a5880b234e401c80590252bea49ec5c4907b110608ac78d88851e0e2564b588b95173e2eeca978c1917865db460e93791d964e24973926122723f644a386372b1a33fc6b78881184a43549c28fa527064934576902319d633a47fc8723210e5834afd94232c9a1b1c36295b31d924a6407296f323d14936b0596672512469c5e1900720164094afa976d183a4de443f8961094e252c83d88830456221478389592d622e54765938925ce49ec5c48b9f177654bc60c8c2521aa4e147d293832f623ea44b1912f1fb2251c31b8cff1ade220492696d7226a4acc2ed908725565d8c7fc81b1035e2ed49bd902d20665e04a7c8c1524ca4e84b8d9367201e4e6c008800f189a49c48a8843d1d654d86944887f12c2129c11588851e0e25644a5880b26c2220478f896322f25bb278fd2891b5a220c8a0887f12c2129c11588851e0e2564b588f1b129641ec78f913b221a45e496b8e63253a3094a0a971f26f93c7e944887f12c24504253894b1016220444b88c51e3e4d22b58c13925115c7eb339289234e4eb45e1900720164094afa976d183a4de443f8961094e252c5ca8ecb27124b9c93d8b89173e2eeca978c1921aa4e147d29383225e2214115971f101641ec7ec86371e3649847838cff12b235bc44188812d6244241ae96a324ca53e48168ceb1ff2421c9d7933725ae5674892928b112a3ca4a1153378e661cd499b56a3a512129cb5193671efa3e5c8e7913b1efe4cdcb3b90c50b624b5c76f8f5328453c6eb0596672512401c8059025275a21fc8a08961094e252c930822b110a3c1c67f89591ade2f0c4418881234e4de483d8f1b1e323e6472997ed2026516ca56894d184a04e431b95f524f65db45c48c1d228a4e2497394211c6652dc720970121c619c4af3895b1b5a45e4a72880b12c64a74b58936122be50541ae916725564df45ca8b9f177654bc60c90d5270a3e949c1902d29f24994b51921f1efa504ca2591cf087a4a7c83e97972cee4324a6286c728463b247815701a512599c72091a7275a2f0c803900b204a394c4a695f52eda3074612887f12c24504253894b24f62e2411588851e0e256409c88831e3652b4a2d901319fe35bc440970111c64a544b1929d07be50544ad8dad27c254c4af2937d101647c44ab8cd517724954b5192651fe653e45ca93949c834a24b339141275a21fc4b084a70456221478389591ca630944a688831e3652b4a2d90072016409467f894b1ade2f0c44091a7116e22ac72088e311ce4a544b1929d210e57ec1ef94150d2e256c6d695312bca4df46268b9527fe3e84ace8f9d24c93906b0592892cce22ac45b9421234e4eb45e1900720164094729894d2bea5db460e9379184a45149c492e710fe25848a084a7129649ec5c4863704562214783895928b6251c720813911063c6ca5690132fda498467f8d6f110241ec4ad8dad2ab624d4af38e6312c64a748af941525564df40d881af172a2e7c5dd952f183243549c28fa5270640b4a7c926526ce403c008800f24e20e941d0965f230e4f54b0b8829295e1cd4ba392eb210e5834a0d86c70d8a505c7638f0f2531461eb0592892cce21fc4b09141275a129c4a592610456221478389590272394c4a697ed28b6251ca10895b126a258c8af92ab035e401c93d88831e3652b48098bc3234e36b483d955b1cc64a74a0a937d172a402c81295f52eda30749bc8c25228a4e249738b89173e2eeca978c1921aa4e147d293831ade33fc81694f924ca403c9b3800f0362004493883a506ba3c648c395e7116e52dc71986371102459ca0996a1253e408c3638aed0a7a49e2aadd28910fe2584253822b110a3c1c4ac813928b6251c4a592610cbe556c82c5421a51221fc4b084a704562214783895928b6251c72081392fda252c93094210cbe556c82c50e3a51221fc4b084a71296498411588851e0e256409c945b128e197caad9058a75b4eb487156f39f2e5bccb9f5309a61256f2871d28910fe2584442894f043e438c24d9151047a064ca0050e3a51221fc4ad90e32d8e258c4a7907712c2087c8a0907b110a44f4b7791d91df25c9c4a54ef9a5123be4abe8671128e4b8c8df921d129a223c84a955923f5438eb63894f20ee21fc4b0821f21c6220444288bd12b65bbcaff91d8a803582ca0056c7a51221fc2538960a0ef16e44a550e3a1c616e44a550e3a512582c442887f275a253c4b0821f2f82220c4ad89352dde258c8a8823d087a438c884907706ba5b1c0c99451256a55bc9f7528ba2821fd444a88c4aaf34504abc5701a51223bcb80822b12c1500e8a08dca9e3f4a24aac8245047a44d44a78f1f28054326b0592892192126c96b894d251616c4405959d295e3dc499b92692f42448caca528ba51216c4405936125165e842f394af112a54a2acad5592b29599eb058c86a513582c4a84f9dae363e74944560bac16))) (q (ReplayFast.packedGroup 4 0x4d8c7894e89a6c619b2854d3630cdd5f06be090a91d1155e640589352af1582eb0591769e4f3c9c9445363a6c64a228fdd1fb25115566aac9288a34f08f49444f0784224a227dbc13925115d0611b9288a75b091494450bb84564a22854c4a7251145068a088c69eaf3d5c85456b1ad6242ec43f8961275a582c944822b2e814eb609c9288ad634a24b58894f275a253411b887f12c2129c1158fb6a75b4a249d6887f12c24504253894b12b6202c6d696b1129e22141158f0719fe25645e188831102469c8bc8963253a44bc8a893d1282a0f7c1ae9531233e4df4b3393b11849599eb338b95129649ec805902517122e7c9bc8c4f129e54447df8c1d27024b9cbb58bb9227e30649c5937f1f4a4e0c6b790d526da3ea47d092652f665e049bd8ff92a9e3e74acc517992b6202c8bc96ed1fb95ac64ad96b1251204e4944887f12c2129c4a5894d045622147838959200e55c44b182452c89401eb0592892cce309c8d393ad178621fc4b084a71296401c8059025129a08ac5ca9029110a41ec4418f0712b252b478d958d19fe35bc4409763177244fc60c90d527fa0f7c7e08b89173e5ec47d494032bd240caa01d403251221fc4b084a71bb6545c1229348a067599c6139763200e402c8128fc117122e7c5da9033182a4e84626939b2f02) (q (ReplayFast.packedGroup 2 0x55e6b5893ad1296256cabc894d2e823d5a9d6c94f275a258c4ad89352f82258443f9222af835f047db93ad1296258c85d96b1263a4d8a9d6d6b112964eb4b0591a72ab2253431b8f1321523a2472d934d2fda4bd476b88971e4e17ac8a0560b9f6e5f04b0553ada75a3d5ebe08fb72c154d8e9b18f569e27) (ReplayFast.packedGroup 0 0x275a55e44b18f07234e47ecb5895a112b5)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000112000000000000000010002000000000100210002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000112000000000000000010002000000000100210002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000112000000000000000010002000000000100210002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 40, 45, 56, 97, 112, 181, 184, 188, 224, 249] 0x200000100000000112000000000000000010002000000000100210002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
