import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400708de1b836050060)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822844c891) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0xd95ab248)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1ae2644b817) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0xc1d7c23c)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xee5d5254)) (leaf 0x1c23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1a626c4b893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11b886)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x4004047e0f81e038060080)) (.fork (leaf 0x16e2a453887) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0xe1dbc24e)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x124641274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x122894)) (leaf 0x1a2324638c5))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0xf85e925a)) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(inc h 5 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 128 [126, 124, 120, 112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 14 2 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2744888d) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xb155b2b4)) (.fork (leaf 0x1722d454899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xdd5b3364)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23a468871)) (.fork (leaf 0x1b22844c819) (leaf 0x11e635468))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x120890)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfa1741e81d)) (.fork (leaf 0x17e2bc5588f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x10a17b) (leaf 0xf3de0258)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1f63ac718ab)) (.fork (leaf 0x13225442815) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xbc571238)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf3)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc838e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x2023e47a879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12964b494))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xd4da2342)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0xe218428849) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x12a23444885) (leaf 0xfcdf225c)) (leaf 0x1c237c50861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 92 [90, 84, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [14, 30, 46, 62] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 4 (by decide)),(inc h 19 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 10 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(inc h 21 7 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1ce38c51863)) (.fork (leaf 0x1922a444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1722dc5a899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0xdb5af35c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422644a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xc4d82302)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0xf0dda3b2)) (leaf 0x1ba36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2644a893) (leaf 0x134838))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xba56d2d8)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x5b036)) (.fork (leaf 0x1722c4548a7) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe55c3250)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1ba2844e895) (leaf 0x13b846))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xd2d9e244)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a25446885)) (.fork (leaf 0x16a2cc4a835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfadee25c)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 88, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 15 2 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xb4561234)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e21c434831) (leaf 0xdfdb824c)) (leaf 0x1e238468851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1111f5)) (.fork (leaf 0x1762744d893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x121892)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0xc216428849)) (.fork (leaf 0x1622b454831) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf5de4258)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1161ed)) (.fork (leaf 0x13e2644b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbed7623a)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1762bc568ab) (leaf 0x146685286))) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0xeb5cf252)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2023e45c879)) (.fork (leaf 0x1422744c891) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x124898)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1f23a45c8a9)) (.fork (leaf 0x17e2dc59897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x18e23c44887) (leaf 0xffdf825e)) (leaf 0x1c236450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 19 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 4 2 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 16 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ce39471863)) (.fork (leaf 0x1922a448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1c629c528a3) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x12581a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x10915f) (leaf 0xc3d8023c)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x19e23c2780f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xefdd8256)) (leaf 0x1f23644c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1a62cc4d893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xb85692d0)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x4c018)) (.fork (leaf 0x15229c43827) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe3dc024e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xd1d9c244)) (leaf 0x1a232462849))) (.fork (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0xf95eb3d4)) (leaf 0x1c237c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 2 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 2 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 14 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 7 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1de39c718c7)) (.fork (leaf 0x19a2b446885) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb355f2bc)) (.fork (leaf 0x1f23045c8a9) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21b434851) (leaf 0xdedb624c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11f63746c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xcad8e240)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x820fc1e83b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0xf4de2258)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a25442815) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xbdd742e6)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0x670ae13c24045086)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe95cb252)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1f23d46c879)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xd5da4346)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x1a21c430851) (leaf 0x202384608a1)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0xfddf425e)) (leaf 0x1c237468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 92 [96, 84, 124] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 13 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 19 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19626c4788b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x119802)) (.fork (leaf 0x1f22e45b899) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023fc5f87f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0xdc5b1360)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e23b468871)) (.fork (leaf 0x13225444819) (leaf 0x11d633270))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xc758730c)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0x19216428849) (leaf 0x14226410819)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1478de))) (.fork (.fork (leaf 0x102a03) (leaf 0xf25dd3b8)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xbb56f238)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x64048)) (.fork (leaf 0x1d22a453889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0xe6dc6250)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23dc74879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128649490))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd3da0246)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe21842884d) (leaf 0x1d232454889)) (.fork (leaf 0x1ea2d452895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfbdf025c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(prev h 18 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 10 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 21 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625c4a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb5d642c6)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e4788e1)) (.fork (leaf 0x15229c51827) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe0dba24c)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1762744d81b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xce595242)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc21742884d)) (.fork (leaf 0x1e2304588a9) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0xf75e725a)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xc0d7a2f2)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0x9a11406805)) (.fork (leaf 0x1d62ec568ab) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0xecdd2254)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844e891) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0xd85a9248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2cc53837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x15226444887) (leaf 0x1015fb260)) (leaf 0x20238450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 1 5 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(inc h 20 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 2 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400708de1b836068060)) (.fork (leaf 0x15222442809) (leaf 0x131832))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844c821) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xd9dac248)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e27c4b817) (leaf 0x13783e))) (.fork (.fork (leaf 0x10415f) (leaf 0xc2d7e23c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1622b45588d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12b826)) (leaf 0x1f236464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb7d68236)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x112201)) (.fork (leaf 0x16e2a453827) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0xe2dbe24e)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744d88d) (leaf 0x124e42482))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd0d9a244)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0xf8dea25a)) (leaf 0x1fe3846f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 11 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 5 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 63 1 2 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 14 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 20 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb255d2b8)) (.fork (leaf 0x1f22e45a899) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a2a452825) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1e21c437851) (leaf 0x12689c)) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc9d8c240)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0xfa1d41e835)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0xf45e1258)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbcd722e2)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x7f07e)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23d474879)) (.fork (leaf 0x13e26c4b88f) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xd55a3344)) (leaf 0x1b632c4584b))) (.fork (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1c236450899)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x12f82e)) (leaf 0x1c23746c861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 7 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(inc h 19 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 10 5 (by decide))⟩,(up h 101 [109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 112 [110, 108, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15623c4688b) (leaf 0x106605408))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x2023fc788ef)) (.fork (leaf 0x1822e45b899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x2023fc778bf)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x10716f) (leaf 0xdbdb035e)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1e23b474871)) (.fork (leaf 0x1422644a819) (leaf 0x138840))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xc6585308)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x16e25c1b817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0xf15db3b4)) (leaf 0x1f637c6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1f23a454869)) (.fork (leaf 0x16a2744a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11c888)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x43)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0xe5dc4386)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1ba2744a88d) (leaf 0x127e48276))) (.fork (.fork (leaf 0xf21c434867) (leaf 0x123816)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x1722a44c889)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfb5ef25c)) (leaf 0x1c237c6e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 6 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 5 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 15 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1622844888f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf216424819) (leaf 0xb4d622c2)) (.fork (leaf 0x17e2ec5983b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc788c1)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0xe05b924c)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1161f5)) (.fork (leaf 0x1762744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xcd593242)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf21a42c849)) (.fork (leaf 0x1822c456831) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x12d8aa)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16e2644b893) (leaf 0x115623444))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbfd7823a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820f418821) (leaf 0x3205404805)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x12a8a4)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c22844e899) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xd7da8248)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023c4608b1)) (.fork (leaf 0x16e2cc53897) (leaf 0x151872))) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x130830)) (leaf 0x20238468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 1 3 (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 4 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 16] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1ca38c51863)) (.fork (leaf 0x15226444809) (leaf 0x105603404))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023c4708d1)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xc458123c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x1a624c29813)) (.fork (leaf 0x1da2b45588d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0xf05d93b0)) (leaf 0x1151d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb956b2d4)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x54028)) (.fork (leaf 0x15229c52889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x128820)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1ba2744d88d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xd259d244)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x15229444885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x12e8ac)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 9 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc216424819) (leaf 0x11a884)) (.fork (leaf 0x1f22e454899) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe21a428831) (leaf 0xdf5b724c)) (leaf 0x1c234464891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xcbd90240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xa213424845)) (.fork (leaf 0x1622b454891) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0xf55e3258)) (leaf 0x3b83f0700dd1b43506605c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11d88a)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x145683286))) (.fork (.fork (leaf 0x106a0b) (leaf 0xea5cd252)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x2023e474879)) (.fork (leaf 0x1c22844f89d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xd65a5348)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722d4548a5)) (.fork (leaf 0x17e2e45b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x12e23c44887) (leaf 0xfedf625e)) (leaf 0x1c236468861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 92 [84, 76, 124] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 7 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 19 6 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(conC h 2 (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05402803) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb0559232)) (.fork (leaf 0x1822e45a899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x15a29451885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xdcdb2362)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b22844c889) (leaf 0x11de34466))) (.fork (.fork (leaf 0xc216428821) (leaf 0xc8589310)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc5388f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x104a07) (leaf 0x12c8a8)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13a2644a815) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xbbd70238)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x70060)) (.fork (leaf 0x1722c454889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0xe75c738c)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xd45a1340)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xe214426811) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x14622c41803) (leaf 0xfc5f125c)) (leaf 0x1c237c68861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 34] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(pinD h 19 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 10 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb6d662ca)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023e4708c1)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12781e)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1fe3e47b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x13a844))) (.fork (.fork (leaf 0xea19431845) (leaf 0xcf597242)) (leaf 0x1ce35c63887))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0xf7de825a)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11e80c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb21240c809)) (.fork (leaf 0x1d62b45582b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1f21e434859) (leaf 0xed5d3254)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844e821) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xd8daa248)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1025fd260)) (leaf 0x400708de1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 1 7 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 20 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444885) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c230450899) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0xd95ab354)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49817) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10115f) (leaf 0xc257d23c)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x12223c0880f)) (.fork (leaf 0x1622b4558a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeedd63aa)) (leaf 0x1f236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb7567236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x4004047f0fc1f03c060080)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0xe25bd24e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xd0599244)) (leaf 0x1d2344648c7))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1762d459893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf85e93d0)) (leaf 0x1c237c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 5 2 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 2 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 2 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x12681c)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x2023c468871)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc958b240)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1c628c31823)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0xf3de03be)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x7c078)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x129822)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1f23d4748d9)) (.fork (leaf 0x14227c4d88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xd55a3246)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x1822e450899)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0xfcdf23e2)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 7 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(prev h 19 3 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1d638c51863)) (.fork (leaf 0x13623c4688b) (leaf 0x106605262))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc708df)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13065927a))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdbdb024a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b22844c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xc5d84306)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13225c0c817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1f23a464869)) (.fork (leaf 0x13a25449885) (leaf 0x10f617268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11c808)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x60040)) (.fork (leaf 0x1622a453889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x108175) (leaf 0xe5dc4250)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xd2d9e33a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe21842884f) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2d459835) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfadee3da)) (leaf 0x1c237c6e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 6 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 15 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 9 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11218d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xb45612c0)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1e21c428831) (leaf 0xdfdb836e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1141f5)) (.fork (leaf 0x13a26c4981b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xccd92242)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x10714b) (leaf 0xe21a428849)) (.fork (leaf 0x1e2304588ad) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x12d82a)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c49887) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbf57723a)) (leaf 0x1822fc588a1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x10a20c02803)) (.fork (leaf 0x1762b4558a3) (leaf 0x144858))) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12a824)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23645c879)) (.fork (leaf 0x1822844e899) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd75a7248)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1e23b4588ad)) (.fork (leaf 0x17e2dc59837) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1005f925e)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 1 2 (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 2 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 2 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1d639471863)) (.fork (leaf 0x1922a44c889) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1c2374688cd)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c629451883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x12589a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x3205c0a813)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14685c))) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0xf05d9256)) (leaf 0x3b03e0700d91ac3504c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb8d6a2d2)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a453827) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xe45c124e)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xd1d9c336)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf21d434865)) (.fork (leaf 0x16a2cc52895) (leaf 0x14c868))) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x12e82c)) (leaf 0x1fe37c6d85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 3 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 9 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1de39c718a7)) (.fork (leaf 0x15a2344280d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11a804)) (.fork (leaf 0x1f23045c899) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe21b434831) (leaf 0xdedb636a)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1f23d45a875)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xcb58f240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfa1ec1e83b)) (.fork (leaf 0x1822c4568a9) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1d43683d) (leaf 0xf4de23c2)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11d80a)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286))) (.fork (.fork (leaf 0x105177) (leaf 0xe9dcc252)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1f23d45c879)) (.fork (leaf 0x14227c4e899) (leaf 0x13c848))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xd65a5246)) (leaf 0x1151cb))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1622b4548a5)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x11e22443883) (leaf 0xfe5f525e)) (leaf 0x2023846e861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 92 [96, 76, 124] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(prev h 13 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [29, 30, 61, 62] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 62 [58, 54, 30] (by decide)),(prev h 19 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 7 (by decide))⟩,(bitC h 36 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(inc h 22 3 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744688b) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x119882)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0xdcdb224a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644a819) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xc7d8830e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10317b) (leaf 0x12c828)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbb56f2dc)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x6604c)) (.fork (leaf 0x1d22a452889) (leaf 0x142854))) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0xe75c7250)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xd45a1246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfbdf03de)) (leaf 0x1c237c688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 21 5 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c4a893) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb65652c8)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e4788c1)) (.fork (leaf 0x16e2bc548a7) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe0dba372)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b62744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd219431825) (leaf 0xced96242)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe21b42884d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0xf75e73cc)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1ae2644b887) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xc157b2f4)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x11e21c07807)) (.fork (leaf 0x1762b45582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0xecdd23a2)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c23045089d) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0xd85a9350)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x17e2dc53897) (leaf 0x152874))) (.fork (.fork (leaf 0x19226444887) (leaf 0x101dfc260)) (leaf 0x400708dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 1 6 (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(prev h 20 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 17 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 11 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(inc h 23 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x15226448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1c2364688c9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c230450891) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac356)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1378be))) (.fork (.fork (leaf 0x10815f) (leaf 0xc357f2fc)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x15e23c1780f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12b8a6)) (leaf 0x1b23244c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a626c49883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb8569236)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x42004)) (.fork (leaf 0x1ce2a453887) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0xe35bf24e)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xd159b244)) (leaf 0x1a232463849))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ce38c33863)) (.fork (leaf 0x1722d459895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf8dea3d2)) (leaf 0x1fe3846f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(prev h 11 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 63 [59, 55, 127] (by decide)),(prev h 20 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a27446885) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215424819) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822e454899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x16a2a452885) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xde5b524c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11f637270))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xca58d240)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x148860))) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0xf45e13c0)) (leaf 0x1c23744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x143856))) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0xe8dca252)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xd5da4246)) (leaf 0x3943a86d0ce19832c6108a))) (.fork (.fork (.fork (leaf 0xe218428811) (leaf 0x1c23745089d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x12f8ae)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 92 [96, 84, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 7 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15626c4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x2023fc6f87f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x108a0f) (leaf 0xdc5b124a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x2023c476871)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xc6d8630a)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0xd216424845) (leaf 0xc216410819)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14785e))) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf1ddc3b6)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbad6e238)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xc3)) (.fork (leaf 0x1d22e4548a7) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0xe65c5250)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e47b879)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x123896)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe214426849) (leaf 0x1b23244c889)) (.fork (leaf 0x1ea2e45a835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfb5ef3dc)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 6 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 18 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 84 [83, 92, 116] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 4 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1e23a4738c9)) (.fork (leaf 0x340580a012223044010) (leaf 0x133836))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xb55632c4)) (.fork (leaf 0x17e2ec5589b) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xe05b9370)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xcdd94242)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x1822c454891) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0xf6de625a)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13225c49817) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xc057923a)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x11221404805)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0xec5d1254)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1422744c821) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xd7da834e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x1308b0)) (leaf 0x1c234450861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 1 4 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 20 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 4 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 11 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1d639c71863)) (.fork (leaf 0x19226444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023e4708d9)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x1141fb)) (.fork (leaf 0x1c62cc538a3) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0xdb5af24a)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1422644b819) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xc4581300)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1322540c815)) (.fork (leaf 0x1622b45288d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0xf0dda256)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1e23a4648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb9d6c2d6)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x5602c)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1288a0)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x112a23)) (.fork (leaf 0x1422744a88d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xd259d338)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d459895) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0xfa5ed25c)) (leaf 0x1fe37c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 21 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xb3d60234)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a2b452825) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1e21c434851) (leaf 0xdf5b736c)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x121812)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x19231c24847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0xf55e33c4)) (leaf 0x1151dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1131ed)) (.fork (leaf 0x111195) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xbe57523a)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0xeadce252)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x2023e46c879)) (.fork (leaf 0x1822844f899) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x124818)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x1722dc548a7)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x14e23c44887) (leaf 0xff5f725e)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 1 1 (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(prev h 19 6 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 4 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1ea394718c5)) (.fork (leaf 0x15a2744888d) (leaf 0x132834))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1f23045c8b5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe3bc6f87f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xdd5b324a)) (leaf 0x1e2384688cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x2023c474871)) (.fork (leaf 0x14226444819) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x120810)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1422741081d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10817b) (leaf 0xf35df258)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbbd702de)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x73)) (.fork (leaf 0x1d22e4588a9) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0xe7dc8250)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xd4da2246)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x18a23442883) (leaf 0xfc5f13e0)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 92 [90, 96, 124] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 127 [119, 111, 63] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 19 2 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 66 [65, 70, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1d239c648a9)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10c611420))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11b806)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023c4708c1)) (.fork (leaf 0x15e2a453827) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12789e)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17626c4581b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea19431825) (leaf 0x122814)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1fe1fc3d86f) (leaf 0xf7de83ce)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1fe3c47786f)) (.fork (leaf 0x16e2644b817) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x11e88c)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1322240c809)) (.fork (leaf 0x1762ac5182b) (leaf 0x14585a))) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xeddd4254)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c22844e821) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa352)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xea15429845) (leaf 0x2023e4608b9)) (.fork (leaf 0x17e2dc53837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x15226444885) (leaf 0x102dfe260)) (leaf 0x400708de1b834050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 63 [61, 55, 127] (by decide)),(prev h 20 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 11 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9c7fa4feb9fce3fac5434fe79fce3fa45394fe79fce3fc47f18a5d14be294c52a8a45146228ac4bb8a2c9feb3fd47f58fef1fe63f947238b211c862c0458f8b0b16122a1c54c8aa915722b3c5748ac915962afc5608ab7154e2a5c5428a7d14fe032c264894a9c873fcc7f38fe91fd63fbc7238fe51dde390c7f68acd14ba2b9c5398b03150e2b8c54c8ac915522ae27f9cff31fca2aea7f9cff31c8e2aaa7f9cfef1fe62a6a7f7cfeb1fde2a2a7f5cfeb1fd229d27f5cfe71fd6298a7f3cff11fce291a7f8ca3f1f6e29027f6caf11fda2bba7facff51fca391c7f98fef1fd23fac5828b0715de2bc47778ae71c862b3455d8aab15362a2c53a8a611fdb294c4bf8a549c872bc45778abf131e2b02777caf115de2b544c98ad69feb3fd47f78ff31fca391c7f48fe715d62bb456a8ad71dde29d45458a9b15562aec5668acf157e2b0455c8aa915322a1c5398e43148e29745298a55014a12344a44e43947e390c5204eef9fd63f9c5308a6314aa291c7778a409feb3fd47f28e471fe63fbc7f48feb1fce3f8c5688ad3157e2aec5558a9b15122a2c53e8a7514c2298c5298a49003e28ac5184fef9fd23fbc53b4fe994d63ee45364ff59fca3fd455e4fe5955e3f0c5584ff59c8e3fd45564e47953e3eec5504ff59fe63fd454e4ff39fe63fbc5468a8f14fa29dc5358e4714d93fd67fa8ff315213fd67fa8fe514f53fd67fa8fe914d13fd67fa8fed14a13fd67fa8ff114793fd671d8e3914513fce7f28fef14f13f967f48fe514cd3fa67f68fe9149d3fb67f88fed14753fc671c8e37144d3fbe7f28feb14c93f967f48fe514993fa67f68fe914713fb671b8e3514493fae7f28fe714953f967f48fe5146d3fa671a8e3314453f9e7f28fe314693f967198e3114413f8e7188e2f143d3f7e7ef8df89fc337dc7efc95f1be93f4e7e98cba9fbb3f4c65c4fdb9fa632da7eccfd319693f5e7e98cb29fab32c47e9c955195d3f4600489c900153f3e00489c700153f3600489c500153f2e00289c1000d3f2600289bf000d3f1e00289bd000d3f1600489a300153f0e002898d000d3f06000898900053efe000898700053ef6000898500053eee000898300053ee6000898100053ede000897b00053ed64b0895712e13ece4af895512dd3ec64ab896112d93ebe4aa895f12d53eb6430800a9f57217c0054fa990ba002a7d3c85b00153e9642c800a9f47215c0054fa19062002a7cfc82f00153e76416800a9f3720ac0054f999052002a7cbc82700153e56412800a9f27208c0054f91903e002a7c7c81d00153e3640d800a9f1720640054f89902e002a7c3c81500153e16005881300113e0e005881100113e06005880f00113dfe005880d00113df6005880b00113dee005880900113de63cd80069eef1e640034f758f2e001a7b9c795000d3dc63c980069edf1e440034f6d8f1e001a7b5c75d000d3da63ad80069ecf1d640034f658eae001a7b1c755000d3d863a980069ebf1d440034f5d8e9e001a7adc74d000d3d663a580069eaf1d1c0034f558e8a001a7a9c743000d3d463a080069e9f1cfc0034f4d800e1cf40024f4b800e1cec0024f49800e1ce40024f47800e1cdc0024f45800e1cd40024f43800e1ccc0024f418e2e000a79fc71500053cf638980029e771c440014f398e1e000a79bc70d00053cd638580029e6716940014f318b46000a797c5a100053cb62cf80029e5716740014f298a26002a793c51100153c96287800a9e4714340054f218a16002a78fc50900153c7627380029e3713940014f1989c6000a78bc44b000d3c5622480069e27111c0034f11888a001a787c443000d3c3622080069e1710fc0034f09887a001a783c43b000d3c1621c80069e0710d40014f018832000a77fc41700053bf620a80029df7104c0014ef987ee000a77bc3f500053bd61f980029de70fc40014ef187de000a777c3ed00053bb61f580029dd70bb40044ee985d60022773c2e900113b9617380089dc70b4c0044ee185a2002276fc2cf00113b7616680089db70b2c0044ed98592002276bc2c700113b5616280089da70b0c0044ed1857e0022767c2bd00113b3615d80089d970ae40044ec980120adc0054ec780120ad40054ec580120acc0054ec380120ac40054ec180120abc0054ebf849a001275ec24b00093aee12480049d73091c0024eb7848a001275ac24300093ace12080049d6308fc0024eaf847a0012756c21100093aae10780049d5308340024ea784160012752c20900093a8e10380049d4308140024e9f8406001274ec1ff00093a6e0fe80049d3307ec0024e9783f2001274ac1f700093a4e0fa80049d2300140f980069d1f00140f880069d1b00140f780069d1700140f680069d1300140f580069d0f07340004e8583960002741c1c900013a060e380009cff07140004e7d821a000273dc10b000139e608480009cef03e40044e7581ee0022739c0f5001139c607980089cdf03c40044e6d81de0022735c0d3000139a606880009ccf033c0004e6580d20012731c0670009398603280049cbf018c0024e5d80c2001272dc05f0009396602e80009caf016c0004e5580b20002729c00100ae000a728c00100aa000a727c00100a6000a726c0450001392e02180009c9301040004e47807e0002722c03d0001390e01680009c8300ac0004e3f8052) (ReplayFast.packedGroup 6 0x284c4015179a00e01f42f45177928e109c34883e2a2eb21e443a8fb4a2e7075c19a517192a2058c8a7516f89921614323516d92a216ec85985790c9945ae17c825522b145a60af814f0b76192a8b3c4650bbd459688a833aa1f3455c87890f521f225628b1c94f10d216cc2c8516192ba1c6c3dc8802a16725448598606a2bf06640cd8334a2bb253c43285790b25456e23285270bd145661c683b0a2af1e148aac23912b1454e2e285bb221d454619c81130ac5453e0998950a037258c497901aa29b253429d85a90ad5452e4a78847107a15847da85911f5216628a4c94712f2451e0118946a27744ec6b65145a27635aa89cd1391b8d450e89d8d6ea28344ec6b8513fa272372289ec94b0f3e12dc26e513b9ace3f246b451399b863f3c6e2513792a2055c0995135a2223ec42df85e8a267253c17a82fb1f66164c7e790d98af24362891c95102ae448a898c26f04a20aa2897c15712a2055c0af85bb0c0943ae8758d84a25b43ac6c1512ba1d6361a894d0eb1b11449e6cb82791b3144966f1830b1bc9448e1ac8132a2430cd419c8ecb2229447e12c8200a23b09441c683b0a237252c8888fb10962136a88cc4ff09ea02fa88bcfcd0581445618182ff1f65444e32c8686a22311542358fb0a21f04ec4a8510d8f5609a44ad510b9f8e0d0c1005109929e16442cc8fa921b1441e0d08958a1cf25941e890e706063eca87ec85110aa43f44ac510592a613cc340510391560bec1d8510192ba076415350ff92a613ec49e8680a1fb075c87dc19f12b143e64ae84fb127a1e9439087faa1ef253c2c885991f5221ac7da50f5844e086c7d750f38ca61a1a878c22304323eba877c595129d43b62a2810112a143ae6bf8fcb1b0143a628186270d01439e1e88ee707a9439647d8962a1c71e943d390e185f206da86fc7bf1f6143763d087a91f61436e4938964a1b315cc7da50d78b76179a86ac8f9142e23d2869c7830f1225640f082a2a1a316ec2f34e9b9cb6432474d82a2a19f3b7c7d950cd8ee21d9c7d850cb806e10144a350c99c860a8c7558eaf1f5d431e423894ca16b0b8485a50c581be13dc4a550c3855226e472150c1867626ec19b50bf9eca42f67828fb0a1773d947d850b9929a044c4a7851f0ad542de3d98fb0a16b078419b50b3a0fe42c62a18fb4a15f120c30250ad907a211c7da50ab935205ea854c95d0f661e7c40050a78e5e07a44ae50a5918a22f44a8836712c9428e390895aa1430b8c4a6909f8816158a84ec95d0546426e130825d12964266216895aa12f14b428d8fb4a12b01f405a5093846208ec848c7fd12b9423e29185171f6942364ae825f054d422e1c8890712c942264a4847508a212a2843c3d712c9421611082171f5d420e22f84a2a1030f544b2507f92a214dc2de8606a063254c8188680a0fb0374070907b8d02254a83cce2d1c7940368068d40a0ef403469f5075a01a34f2839d00d1a7541c68068d38a017402c5f9506fa0162fc2836d00b17dd41ae8058beca0d3402c5f55067a0162fa27facff517053fee7fd8b6ea0cb3fec5b650639ff62daa830cffb16d1417e7fd8b669fef3fdc5a4505d9fee2d1a82dcff7168941667fb8b42a0af3fdc5a04ff39fe62cda82acff316693fbe7f78b18a0a73fbc58b4feb9fd62b82828cfeb15bd40268048ac4a09f40245614fe59fca2ad2826cfe51565391e7238aa4a097391c5514fe79fce2a52801d003150541268018a809fd33fa453850479fd229ba7f8cff1148941167f88a429fc73f8c51950439fc628c2820ce2f143940fe4b0890aa07b2584457503b92ae1b9a81cc95f072d40de4af8368a06b257c1a8503392aa06c27a9c95d0ff61ff47a98a111f6140c628280db129140be3438952a05b17e409c502b804e251a814c5bb204a409e1ac8950a04b16ec2e2902382722542810c51f0bbd407e07280dd1292252c205845909454076395895ca03722ec47b4e9f85463a7c153501992ae251c4ad818f0d49405e29c854b1f6940564ac817f03aa0672809c9590e4a1cc44ad901182fe0672807c301060a3eca806cd351f8234da805cbe51f7e2f9a721c2a512b93fce7f78b1d1fe6390a802c09b013a25447d784891f8e3ec27f7cfeb1fde40127f9cfef1fe62ba27f5d0091fd62b1a7f7cfeb1fde2b2a804cabf1582401e803894b08ba11a44a48081128d401e043807b128e11844a4500595ca2bf457f8eef15bd3fae7f58fe5156d3fae7f58e47154d3fae7f38feb152d3f9e8018fe71509400e53e8a7f1ffb3ff44a5842f129d3ff602689470856253a7facffb1fea2dc27fdcb631f8a2d927facff51fe63fbc5af8b4d169e40047fd8b0115ce2ba456a8ad715922afc56080a3091625227fdcff71fea3f9c7f58e471fde3f945af900116c22d247ff8b3516363fec5428a971ffa2a9c55b8acaa0032d3c5a68aef13322bc27ffcb4f169a2c8c4cf8b249ffb3f9c7f58e471fca2d3c5a68b1b163a2c245858afd15ca3fec5428a97154e2adc5638abf1582031c261894a9ff72c2c5848b4f169a29f453f80c9098a252a7facff71fea2d2a7fbcb3d1f7a2cfa7facff51fde3fcc59c8b3b16462c947fb8ac915d2390c58d8ff9961226745854e439c862c027fbcb2516462afc4c88ac09fe73fbc7f98ace9fdf3fbc7f28ab89fdf3fbc7238aa89fdf3fac7f78a989feb)) (q (ReplayFast.packedGroup 6 0x36fa946d28d1b9d4a2e9458dd6a4b349646ff525ba4b6381a944d2891c314c6e94b8bfea6334a5c600531798a2316298acc5118b54c4e6288c5ca62331dc63f530f98ee3202986cc7719054c2e94a8c8ea6134a546485307a526358a982d2931ac94c0e9488d92a6034a446ca52ffa51e370297ed28d1ba14bee9458dd8a5f34a5c60152f7a52a324a97ad2891c353fee7fd8b80a5e7496470052f1a4b638227facff517314bbe2d985b50669427e4a68621213d4bb62be85751f694bae0ec82aca5d30cd419d81d11cfa259a973c9491d5a3a8c05d50a586b642944b152e5861e0c447d952e38d32219c41052e1a5ae282492492d8a5bf149c4a352dd8706258a96bc77b25ae257296dc949080610444a3807523394b661bf8962a5af1e1c1198948a5ab253442692d38b72158a968c5e71e16177a967c40707f225a2966c0e512914b2e3119166a5933e6c7da52c782ae2592962cf9b1e4e3ed2961cf151f614b064ae87ff257f136426e8f7522214af6426885506694aee0a6815112ca254445d8926a573158c2b6883d256f3c8c7da52b591ce238c2b152b392ba039415152b1a162180a957d0f712b54ab67d58fb4a3a347441dc892aa5573c34788864aa553253c29084251fed4a9e2dd85e8a54b0edc4b291d12536249a951c4b1096e3ec2950c66312a14a7e1f38946a53b3ff4212842d235a251a94dc1590cda254294cc2a712b941560d181a912cd3fce7578eb90199410e1c683d49fc717a44fd85e0a00305248be4ff78b22253a7f4c94f0ae6165a801c2a912b93ffe0628fae9fdb3fb457c4ff59fea3fee7fd894d1ffe3fac8048fe51c8e3f9c8018fe91fe2296452a8a531fee10344a44ff79ffe3fac8048fe51c8e3f9c8018fe91fe229645298ff716b62d3482880a715a93ffe7ff8fef1fee2d6c8008af89fff3fdc5ae905d16b63ffc5984fed9fda3bbc8288afa9fdb3fb47f88a591fd2400c7f38e471fca40247778ada9fe33fc47f19041143628648218a2b12e628b27fbcff71fe6414c5858b0920aa2c8c4ce8b24a52f25344a78bf70b622fd294ad29512ca321c3358c84a52b321c9068c84a527356c7e38d5ca5234a444a58d8b04d63632948cd8d221a362a947cdbb1f9a36f2946cdcd2492372a945cdd31fa23752944ce172116385292dce031c0a496c933d1d112c9496e92d926712c54a1e4a6885124454a1688a9086a507100c2938562a503429445d9080a4ff25342d59212a4fb22a423185dea4f732f43498cbea4f3334466986bb0d5e25a293bc093012a259a93ac51f0ac549ce036807f243549c68dc90a0a4df18144a8526d929e16ac8da526b84b201fc885525d8ca64972934cfcb1f61499e701835b1c09499628f85e8a4c73894713526181860314842525f8af2253a92ec5bb0c95496e70190a51c0949666fd91af1bf9495e2798948a42316ec9085255894e25228e2c1db2389494e7db8968a4a32b5423f8ad69da70ce47698334a49f0224100524d970a15145c3524b8a8225a2924c2e305ca258c4298958a48f256c3848a050e0d4916129825b1f5d490e1f18946a4833fa4801523f92c608c41c1523d9252259291dc22b054548e665e86a3197d48de10a8e42a46b0a9c151821f243548ce23a847d1f6148c64958964a45f1a1c31785e8a45b259449289fd125548ae4928964a45312944a45227a00e18a403e8085129247a4912c4f31295488e4a685210806158a8cdc94d2426466c2b152218e561fea90fc95b037625e40e0521d90aa213419d509985f20bec84c8590a43709bc13a8faea2cf149c8b35215a42a252290cc94901ca485e90490f1242b477c04c80b6a427253420588510ac5428617090a112b148464a886530c1a181a8efc949238646744c591dea41f0d641c0520d82be058c4a9865d12a1482e45b8fb4a4132524047806d017d481e4a9920582ae05ea901c6ab0d664612900c7690ee63ec28ffc24f04de0aaa8fec95d0ffe3d643fd4e4592b606dc72281c0a3f7170c2f051f9928e0fa44e783e4a3a347444668950a3ef218c7da51f5836e256a8f9c94923e308c44b151ef8c3640828f6c1071f6547ae270894aa3d3252420587830945479e1148faea3cb258c04c808f1f5e0d0c1148382a3c716ec4a851e180da477e03f8faea3bb13ec8edc2a912b947660dc895aa3af08c44ae51d5a3a20d648e9c8fd12c54746852836112c5473e2558948a39b140c4ae51cb9d2646ca8e4c5c52381471e47a8962a38b1ca44ad51c3929202dc4ba80baa38304dc4a851bf8706272c1c051bd8702258a8ddc94f2373147c4a64e5b92a2397472d8136a36f253c4a691b58a3e16428d9c95b031606da8d8cffd0096458c4ad51af868e22ac4b151ad92b607548d5c17f036d46a64b2815706b242028d3c76d0ec23ec28d2c94b09be274426e51a380f201ac7d751a19f063dec185918b12c9467e4a885bb0cca181a8cec0b51291466e01b80b4a33306744ac51979296137c4ed84e0a32b253c4a5918112d2136c77f8592a32721dc4398fb4a32325743fd87fd0f461eec7d8518f868a0d1c2ef518d826a25428c5c881110a3ed28c4c65f0a76182a8c3c94b096a137477e8646a30b12bc25a8968a307252c8888fb10962137a858c5372161460620d841f12d145fe395872f066945f64a9893f0b661a028bdc95d0ff6) (q (ReplayFast.packedGroup 6 0x384497a52899c1e4a227efcdf31fbd413e6f88fde9fc337bc7f052ff9b6a4bfa804cdb325fd4c166a89304a0cf353c982500d9a664032999cd31201941de6979076a66334b483b50759a5641d298dcd2920e941ce6939072a63334948395071a0e24c6469152f9a5f2343298cd2f91a114c969928cf2a5f34c946775295a52a3362992d29519a9412e8258cc4a52b412c6604fd3995a3f4a991ccab1fa53f766548fdca617329c7ee4fdb994a3f6a984cca31fb53f666508fd89faf327c7ec52f7a5ee3f5a7eacc9b1fad412e8258fd4a5ef412c64e530d98ea4c328a2cc7326194c3e638930ea27731bc987531198da4c428a1cc6b26214c9e6349326a653319c9935141a2824ca2990cc632651412e8259320a283412c6325313989e4c4a896cc4d26254c566259314a1d7312498a5317988e4c5a895cc45262d4cb6621932ca65f31049965129a2524cba995cc3d265d412e825932aa25330fc825d04b18414c76612904ba0963022948d04b1819402e5f0900aa6072f8c805506f97be41ba980cbdd20dd41b65ed906ca2732f64836506b97ae41aa834cbd520d544fe89f9068a52f2f44834504ba0964a5a89fcbd32097412c5db528d9776412e8258b9ea5fb2e8c825d04b17114a2e5c6904ba0962dda830d04b16f541965ac9064a0c72d5c83152fba5f6418282fcb5320c1412e825905ea5f7412c5aa505d9666417292ccb3120b9416e597905aa0b32cb482d52f3a5e6416282bcb2920b1412e8259056a5e72cac825d04b16193fb68258b109fd73fac7f65051a0a23fb2825d04b15e5496e57b904ba0962b62920d04b15b93fc67f89240a66b4cd492050799c5641e2822ca1920894bc650d90449fbf3f7c9784fe19fc2496a7efcfdf25e53f867f09258a5ff4bfc97d528fa51e4a2a97fd2ff25f94a3e947928ca5ff4bfc89f528fa51e44e297fcdb925fd4a3e6db928ea60b4c149805307a60e4c0a949d29325214c7e98f931ca60b4c148945307a60e44aa949d29321d54c7e98f912ca60b4c146be5307a60e35ea949d2931af14c7e98f8d76a60b4c148a05307a60e450a949d29322754c7e98f9144a60b356498253079aae4c1a949cd5525254c7e6a9931e9fab32647ea530da61a4bda987d30f26114c46988930aa64f4c9c9915329a6524a52990d32118c24c92995cc3b2655402e80592f8a0df41bc98c506da0da4c6a835d06b266141a68349332a52f4a5c5e79066a0bf2d4482f5057964e415a7f3cfe72011412e825904e9fcf3f9c7f2504ba09641327f3cfe71c8d412e8258a932092295c8235045a08a41045175403845e500696b8958a7ff102c20893fda00e46729fdce291c5641e2960d2c1129544ce1789132a6af3e249ab52b9a5722532917d22f12a54b8e29892e2a46b48d44ae5191a15246428a5c55b2295407e074901ea19343244ae50d3a1a625729acc40b26b1493e7e3924ea4d7088493552bb829e4aea95ad2b512994b6e20592daa36f044c8db51ffa3fe2572879d0f312a543a68748952a23f3f1c88f4e9b9d362572809c72b20254fe6803846ca7ef3ff421853f59ffa013a9f9c37f12c53fce7f9894aa3a3241c8e851bfa37e258a9f8c68712a540ae0a08952a29345248155131a26225727dccfb9008d4fbe7e882eea7db04c44a853eb87a225929f4c68512a53efe7df85a6a7cf165c4a753e58b26253a9f1c595129d4f863448952a7bf1a0c4a953dd9f7a13a29edc1bd12b54f661bf8962a7af248c4b253d5924225929e9c4df12954f4647b8962a79f23fc4b153cd8c1225429e5c60712a14f263018950a78f136c4a553c5900625729e1c7ff12b94f06402895ca77f20044ae5037a14a40da9decfcb0f394eee7e28514a7733f0c2265005812240129dbcfcf10654ed67e4875ea7671b3c4ac53b19f92084a9d7c3d312c94eb61ec8964a7571b4c4ac53a99f9a20829d3c0bb12914e960bd8952a74715ac4a653a1870e258a9cfc38512c5435686a8962a73b23e44b1539b855625729ccc56512994e5e2b6894ca72b158c4a653938ace25329c8c599129d4e3e26e894aa71b13644a5538b87d2251a74fce9f12b94e2605b8948a70f02f44a45385817225229c1c0bf12914e062518948a6ff15a44a6537d819a252a9bdc1bb12b54de6151895ca6ef3f1c10053758382256a9b9c1bf12b54dc63fd895ca6df12a44a4536d804a251a9b5c021128d3eee7dd8436a6d31b344ac53678da225629a1c6cb12b13eae7d59342a6cb3c8c792864ca6c7076419a53618e0a256a9afc94900fa4d7601a80b4a6b7212441f8fb4a6b3252486584032412251a9abc959115a3e447d886ab0d9d4d5604780991f5d4d4e7e38748a6a3256411a901183ae00d4808534f9d5e3ad490f534d92c625941ac9087063e0e129a5c87b10fa25a29a4c889110e25a29a3c963268b0d6496e53439f364ada933c94d0c1e42c42b550a5a14a499a961c4d923d63d3c7b792c2a68311643109020a67f257412e933d83b20a8a99dc57910ca166a99cc5bb23914cde7fe8429036d3fc67f88a5aa66b3fc452c5297a52e2fe2999d29717f54cc694b8bfca65f314462a532d98a2315a995cc5118a54ca663b8c7aa64f31dc63e532598ee31e294ad29519154c8e94a8c8ca6434a546445293a526358298fd2931abd4a469488d90a63b4a446c7528fa51e) (ReplayFast.packedGroup 6 0x12249348faea9db341c0d58d04a9d7089ca5854e98d364d0aa73c45308ce3ec2a6fc95b29b2537c4d691d8a12b3aa48e054cb929a2524a659399128e432c84a54e192ca12c4a7092a2a9cb53847d8541399c233e468c93311a9a504c8048daf1c8e352c98d8d131a2a341c6828cf50356336c7d78cd30326334285dcf752175538e6cb8d9904e609dc7d754e1a16e22e486d54af92ba52bc3b18fb0a9bf256c9bd91f502fa5362a6ec7630ede4a8aa6dcfa11f69536604a809320aa4d52972cde525ca378aa6bc94b1f624a8c22991eaa9ab25743bb9220a9a701d496f85dea9a325249d3897d2705533e4ae89630ec64f447b193bea99b12ec2598fb0a99725349d189cd273153268348c0ea98f41247f254c5997a060465f529190a24a42a61c07d128d53067ba8fb0a49714ec92554bfa492511495e547d8a7615048c24f9da7a23e744ac947d140a4ecaa5ec5b5129d52ee22c894aa97316042bf8fb4a96f07640ef9190a96b258c7fb9109108e52ce7c591c6a96305f49bb54af92ba42dca4454ad9296109422b938ca48f257485b93be9d4343ec75091989eef3ddc92354ab92ca48349f554a99eca3d4aa53d20d12c94bb65da92ed176552964ac81d72331528e4a592a323d552866838d0529361b74a4fc47108f23ec2a4ecde5201e378aa4dcd071a0a3c2c36b8968a91352244ae546d869651b285bc7bb216d52669b794978142027c7d75495a1da47b2a49cfc5231552464289291257951769f38fe928b9523e4b188a7108e471aa46c94d12c620f49e88f9f27453c2e68386e11a093c267ab8fb11e123c2c9dd548ba3823b848875489a77e282c84851aba356256a9c5c51d0a62464a85dcf0d21754a7e4a3929f13a64e2aa43cf3d12d152164a788650af24f8a867ce73219d520641d9480a90720f49d18f9f273952064228fb4a8ff45747da547d92b2258c41d93d11f3a4da2a3dc8a7108a1a3c9d45463a8c6258aa3cc2d505b63ecaa3bc94d109e427aa3acd9728b63662a39cde52316378aa29c94d26b6427a946cfb50b8215cc32650419f6a464c820529183c22562820c8b72479516e3e7945aa08f3ab488752fb9bca21fc6f14ff1a5163fc482c906316fa4bec82f8ba5264a41a4823906516fe2e4c5d58ffb1fea2e5c5d6900b178a4c048209291178244e460c8c15251a30bc6158c27228a4c5498b8fe7264644ec8a1932928164c2c9848fd7199633246638ce319be336c67e8cf919ea4ccc68c8d1528a551c68ed83b5274151be0c69116a8db060c9bb546b92ba476c4d89298a8d3061c88b546787660ef48e0546585e23b9c19e5463916e20ec9e854618d6e1ab44b450ef90ca15e4877545f87760ce2a2ec5791f69516e3e58fb09d333a647d7545988e63ec2a2bcd070dba3412a2acce519c2503c67e8cf91a2e344ca29d331263635346a594131c8e36bc80454518716513e32c8964a89b257491dc1e124753b7676e8fb2a8970d7c96e508592ba486c84291daa89342447b18f52a88f08dc3bf8962a88b45fca21c1e512b141c68388d46a88333c4688543f99e2342a7eaccc319ad3f666618cdca6434c847ec5141a2823f52996d3211fa94c7698e932c9fcf308c996532ba63a4caaa0ccc23265544fe89f8c0aa52f4a5c605528da27e304297ed2fd1771412e5d08bb8a64b2e845df52f996f22e2a830d0611721417e5bc8b90a5e74bcc82f5057a0ae417a838d07125f24c9494ad29520964bde97b9141a28244a6894931da63a4a46948913fa27e4a3497ed2fd2517418494552c1a3fa4b02830d06125f74bcc97d52e390824b8a869c77d21a54bce7f692f29fe33fc4a0c5335a66a3f9aa0bd335282d3fae99a8feaa87b4cd4a0c5071a66a41c297cd33525f14c9699a9324a52b4cd494a504ba66a412a97bd33525ed450699a9140a2534cd4894531da66a4c72948d335252144fe99a913ea51b4cd494652fda66a4bf2945d3352515418699a9060a5f74cd497d52f3a66a4bca920d3352481496e99a925a9fdb4cd47f6541ba66a506a828d33520a150ee3e887aea8731f443c654378fa21baaa1ac88b0dd150ce44586a8a863222c437542f919e22c2a16c8cf08dd50ae1458288a8530c5c0d95427862e045aa12c31700a1508e18b8314a8430db41b5541f873a0e6aa0ec90d0ce13fbe1cc82829fd73fac7f754199fd62c4aa0dcfeb283541468289418a82f4144a0b5241a4822c3a92dd25b161d3f9e7f38b0ea837490458a5419a4b62c52a0bcfe716293fb67f38feca5eb4bd47104fe59fca38827efcdeb1fbd50566f48fdea09f37ac82750499bd2413a97fd2ff1bc140268048de0a60b4c148245067a0ce4122a09d3051b4550468338da2a01b347480653339a3a4ccaa07cd1b266550366748d00a817339c680540999d2340aa03cce71a053f4e7e98ccea61b3f4c6665323a6463332989d313261944b6896930ca28b4c4c8a25405a25a4512820cc1d1865496660d8c32a0bb306c61a500b9792402a981cbc926053fd67fa8bb0a0a7414c82e4fef9fde4962823d05324b149069208af49fcf3f9c57a525b9fce496a826ce231c4d41165169044a5e328b4978528fa51e377a983d307209941269838da49c8f4c1c6cf5293a5263672826d2931b414c7e98f8d9a9fcf3f9c56d4feb9fce3faa920cfe724814bd670992f49fcb)))) (q (q (ReplayFast.packedGroup 6 0x53064ae938f2b0a53028e2d1c50e622572b15c34f223d58a617c9362ac4f00d49aa80c0ac4b49241bc91c6a0cb252401a9214a017254c314907a9fe30e2c17983b0abcb147caf29020aaa316ac4a655e5a00e11648ce939521962522aa2c95d04de476aaa1d5432a89579eaf395e52aa15156af295e728a9504eaf395e5282554a6a9495e72a8657947f85307abce4c1a98fd5e7263d4a56a94954325294bdea94954325ed44a6a94954322514a2ea94954325153fd67fa900aa6073fd49815335aa864cd2a0bd543282d4906aa19240a4b7550c92d4fedaa863fb2828d54320a141c6a94954320e14186aa19060a0bf54a482f52f3aa864bca7f5cfeb20c950f6aa1943ca0cf579c833531daa52550c98e5305abce4c1297fd5e525fd4be6a9492f8a0135794804528fabca4a3aa08d5e72821391eaf38e46a527579c94952fdaa8654a497e532baa52550c9955141aa8654a48a0513faa8654a489f5623aa522df2b10d52916fd3fee7fd8b96ac3f00e401a93950c5a2522b0ece7126d9586e7558eb72345586631492d49e1b3c347b78fb0ac2f183c2dd915aa9834dc48fe93c30ede5302865d0cb12995856906865912c9584e17092d8ac2325441ae8edf2045583e08993e6ac1b42dc7d8890521b542be8578950ab2f25643489596ac171164b04c6110bc9581e3358659274958164a592a327a5580e2bb857112d1580692488a1288957fe36d86d512d157f64a4862d2be957ee9aa9384a9d3256420194e8abf321ac9d455f59292115cafa55f78c9227e432355f587fe4e02af9d2331f62230c89755f183121a4c4ac55ef9a0e1b7c68255ed92ca4fac9d78ed507163ecaa34c34d05ba51a2841c94907fe420aaf5c68d26a5414e98c9073287f57a4a1f54bb829252ea7fcd0bb277d3fd67fd8b9b1fe93faeaa18feb164a2c8c7fc9052abd3347caa58d20abcf35ccaf389591aea57a4a23895cabd335cca018d74abcf35cc96b8d74abcb377417d8dda9ff73feca94c94d16e654a45ba554394aa550c4ac894d0822294aaa1ca552a86252401d8a52aa872954529840d1299414ea1e9052a98b5314aa18958abc722e47d855219f465482af0c2352379577e2059380abbb25341ff85212729576e2019242abb3196434555d791724f42aeac9b5273d570e08d95c2aba72b54a4b8ad6aba3256c13395c583ae571276ecee91db95716ae2895aab9f32f40c48cbeab9b3ba47d955cb81f63b72ae4c959081a0ffca52817f128d571ea859022ab8b012c8d555c3811e4702ae0c6530d1556fe1bd91c6ab7b258c924883f2a4a4f62731d19d27063a947318faea50b4a144b255bba0964a5aa0dc72b2a8141468288eef283556e620683ff2b6f251cadac17f26d556ce80b93a2ab5f2574a0195aeab632574ad7c25f267956b617095ab83c20cd2ad4c33913660ceaa22d4450669569e3c0877927b256961708958a08341044b24f17a1b2192478a864c9e273c4c78b864aab473f1488a55a1a1b219328abd1572339567e8e98a0921c956764a6894927464e5485890cb2a3a2542acdc84f2a4a555aaccc1d725794a6e906929aa9673e1ca59538b90ee4e2c884559788064d0aacac18112b1406e30b901aa88b2574a229370ab27253c9f289eb27c556464b186172b1f23049e8558d92ba1c743e093c0ab1725342c390d90aee15c49bf854712d15626212852b1fed561e7b1912ea4a725749e18a07277d54be4a6952f27453c06683953f1e02494aac2d38d1e0e4e3aac1c94b084a46949c68f7529cd56062f089ed0bc955fe1e592dcaafb252c2128465271942ce35093a8aa6754cc859557b9c82259aabcc9510cc655de30785bb216545ce1709172aadf55bc4a655759bca524c6f15573a9da54fcab8c08d1f5d55be28f9530aadb492442892d8aaa325746d39550aad735148538d429d373a6c9c4535192b20b849a85493a926403aa86c2572a1955a666989af19a1559e65e818f197d559695193c6aac7506499654c39292432c20194c32339558628c85e8aabf188c2ef5545a87a5514585555d961612e458454c9a6522ef4a64932eaab7303c6135559970e542c5c254c9a992309aaabd249109a4b62aaacd971b32554e13e827b1f5d5546a829454aa9f2b5404d8ad6aa9b1a3c9b0554b9a0e26dc6825549a16e4f0aaa3c52727255516a1e84b91611550e65e869b197d55064ae90b7234e4f02a9fcd071a0a06bc0d28966aa7b27dc2f04f97a4563e5c86d553b86be4702a9cc83910863ed2a9bcb87202e2e12a9ac15712a154ce3078950aa6325343079267216254be4ec9396a6cb4d947da552da652352c7eb931b198e3454a95ccdb19e940162419004aa5314944a75527929a4dfc4f79394a7bb1f149ee5525846a2562a91c51f129d54869b292c8aa3f14a428c8fb4a5bf2534865803525be4e52a8ed3552705546e68381ad1a0954669aa93a6aa2f198c45d93caaa2b3f2c7d7551395aa120c56b5137a6aa44daa88c95126aa47041b28faeaa1f466476b8fb2aa1b093c7d7550ba02e3f44a4a55098a56251a971cfcd25c5541e34b9352aa0b365c3e38d989dcb3b949b95503a7463eac9f35501a11e4e8aa7fc0e512b953f604e8faea9f74e3c2c68646a9f320f49e854f7a2ae08b4a7893d0a9eb07644ad54f3a1b21922a78c85112b14a6e94d8964a9df) (q (ReplayFast.packedGroup 6 0x4e447d488bf0c6e4fc4498896522b24ae4865974727065cfeb9f8950ae9f175c2e985db028e254cb9e814312925c9484588a72e924974325864712a219cc92f974721964ae2ba6c94f0296252c0a1908b12925c9426284252e924974325894712a219ccba5d4f12e8d5d268458395289e192aba3c9492e82020c037935521e24e22a27c38d289d5d1676c8e731f655d0e17d926d12a55d064a4919d2706023c878573f891249bab9ec4f30296252a92bd25712955cee84d894eae73089c041826329615cde86c92a30c9e28043235735a1b24f92b99c38f2b415cc6adc89589cbf4e0c7528e5ea9e300d4b9594f112995cbe90490f4ae5b4674b95d0cb27295ca64a5910d2c093f7e4a4876b08fa4dbaac5c58b2b155806b009370a51f4a3c7ef504fa51e413a7fdcffb175d58867fd8bac9fd73facb10500595aa2b5caa7900512a15c9e3dc87bd12d15c9606d894b09fa039c4a950c58a0a43144a9538ba716253ab06d60d12c95a2e1ff968aab4f1df4ad3561fac3e2532a2ed45d129d4b0e961894aae0b5c144a5550980ee5422b51d6a312c55b5e27f96d6ab7b20f4ade55c988165722a34c2f528d1530e20594c2aa2f545c4a85589ab12253a877d0ef129d49fe315927eac4b46bcb1256d3ada6258ab91c46b11524d4ab90c947084e490ab8fce6d1db23ecab8ec7212a815bce67a8cf72de633b2b8dce0b1c3a3f92b8cc25104b24d52b8bc94912c60d648f291c2aa5b1964906534592c608c49a2562391722402831d43d20b2418cb1189511872553c89593352286415c984905f2db233245de8cdf20d233e46078d19184e4cc4997952d2cf55c566838d0519a6334436e86b51f615c4e09691c2ad0f186c310860f2d0d3d6e9b38f5b268555deabb8950ae23252422c92012bbd5c3e4a38465275b100c8bb53ef87164fba9d7d3af134e4eb2b86ce4b12cd5c2e1ac91e4ae0f5c1c4a9570999be336c67c8cf51a325bc286fc7b721bd5c1e2dc861b20f549eeab3927b12b55206a409342ae0b13cc22c938cae0721444ac929103ae0794b80c95d12b65bfe27d87a526e13e3e7c78f8d24854bbe19a92ef2dfd52f6a5e96ff8226254ab7ec94b09ea4e32b7dd2931b615be64b188510c52471ab7bc9530a0618ac83d53cd9292102c310964ea41b25949069080a17b08ac4ac50e3a1c61e944ad50e192b6098c8704ea5a33a3a949c14e95a33a4e0c74a8ea51cbd4f2e9e590bd2799542680380752a12177a9ccd39912995b8eb71894aadeb42941bb90e4ade733acab48fd4ade3345483b96eb2ad55bbe9d98a0526d155aeb2d956b1a9659ea7ffc0c31ffd5bb683b967b1a965bae98d90752bd2343ab74c8bf27a15b9ea46945c9e3f3c7c79193e6adcb078472156e393364df2b6fc2772dbd5b867928fb4adbf09cca2d8fc31f5d42567559094a95b252c27994acadbb258c11893d89cbf397c7d756db92ba07841169378abc357844b1561392c608d4b0956d997362e929e5d3cb1ed64f32b6bd10d053647f2b6ac9490c5a4e02779d3431de64eaab69d3cf13f64f42820c965125a4102770cee11dbe421ab68c94926aa43d49c456cf9292432c9c456cda7b23a8c9cf56cb822659349cb8f2521595b268738eb725095b1e7d09108ad8b3e8484756c383ae0b8419e5305a81e345c9988d4d1a264c6c6a593051a1e4c646a4930725fe36bcb60cdb11b4e449c94956bfa69e3ebab5ecf3727655aee7d982d506aa4e7aaddd32728325a5cadd56b984de4baab5bcfe12d6b36acb59d28f1bcd5ac64a39045002e4bc2b57cad501222b5ab56d0632c455aae06b80e7271d5a467369690ad5304fc62f56a79d663abc8d456a5a1964672b51c2db06924e7ab50d34329d25a7e0c78946ad3b190c62f569b8d624ed2af0c2e12bc15a662c5858727455a5e5da857b176559ee6a693051c8e59eab42d68519a55a568e18946ad270ffc2059351128d5a4673a9148ad1f116c7d855659eea3ec47b18f61276d5316a62895d2aca43c4b2554c5a98a2572b46cf9f211d5a2e4a4895d2196100c4ac822d1d373a6c8ce5689a53a25629ccd39913d64e4ab43c94912a2039490356858d723342b41c5c11fc55a063b1876f1f6159fe3bb8783259b4b344ae54c5849e09bc94c556592ba3ebc878825726f158fe4ae895b269e58faa73c94b29ce5592ab3d567298a251ab3ec0731f5d59ee6d79008acf313ec9d25677a61230ac8959142aceb14ac23285e0ace74b5c3bb91bcacdf59bc7da5671980a1714603566fa12e59b62e085e6acd7230c46092a321b257dab34c96502ae4d32b33d18b27a9599690f937b26ea3ff4921869b128d598e16a835d273d4ab67cb92ad245559063909640acc3252491489df24a9597e8dd964cacbb36bc8278dab251d596e6f691252091596666986b519a1595e9468fab1f3e4f52b2acf692765594ea4a8b84aca33cac79693e6ac9f252422c84f5270159360899394a4d311dc934564b84ea390ab24d21b1c85591eb0195929eef3ddc9c75645a116192ab21d0b12725590617c895aac77194c32c963aa4d312049349496ac7f093c94c563d8fd24de2b1dc965268e2542b1cc6530cb22544b1bc35912c958d6216894eac670bdc16d8334ac634e3478691eaac5f0bec19a54a9a1ba4e3a782cf0529524242b16d13d1296539ca6b87a32719) (ReplayFast.packedGroup 6 0x4d548e157cd828203941d1908b1d763bac81c83a128562534311896304620ab474197ccad1348644a857cd8c46188496e91c31d5239a413f57d1a92a46328e2c94f238a256c393871b2fa225340a387f70fd25f34bd780e50a3e46dc7fb85ab274a481c0a4929b12a2252ca10938f227a43442dd947d1eae4f2abd7c42d2f5d5f3607291c512b61c844ac822d0fee1fa437d8149271a252cabe90072f9947168e294432fa225340a387ed0fea1fdc3f480e504ba0be44a7851f0292252cabe89472d120ec48d785e721a24d042e2895102ae3b2ca5e95e526be5f1490a91b92e2d4d7e118822d12c65efc4ac55e5929a147c9ca91c7206e5792765c951235e0be4b148339240e492476582ff2aa24754bc4568981ca4714a21894f05f22534b4494bd0b560ce41de93a4ad130e3484580e5028e5f441d187e90fee09744a781492afa251c4a58141129a147c17c968912a216ec953918729764d7c4ac872d0e3a54bc925947d0cc25e8a9afc22d006a4d7ab44d57d128e252c4a6851f268a53c490c921308b25a228e2d7d1028e1fb43fa87f70fd2039439591c50e4a25644ad822d04ba5f1415697d3129e253428f9557235e4342aabc94d0b5e147c11680e52aae549c96f85bb0bd25f3c24c919cafa70974116894d01ca25440ab97d3109a49cc8e391af129e16bcbe792df018253ac9aa527381ca25440a49273128e55f44a7527384ba08b40bf92732216589abe9c951045a258c9a28359235e0d0c8f2921b2392396cb1393a7128e117c29385e2afa325343fb87e901ca188c307862112c62544118815706b24d148de83a3075a05244a7957d128e5c5c13782ad063a0f6abe7c27524e6468cabe8946af9b11649ae8946ad135a249c657cb8e422562be4c3bb06795f1e17d92eead1b4e54b469398af8b093c13782acaf870c6484357c185e63eca7cbcf9729c253cabdfc8511299406e80d8962af7b1cac4ac57bba14a492446c939e9dcb3b948fa54b1844e0994a5857b98a5e253abc6c94b271a5e348cb57b7a71a3d44b1857b5a196103c4a45739869e5ce2bd9ccdb263633ec68955b3ab662532b9dd73b07615ec692488e527b15ebe0a4894aa2ab4b5c8aa57ad82ae467a86bc60d21ad532662f9697299150864a587a528415c364ad91f523b2073cb8657ab8b863ec28f1c15523c55ea64a885bb253e3de2af9c1572be6254294fc9511f024a7a7bcd0d91ef25682bd3c1d723555e964818648af43452c2b097a0af47422c1c7864aa9ff116488889490f3e53fa966c7630ed64b32b99d08b2e655e867949390af3f10b44a75157ae4a12744a490cb22ad5e764a593c72bd64a8abcdc951221e269c8c6577792ba0864bbb57998ece2562bcbc15727c15e56bc4979392ca3b24bc8c38b25095e3e32985bb24ba3eb67d6864eaf1b1ea4951578b90d651eabc4c951204652549d1578785f60be49369635ac6a256abc2cff71f524e42bc1d72501ca41eabc0c3c50679567eacf89629ef33de4327577f92ba0784116826126f15c1688682612e095df6b20917eaef75b6c4ac577983aa4de2bbbc95d04ea476abbac951238252669aa9498a37346e4a78577381ae40c2bb8cf9f2189568e92490ad2b460cf2957cf7b1efe253c84d825d255d5dbe18d9298ac2b05c4a5e9615205d529e0b894bd20f64f8450194a69fa75c940b993e09ff730e47f58b931ff62ea45e39301182e30bc875913b1fea4964a02930b1fa6332ca1e90592d5a2e3c5d28bc32272304c615912b22864c246648ce528124cd482b92f9264a41a46078c27265e4ca47eb8cc719c233fc9999062ac975bbc4ac524581b25dac92282192c955db61119376aed7257494c93790446486aa10c42d2719510e8539442a6bf4d7c8ce9007254d40de115823112b2102c4a44e6b879239ac81b81652842059abb4c94f10ce4f9abb3c96521b628549ea5765ad9e3ab48ef510da21a09ac4a5576388fe2542919c94924664dba910d22112b9458e4a7842d22c55d864ae93712c82511277fceff23d53cce7998968aebf4434baed09b04c24e32badcced2ad233aabacd4eb12b15d5e96f8958aeab584c4ac575192b23bccba893aaaea725349ca94772e615d4635696029e4f259446387cd11064f52ba6d74d028e254aba6d74d235e3c9c4ae97512dba5cf44a457519e4e2574b92974d0bb6175c4b1894f2aa25d3e92490a105c225349ca894912b208c4a614f2789f6052c4a5574b84e209b44b3525780de01c492b4e638452398a9f8c6a3128d43169c88f2321ed59f6044967cae4b5c948628948ae870d5c96e52e7a5ce087496e574d828e254cba6895d09f6052c4a5529f918254caba6d1af0bae176c2ee81472e9a4a7c4a9973d12925c944a7974304ba0964128909b12b6253c4a988a70bb6175c094915d129a16ac9f888dd2b395d0e4a783b102960be44a5895b085a5d0c4a6529f92a619cc94f82510762052c4a7909912954a7e4a986732e7a2524b92929f0762052c17d894b2b12194c4a3974b12a14a7e4a9973d12925c94130825d1296256c94f97470ca6254294fc6731292432ca78929f2e42251c4a69395272e3c9c1ef883d21ed5d361d3814712a65cf44a497250bb6174c2eb814b074a04a44a5894f2e9a5d3cba885ab12995d4645492a31292254c45385db0ba6175c8d78ff72212))) (q (ReplayFast.packedGroup 6 0x60fe9849814a9732ed4a5c8bb2afeb256467592792fe95f764ac8ceb2cb25f727ffcb0b1ffe2c22bfaccf92fe960f60ec9632b07741a4c105823a2864ca49848fd7302a608ac1cc23124c248a433a8648a8c74cd482b566d8a3259b29d0c953214a0d64b1c93a128c560de41f856f1f425bbac1acad509022b5a75fceb91d7e4832c19d28506aa3ecac18d329305f3f5cc0f5677b03259dac16c32307764e6a938d55124e14e86245926eb047607cb3d5803b0062c22800d04b252d60a6a5d8953305224ec49a900112ca258c4a788690b6627844a698230a3e124481b93e727c2518c317980b21424e82c15c17f2c3960a64a788692976254c2d989e120f61244c115827a7ce609631785e6b047253c4a692750a3e210c41c945ca4b31ac49d54ffb8d625bbabf0cfd919f65bcc68996eb1a1e604498c8e47303a36bc9498dab2ab559c6858856eaab74a3c89296b2a00327844ae90012976140c4a951698d1e4d0a7bac15712a23dd48b451b5a36a253a8b4cf7322d146d62d791b4a4f749ecaad5723ae4659c4bf0927b1ff55326b3894c8ade749ecb7956adafc25ab2831d6712fc249ecb919062a60b5c8c98255bbace256eaaf3d7232bcd504eb919412aa535f8493d97232a514a56b3897e124f64a5297bd6712fc24bda894d6712fc244a2945d7e1251541c6b9197e12ce249ec8385061afc24182979d7e125e5415ebf09056a61b49ec9864fd5a4f63f52833d72320cd3f6693d8fd8a63b59c4bf0931ca8235c8ca0852fdafc24bf2995d7e12ce24caa8a0d6712fc24502991d27b264544febf09671227d4a5eb389296a6074c0cb389258a0bb59c4981905cb04359c4607581fa4f6331ac0ed7231a915886b108bc49fd73fac5ca581bac422f1ac0cd6711825605eb388c16b02b49ec6645813a4f6332ac08d7231a95603eb918d4cb01b3fac5c9580ba35e0d142f3580999a61afc66857f399f2336c68c97f2b00f46bc1a295ceb00b5964a9555d5abaa4b72c01c4c1161540f68d7903cb00317647fb542b9ee650aabd9d3c323fa3dcc7d85455a1be420293ad275129955264ae89332a913bf677e84bf0c8d59eeb918ce519c233fc68b9331201a59eca2a8d4b2eb65ecabffc35920455ff6b7c877712c54b4e969894ca3ef219c8fb57fbaa9e2522823d04720455fe64ae8da72a0a5bb2bfbcad5132a2b5ab29d653170d5fd666d97f399ea5bb6b9196ecafe308aca019368a6cb3e849b2563da8864434b1e5053a882414ab76cd152dd948de13a9236afdf4944ae98950afdb253c88489dd27cd5fae4e183daa47314fc4a64ff5a1b21adcb014ea78cf23a9a981d62126063fd4b4b8bccac433fac5cd9620aacf49345ce527ba4f62564ab3923912b54c0e5e29302afd314b4bf3c8a70bbd5f9634c9242a5af23a496b92dcafc725743dd8f529fd73facbf0cb4f2e4a2d32ae7c51f21a1556eb919671183e2ef48368c13185644ac8a19309199251546638fd72652412c997906b2ab548e691c95cf128d582e2dd960aafbf387ca82928925265adabeeccf919b6346467a900d2de157e634795f89ca7596c7f2542b9ec63ec2a11d42328560c4c729827eae1f251c293970eafb716ec951864aac4f589c9fd57d9a08a00649785569acb249e43728fb0aad75c8cbea8d1726624ccc67091251bda4124ab59455263633ac689956919b633eabebcd9721be3662b21c94d26b6590abeacce519fa33fc675956919bd5ad672392931b5e5ad2b13d2891c3d4f364a48779279949ce4a6884f0b5e147c84f5705a1365c12800d001129d5a7e34d969eaf9f256c17c9172aaaf0bc417a8fb2afa75b7c94c57c58a623fdaaf2cec91d8641347f2949d20915c8e6a294431a853a6672d8e98a8c7254c1ac963912a2507e30a93e09cd359fc80f53738d624eda9afc94d129e147c4b1884d0b5e5644933886328b9429e4a6894f0a3e5e149334ea7a5364e928e2d3a31e4a17a2be6d7cd12994ea645393a8af9b051c4a7851f2f9a47144b287dd0fda1fd43fb87e901ca05040a4957d128e3a9c4ac90a70e4259044ad825d243e4d7c1569373269e432c4ba8e690bd240849c693d3254e17148d78ffd2e7618c432089512ada47d48d98eeb21b64e4c0c69355214a5f42734c7e9028e1fdc4a781492afa251cb208721214e256c12e921f01ca0ab4741934f02825f348e287dd2976470c7558e6904fe0a14a0f94630bce46bc1d8908b1dd640e2a31d6410e42429c4ad825d01ca0ab49a787ed0fea173c2dd895126aa062c88589632f7e471a9afc94b0fda1fd43fb87e904624d7c4b191c7291e5b4ca3188a911725cdc2e79604a6e7256c0a4957d128e252c28f93730bd240849c693d30c6219048d78ffd21b647d4852818f25ba5c8ca704ea78fd21fdc4a781492afa251c4a580e5045a078c01a93732ebe50849c682ad1d4e590494e5373a00e52ec8ce4ea783c61fa43fb957d128e256c0bf91071d4e4dcc75a91df12961fa422c96fd05f24a729b9c95b05f2487abe6c94f0fee1fa407281492afa251cbe68959045a078c01a894d0c1e18844a8919d242a401c1289421271a0ab44ad8ffd1d6a05fc9b957cd8fd21fdc4a781492afa251c8e287dd214e1c84b20895b04ba487cbe683b12bca258c311894cabcb256c12e80e504620d0c156894d269e183c31089511d97) (q (ReplayFast.packedGroup 6 0x54bc938895120f624dc4b283592d8e5e4cba955c5ab8a256ab63c95312ba140c93894bd20f624dc4b2895106b20d049cf4fef9fde03b28bed17d129d48ee4a9893f2e0d45f64ad895d129a254c28189510a3e16ac8be907b126e0be4938896522e60cec1ac895905fe54bcba9c951273e5f241a09494a5cb401c22f845913c260a44a692e5297a256c1338953128e012cba9896524765b8c9be814b129e147c32c96c727c240bcad895af05f25134248848b12b249d49cb8f9510925174c3190d91f4a60e2ba9d00708be2784c14894f12a20d644a692e5297a256c1338953128e012c28f975303b20be4938833d23ea60ac17f818d272e5254be4d39f204a602ab63c5032bb148ee4a9972530aa40c2972c95112b6254c4a69861129e4b944b2975386b2254c2dc895b04ce251c02592730a3e25648d6822b02fe0bf417991bd24920b649ca97531f6600e4b0e5861ac5249c44a752e592a616cc49a8659205d3b26690895b1d92546c9729860a0fb4c44c1f55b995aa49a456b582ba06e5722c14c149305160b68258fd7252e607ca0c8ce1265a60b2b6ccecf26d55fb686c97ecabb324dcaec55f9a6b657e2c29d8151fae337cc0f8cf919b63464c29584b929e52f4c25960e9fdb510c9e2561f9c3e4feac2ed81d2cbb391c949965cb0a733d4bfc5829b052254c4ae985313c2253c9388963127a5bdc2d5894cb05360a44b2985312a627844a7865924e2258c4989551205d60a64a9985313c2253c9388963305224c432c9551205d54a648d95a0b05327844a99853129e4924c14894d0b5641ec2489274b05327844a99853129e4924c1484910cfa49d2c14ce1d13c260a44a99853129e49c4705907924c63f94a948963127a36a4b2d8c95028a317c0a58c1f26062f2cb4b96212602605c61791452646449c130924908b22c9422f8947200e253428f85ab27c2613432986570caa179c4a88c39235e237c45390eb0762617489d838b05ba0b5cbbf961f26163eccb298b9b24ea484c57798132fb26034246840707f233b4a06905117522b5ca4d905917823fb4b569057171e4be4b6c927b1a3e012cc1595b8aa53254c4f0982930a6253c93889632cb654a44a6584f9fae607c6709858a743612c9f3585392a6614c4ae850313c2052c4a7894d0a3e16ac83d93e1309a24dc49e85e712ca258c8d793a1273d614e4a69853309e60a4130895313c2052c4a7851f0b5643a483d907d205e613424984910a0213bc32c85e712ca46bc1d8923b12c65b1c0f097c928d548ee0a589e1129a253c28f984f12a616ac817984d0bce46bc83d84ef0a021244249907d21d20984b1c923b2d8e4e7ac31d66f251a46bc84583b0ae675ccc1d85853b09e09844a989e105f6253c4a6926d0a3e16ac21193e721d241ec83e8493092213bcc29925f2476258ca4792b8b0c359ec82455e3a4564f5c48295e2a0c3240cad056ef8a3e179ac2fcfaf243608549cd582d99fe6162bbfc0d92efd5e2e296978aa46f0bd44b2955706c64a12c27ce1d309e382cc14907912a6258c49892631fca37b44b291252092449c49e8da904c2325422c8b2513c2117c0a58145183e317c4a78bcb26065a5cb109301302e30bc8a29323129a147c2d59529246e4f843298657309a30e42f390eb235e229c46e88df227645641d8930b302661740f095ab067a60b410a822d043e2bbc7ff8faf2fde50f499a96b120b2415c94596ad20be5b647f58bab1786532489c8fd73032607c615912b30bd61764a785ab0a3e2564c2e840b2ddd48dec2789631c3a382cc14907912a624c49318fe51bda25948929049129a54a44a7851f192a051462f814b183e4c0c5e596972c424c04c0b8c2f228a4c8c893893d1b52098422c8b2513c2117cb92849509261244245850109de2bbc56b941720b25ab47f596c703c248dc91a946b067a3a34b5883bb1ffe0ec494591af20c22e9c8688bab178630e489c90eb2992606489d8fd718564c2cc0f912b3026617e8a19309302a3394670940919fe61649969419252e2e6c82556c7929e16ac28f895930a62144bc596efadde2774b63856eaa53253c4a985ab0a3e278417d93e71fd2497c856952927c2124493a552992a624c44b28145129e147c2d582fb1fd24f9c92f90ad05f2347c17882f52d2e2f2c62f814b183e449c49e8da908b22c9422f89e10ca6609c31b8951114e2c2cb29945d1f9e555cbec8c9512a62e6c93f92b9274633b424684991f422b5c5778cd32a5161764a7926d084616ac4ac840b30a5616e4a392f1208a003c0098966b0b33f6467d96f330af3464c2b57d9afb2251ac2bd00d2dd9613ec27894eb0ab280c9f05837a8e64122b5bcdaf2d6d61362e5984cb09f09844a989e1309e5c9424984910a061404277867d247625644a6851f30a621ac4ee98372211614e28f895924da4f9c7f4841d24be15c49ad856f2dde3e8477c945d12d21a3cc28c7192685613e0a5895313c2253428f85ab27c258e4c26980b0bce23849cf584d8b9e18bcc13984b93ba4e42c24c2e112c5611e98c981cb08b37b499793291fae607c66d8cf51a2a5bacb76907730224124c078e471bca378c6d791a1209e4bb46d5904b25264a5cc0e941920a6610e9968fd49ca7394c9315229a2564c5c61c8c27249a608497c932520d13c764a984ef27c23c749145841a286) (ReplayFast.packedGroup 6 0x5ab45c78bab178244e4c0c8c3115e2490482b92f9174e2ef48349821185a4c5489d930b30262524825929718524c5c8a19309302a59ecc0f8fd726524cbc98e954f186d56d601a95b4ab87570c4a85873843a4b92b50d6a123e961c68959840b0df1d9492353dfa05e278c9ef586d92b63484a9f967ab0d74164b56558f92c620ecac756b7a9da59ea982d3051a1e596c98c8fe5303a4fec93193071c3e5414b5b56f1ade26162c34c95918be60345d4981b2d2e2f048379817185e43ac89d930b3026505c82c96ad171e2e945de906d303230ac895914326126054bea9303280a4c8c675940d29923f5cc0f8ce130b233e49968d192832403494b904b25f2415c99a8b0b161212fc25e97f4ae67347cb3d56b7a5265adc9445463a8c64be27b3cf672755619e4a9861f20f55bc6b78932cacef515cb3d5805adda60147d8505b92a6187c81754ef95aa2b5c04e94eeaea722ecbb34fff9f623d5e45c96d2b0a74c948349821184e4cbc98895bb2612614abe4cd192ff161168349821184e6112735d0b724a539f673e8edb1cd55f8ebf19090a9df2b5456b95132d5e53ba922d5551f865f5ac1cd05730715e4e7619792af37046cbcd584d92ba094caa251cd92a661844a4894f239a25744f4893d12c661344ac894d0c3616ac9f096392bc161364a991cd12ba24dc4b2893d1c1a387483c92631fca596c4b189e91b4e051462f894f0296268464a894d1736186c28f85ab2a5e4f8432d96390cae194c32a8951309a256c69092452446492442497c9273e0d04a85524592c661844a49007128e49141a1818b04524dda922d8611292253c28f8951248a259460f8f571ffd49164b1821d01324b7499c980a9fff317c9818bcb129e5a5cb109301302e30bc8a2932330c225244a895e119d630e4875913b2616604ca068af12a9e505c28f89651ffe4914ba99335174a416ca6496ad1fae3facc0f8ba92ad62f04c0a91392ced3d5e6cb8d992aaa1edc3df8fc3011e3ec499c8f570bcd5d4e4b189512a3653b4ba991e51f5e51e4914c12123814916a0b8fff266a416cb568b8f20be2e1482b92f30a9643b459296b109ae3ebc8848fcd2d91613660f93031796253cb4b96212602605c6179145264661844a4896312a257846758c3921d644ec9859813281a2bc4aa79417129a147c5cd8965200e1c84c26980b0bce4e7c96e92d724920b6c10e82292b2e49d4bca97931ffe432c20483fd2ca651e499a949b301a39bcbec8e770242416c5d492f322925554b568bc125f2417c68f8ba724f5618ec31932cade34a5ca0c51cd992a051462f814b183e4c0c5e5894f2d2e58849809817185e451499189a11bda254cc308af11292036483c91cd12c6382c30f893d126236a4bbf896524c638744ac8ceb224a449cbbb8fe5209225345cd88510a3e16aca979223128e5bc44ad81d905f2012c8d9924523ea3ffcb5796b1031a50f499a92f320b65ab47f5905f17522e945e09139303230ac98a92292276450c985930930266054a0697d530ce16ecae786530a8646bc4539732b0cf5a5c62f8951187253247eb981f1d923384c2c965330734cb497c9863a0025062b78c94f0a3e317c9818bcb2d2e58849809817185e45149918af112925e2cbf68f812d0a150ca9b940b12a230e4c06954f21d62ea4a0b913b17824c2c89c98133032338c6158cfd2256450c984981519be33e468c900d2de233d466d981f1fae53245d28b8f2d5a416482d8b252aba4cd2bf6d7ed129d60a617c83b0a39b254c8e6861b12994736c308949046203644a78953239a24f4bbf933f12b2256cbc5894d0a3e16acc1497eca39b61844a48953046203644a79007129a16ac8e689e927c258e4af0919d237a2564bda95b1a49249d28e6c94f129a16ac28f9861129208c406c977f267e25644ad952f305243144ee945d10924b6c93a5615a63660429f4d05725f160a64a6883f25b64e52972d51912916186a5d986112a64b944b1982908be4fa44ae96f7129e16ac4a653e992a6258c4a3895b0096097c17c894f235a61944ac5861a5ca258c4a9893d12ba60a44ad82f908be251c133804b235a2564c30894ead8f229c868586192a6253442885ab0a3e427a972c14925ca2784c3096c712a6196c81785b3129d5b1e4a99861127e2574c14895b04ce27d4972865b08be251c02589e127c2124c248895b05f25b1ac30d2e53052256c4f09861129e254c32d927127d25854b1491ccb0c3278497289530cb6253cc30895d0a064f842d5894cb0c327844a79271028a052c22f89473052256c13382f92b8a2564972865b00961164803986103b252f4a53833d2e4a124c248848b0a064df4ad8929924ea0f344a6883f10922594c3190d9120660e2972d4bb25c9442e0c5910aa5cb60a4972845f128e256c13382f92b8a25644a9894f30cb253428f927ea4c346bc2f352e582924b92b71c5030b5657628bec959031608948cc52e5929e4b944a989e122fa2574b7185ab12995b8e4a985030ca64f828bed2e53052256c133895308be251c02589e108b2401c8be91ad12b2253428f85ab2a5e427c29b935b0ca64f84b9296e326fa5e3c93085032b615b1e8d6895b03b2228c44f91f5031e4d0a8bed82905f2256a972d2e53052117c4f0894f128e256c4a6851f12ba45f4a5e826712a6140c17c95c512b2))))) (q (q (q (ReplayFast.packedGroup 6 0x253c2d5894928066374115903731be3c7428089592ca220fc7c497ecaca325644a7964b0ade3bdc7d090c52fda277420e868f2ca261444b458f592b6252430e98610b7263d44b1893b129e147c43493e7245f052c0a4922eb1eb256c4a4894f24e263d2b1bc94f0a3e1874c30918f31e625441ac98c725b963d64a4894f0a3e16e4c7a8951129e21a49f3861d30c2463c0a581490bd24f7c917939f126a58dac7ac94930c263ce0a598caa7bf253c49d886927be18bc9f358f1a16e469c84858efad0a54aac76d18b27ad4d7611a935cb1d725449aa8faf2392570c2f358cda39263348e054d3a00e01dca6958e9a16e4ed2c73ce732381577e4a487792bbd56964b194470ef256949f958e5a5b64e52777d32f1fce30e494b924d1ddd3c2e6d4895d12ca394c8938f0aaf035e0472158e3ab9e2532c70c5ef27c151be17b946eb1bf500c81b9254aac31704ab058dda80640dc9c058dbac724ce2c6cc1cf24ed471628c91c4b1af2524a2c83fb24a963568d192e4b187630c4a458d3b03a344cc68cdaf2c2a391aba3c94921965d1ac67cffd1fed633609285e6b1971834953553baa762542c64d5c912b5631e4a6822b206e4b4c4ac5211a4222542c62d07b2e9a48ba96ac94912c6187c4a6851f25aa432c8ce58b392b653b4690983b185a44ac987930b281a309c99791432b7660fcc1797d52d6e338468b941526124a5cc5958c3a6de275c8e750afae7e42bc7d858c1806a404ac5fc94d0c36149c20192d2b17b58e4a96541f8ca6507ac5dd319282a3f92969c94d109e4b4ac5cd3d91daa4b72c5bcfe5209962d6c2c8e52afc3531c8264f0b92b25f549998ceb19c259ec67c8f0b1a325fd2a8cd519129142ce29890b2aa532474a94585fb0be257278bd6592d0a3c5c7d85079a14a58e49e84e539ca641e298dd31b20f15796af29078a4c7498c83c504da09a41e2ab1d5632fc16286a2090751c8e36bcc50955aadbf088cb6f58b3aac64c62b7cd6f912b162c65e0981ab15f2e3c7f55743843a5d0ab5dd6bb12c55fce6719143265233f4c1f982f2666337cbf958ada8f24e7a804d441201162ae432886b216162a6a938fe926b53f66b1c93dea5cf25249738962b0c714842148ff6a5e74bccc318fd8b14f542c9f658a5ab6a256aa7ecad515ae5abca7e58a3a4964e8ac50cdab287e4a4ac4fd44303b245eabcdc951011e5e6a764c0a90711402e2d5900aade73f64b794ff59fea1ab486c4fc19f82259a729ce5312c96066198939eab8b0ffc20589472b8a2562a09cce519c233fc67c8d19293a4cccc0b904928263f0cc025817a93a3eccc489048b02b4d6c4ac58139faa5102a00c559114941ce16e8958aa0325348589500ab23258c41e9590a01341d48048daf260e50fec23943f20e5511ea239400b0234c647f05553aaa63f0c86f580fad86256aacbc9590e42565ac0fd5ad288955567d795552d6d56d6ada8946a0df46bc92488e5273d4bfe0839022a63f391cc2396fbadf65042838d071263d419e83392fea823504497f5009a0ce4022c0ed411201141ce839981cac435884837581bb03641ba980d62126014be6c0d93009fd73fac5d5505f9fd62ea2c06d80d1751415e82b905ea5e74bcc97c5321a642607a83bd077301d41d683a98109fbb3f74c094fdb9fb66052837d06f302d4c069809816a0db41b4c0c5139a2726062b73d6e7129d3b0e7618ec8b0ff61fc4a45761a4425d82b65d6cb129957ce31295f29e3b3c744a4568dad1a2532bd0c55b2f415bfeb7f895cadab5b544a4515584624552938c61d24e139f67548e7ca5af46bc96b57ebafd6421a94fcf7b253d6276b9280eab13752f408a589985f621b2c4bd10d0f595866b0c894ca7bf4f7c4a9577faefe2572aead5d512c54ebe9d78964af6346bcbd854b180f252c2a34c0fd28d140d68d79034b12b25248789518a60b309c5d29880a943515ca5053319b2e5b7c6cc56d58efa5b52c10ccfd2faa33b2835d06b304161fec3f85fb272d4c6e689931b3022345c998980f224a37b498254f9916e53e2af7d4731f6a57bc8245309a662603a985d30b30255286a2c94a0a9734a5ca5c904a9faf450c7eb930b2612607cc0998153127338466d8ce319fe33e4c2bccf530ad5b8e31396e2b123546cb3d588f8c224a9ac3fd25513ca473a829cfe11a2a5baeb75905330fd496e6cb8d990f921f0c4b4583595aa2b5cc1a84771f613bbe9f4904aa4834904777925ab0f361e4c09553b813254eaaafc51f2abd623603c9354abd31004256500db0a64cce999900d2bd2345ab5bc95b1a425adac45c95d0f821c748485805a8ea6012c44d4432121621e7fe91f4b0bb5bac94a985caa27544c7d8988595aa122456b5883acf63ad46825881977a60ea98ccfd92de633ec68a8d0f2dd64c64c3fd811303a5ad2c3ecfa710ca341c690967aada301ac03c96d0b08b2f2c4a793253089516623d9458b0f7146cb4155d792c61dacaeb582d98be52e4994982cb0f344ec98555efabde59eac1cd335307161ce6f69048ae3b5c744ae4e8992923a24c395877a8864f02c3ac8510eee240298ec94925be53448ce822726a95f2e85b895ca2ab25748aa82352f964f02834d0571fae4be4c0f96f1a0963384b78585db022414cc2e52b5a2ae4ad2b56d23114024f5a82cd6212602605cc06943d20b2) (q (ReplayFast.packedGroup 6 0x51c6c7a895d01b20984a3893791cf6187c4a79551235e542483d952d129a147c9489394a8e355448d794711cf6187c4ae98f5280608b48e3895910a22532aa8d551129e16ac4a65551929a63d44ae80d92aa239ec30f907b04c2253c88989652eee61348d193792a5a147c9489394aa5b432c24f919caaa3253caa885ab129955464ae98f5045a088ca0194711cf6187c06c905b21e6444c4a889652aa20e944a682fb12b2253c30f948f10a2147c17c907928ba256ca968f9d26b2486aaa8c95d12ca63d41168959129e036488e90f1129a254430f88510a3e4d649ca5471929e51c473d837931ea257406c826104624de48ed955106520ec2aa8d8f512ba0364aa892490462187c938961b219649d2a38c94f029639eca38893b11c247348f7894ca8e3253c73d9471235e0d0c1b898e30b562532c71d8f512ba03644a7814b046239ec30f98e312a2098482d91130cb62594bbb984d31aa4d54ae25471b1ea25744a794711cf53f667ec905aa8e308c4a3885ab129951c682d8fd9ac720e2273dce7b1fb15716c3093390bc939ee30d894c9fb3258c4a795511fb263d44ae823101b261549f089650cb658e4329984d12a239ec9a291e530c24ce4ae24e7bb1ea25744b1823104c20364b1c865925ba39ec4b24fd9b1ea257406c826112c608c49bc8fd906523f64c7a895d07565b727eccfd90cf619f4c7a895d12c608c406c894f28e24924bbf8959129a4b6c93a54719fb219ecc7a895d12c608c4a388965126a47344a6894f2ca24fcaa38c94f029663d44ae89630462098406c920f12a2638c8d7947107613f667ec861b12993f664a7895d31ea0364130896304623f64aa890f3222625444b293451cf75ddcc26834331a960ae4b1902f2c7246f2b0dd3892c3646727ecd8f512c608c44a792711fb216ac4a64fd992c63f648de54658f4a4d82846c8a9120140c61ff8039128d57168d789a50bc963d64a698f51292571449e85030292402c4a74f1d85f63c744a755c5929263d4c30814b02922684ae2894f0a06187481883b105f6253478ec51f0b5663bc2f45031aca22532ae2d8f5129218742818149129e0e8c1d289a102966184ad2894d2702147c2d595c50bd24f8431793a0b1eb63d44a653afb19616ecb76d74d0bd563be9f0862f27cd57be8d789a50bbd6156c2a907aaf2f196cbcb525195de25249978fe718724a5c9289463a8c6412aaf1c96528b6578abead47320925f546708cf91a324cccaf798ef2dd95dbebb793aeaa730ffc205894712b200e480a58f5b1ea257413089490c3a61840a5894f23de147c2d5953905f240c478e896311ba4234ae29394a11b63d44ae8261129261844a796512a7240c478e8963126225940a591ef0c3a5fa446e82f90762076428f85e90b5605249d0925f0c5e4f84b92908d07820ed4ad990249e3b2524c7a9539206225741309861129e594417c83b12116076428f814b028a1874ab085ab23de052447092711e3a4d8ca32833d30564fcc73d98dd04565c944ac908d2cca3adc1dd8e8720720e7ca13942924ea514cc4d8f89107e393ca2e8fa7206540c64ae826130c2253cb2882f9076207642d5851f02921874917911320624e844b291012b8a0eecad8833caa732574a9c893b126a25944a49861129e147c0a598cb12a2258c1ac861d2ca2631c96e553982962524c30861d2ac2253c2d5851f029263d44ae8261245e40c49f393a105f6218c8fb9539289a56bcae293d11f3e15baa26c14b1292618430e9561129e16ac28f922f27ce218ca9c895d02924e447fe93a1206263d413082fb12ba56bc0ec88992b8a5134b5058f592b6253cc7a94bd0a3e4e844a498612ca22f2c68f895d04c236a430e8aef1c3a05dc0a5814531e648bc92f8c95183e47bc2f48c5f18724c0c31d96970aee15c4317940516164c049f09323287a30bcb9284f30a0213bc8758b25227661ac98593df1e3a258c70597e9126222a446f953712ca394c5c798af224e2f0489c8c2b2256450cc1f8ce5281258dc0f0946b246a09bca4d8e8d2cf65fbcc17933530c65322a4dd49b129158de4ac8ceb24f2495278ec94f0a3e252430e88e11e3a49c49f953df929261844a7851f0c3a052c2f498f5297a256c9d0922f02ee25749ef893512c658dc4b25255a6024174a029323185e43ac89d930b281a50f4c3598af178244e4615912b228660fc6728cfd26662e3c68f895b15de252466f8cf91a324c24b76981d19ea36bc66d8e47305e58549948d13265e515c613983530764cd493fcbbd30c74fa45d35651a35e26948f758f592b663d4b28894f0a3e16ac9d0896312ba09844a4861d30c2052c0a485df0bd246bcc3183b1245e18bc49893e112ca5c9493f89592b520eeca35527f929e49fc4a453a1a742253ac31c149192a051462f894930c263d44ad9651129e147cc798c390296307c5e59697260230bc875913b261618744b197e90b565fb47c09537260650149918fcf0bbe22a42f48e0b1a3e36a44ae8e1d05f64264aab926d27ce618c5928423245e18bc31d85712fb224c446f93e11616414492089651ca613bcc35905727d2449cc578ba71782532489c982f185644ac8a1983f19ca5024b3d949ba93652841fc9254aca325744a4894f24e2252430e894f30c2147c8c785ab029605242ef8f1d27b20e244708fd89e3b) (ReplayFast.packedGroup 6 0x5e229d6c95b129e16ac0a38e7b12962524b9e93e10c6e11648cb525792c624c44b285ab2066447449e89ff24ae4eb44ac81e122ee01bc03994ad128d45de927985f128e020ca5653ada00e489c9d68946a4af09844a5825904a2401cbaf972509e6495c4a481e1052a01f44ac94c322ed40ce84c894ea4af5c9427992571d9e2522908c9511ef6150c9085429ae0a0944ba39274ab475c940729035a71e18dc9f04e9d9d3a252a847d485129e423c87bd7ed1efe43da726d39b132e4a62a7bd4f712c553164ae81d92989613e9969327309d3b3e4ae90f12c913a7674e894b1d9e5e3275ecdab251f413c9478ded25f65acab47c44f2d1d5cc62059730a49f25740f0985f030a087c9275237874a48da940c29125013a7622d978c9d9f113ca54d4a912954af64b191c72e075c0c95e50bdb1ea252c4a485ab220960e6a0b986b20be2f0489c8c2b2256450cc1f8b8f174a2ef4c1d8c27265e4ca4c178ce1260230bc875913b26164c0c8a2932319ca5024c1098592aba60e2786cf0d12993bfe8c08eff12d152a695194a89e1b3c3428f894e9e1b051c786903729a62524c7a894b09e60d144a785ab27c258e485083889dff3bfc2cd4f0d828e3c342d5894e9e1b3c34a6993949e1b3c3492483452c724e7c1c4885121793c36a69894931ea252c27993e10b56253a7a7c25d1fe1473e7ca8ff727225e147c392b6a95b2524c7a894b09e652b4212845707fe57d48f591cf1e9e3d7c78655cdab9a487ab7dd61528824024c238da9260e5414b7d533790d653d2ae8c23125654b56ac583fd2c05534e30d894c9d5f3adc75783b0aa0f252c9e3950725455476b9293889d7f147c4a654a3929613cc24d87690ee6528a83ccf8d27654c7e7b49368aff3344cb0a90772ff2343ca71931ea67b4cf44ae57c5af8a253a9bec94b1e8e3d2c2279604aa6f54dc4a650eda1da2532917c42508ae47aac67c5b708121c8c2108fbab0cf5fdc99a582199ca6082bffd7ff12a1573676995cd06715bdea2d90b723b548ee2dd895102ae40a27b6cf591f623db4b024f599eb23d949b750bba54642ec7ac936ea0b7253445390ad24cd5d16ba291c0a773170c9dc4e7b929e39ec2d5894caee72594729924530b143a6a21872b066939ee73d894f21d2187c49e98f52ee6416c91d90ff2dee26840a5894d0a3e619c17d83ab319e4f9c7f4982724be48bc45390ad1f6a401c95c937d21964674a23948d20f23afca8e5867929e253428f90e91cf624f482d865b0c3e48ec4b290f331ea5dcc87f96f71342052cc3391af29a6609c2f385c50c5e4e849c88ffd26fa4b54b1c83432a763afcc7552d59ffa256c30f98f5129a46bca69894f2ca224f4bb989a102965ff44ac92d52ba2075c4a3933726f60f847678e9d1d7a393493a90352b4649241a98fd11f4e0cf4a14830720654b564a6893d0c3e213496a9447238d619e4a7894d0a3e39ec874893d30ce141c30f923b12ca43cc4a898f52ee6416c87f96f713420ec4a27961931ca636c832988d128e4b7c92495bd108e5fb4884895b2962075c9aa9337067a53440ca83b307764ec48d158db844e25f410d935531b5639673d894f028a43a430f923b127a5bdc87f90f320b6619c28389a10762586470e944f2a3a382c729908b129a147c5cd98f512a2553c32a865b18722c9457897730296307c5e58c9512b21ddc42892872a5e6394a47948d296a49d483c89472fda3ff48658ef126b201d44ad937d21e24e0c72f8e951b4e46cc9b681dd03a2392493b8103170a4094c348efd24b554764a68e7b21d224f4c7a861f2ee6416c4a790f32dee5474865927524922144a928fd8ac33513c845894f129a147c4a8893d31ea187cbb981451342052c4269619219654748d889592da24c728d8c94f129a147c49e98f50c3e5dcc3bb92872ffa523ca46894711524364b7394b52fda01d48d891f726fa61ec2e08efd0c8e4fdc7838433285a4fe2a8ec65b12a263d4b1c988d0452087474c951ca1d3253c87485ab129943a673d90e90c1a43ca874c95121d2052c73d894d0c36488c49f89e9239a3c72911d8f5129a186c4a790e90756258c73d923b12ca0d64aea8959273e4924911894700ea49d4865851f213e4b7410e82fb319e0e94bb9907b205e60ac27d8ff3241960aec7a91e531b7468c9c150e9929e39ec4a6861b0b5648ec4b290e921e743cc32989e927c148ee49b9112a1d3258cc7a8951129e25342d5851f0c3626840a58e7b06b243a4b92977327c25e5c91d91cd31b543a64b1895106b263d44a7894d0b56147c30d89a1029639ec874893f13d247349f0979731b759442f4915923ca636a874c94d0c3616ac28f896312a20d64af089592a5e444c874902f0cb65e4cc1598cd0682602ca38d495204963364b1895106b2456496e91e5043a3a649c1582b929a16ac30d902f0cb6258c28f90cb24ea4924837982b273e02b4c66521192a243644609210b11b4674c469388adf3500c118822d2df15dfe178838b076139ee4a78e7b12ba63d406c977f12b251c4c72c61f129a147c2d5885131c951c673d9471129e24ec8e6976f31e6147c4a6576fb1ea257406c82612efe253cbb7965112995dbe4a889591262253cbb7894d12a2187c28f85ab10a24d649ca576f92ba088c4b290f1243645641c6976ea8e351c44a785ab1299))) (q (ReplayFast.packedGroup 6 0x63d44a58949028e509c4a7562592ba1ddcb12987522fe5122c8bc96306b2479499c5915a97a1894c88894eb22742948215911929a102c93a590fa03a4dc2baed10d2eb956fe8d795beb21b4ffc2f45901a00e6402967c94d259e25a49cb8ef509594ade9c89785256d642ea619394b21325244ae823103b23a6a8e7cff72f0a473c7c5959c9d2f4e548e793969d4b25244b18851235e177c2f3900727fe5a947528e972b7e43549ce893d214a17dc4ae904331d55dc69d1977123a55ebe99f97af12b551c6a388950adc34e549cb8f952dc13d064ae871f114a3d049e15907a6a2256abbcc95d045a5de2c82d8610bbd63364b1948531994076118823520393cce79d8f32b2075ac47d755bfa88e56fa99dd33b24cd64069ae8946b1775414c5d58ff8af2500a73dc1491cf55bb6b7685e8b1fb5c9c9e058fb8c2261842f558f9b0c2623ac7bd861129161464848646b0c72e148768b869eff3dfc7c29536a9373dec7c09536a46b338477e5637af6a00d49a1501da03a25629efc51f12993c4e22a8f12a1e74c748795427ac36509a889d11312a5570698e95c0ad4b125c4a49447200e5a92b50c953253619ba81fd08b207d62a6c54894ca75f4c749d74f139e8e3c4abcdd79b129d63c6c78895cab071f54ac15217a42e2522c19d83312c95b96b72895cb05760ac4b154f7846253da821d04312c956963be95a4b1bf08c4c6f520fa41e258ac6ec23131b9444eb0d9112a83f507c4a954f9a9f2258aae0d61b2b813a26a23878a9fa7196c7e950c3a1862572726ce4d12b9402e8058952a95b4c74a5650bda17a254aa96d7252a596156c2a8952a16721ac8594e8f9d1e3a22b7ad4472de939ee73d8952a5b3258c11a92d8aacf417cab398aeab5f5964b429736a89b5c942799206b18f4294ae1581392b233acb2c9812ab635c94a2384a12339393eb7c919cafbf437ca555403929a16bc28f9266b0c31164c30894ab06333e4c185447a88e500c4ae53fba0923f949fd97df24c549fe89593171872309c926927f30754d769ae8948ad6b3f84a208d15287e41dc83a96b4aec325743bb9760a60b415c9828eeeb13725349bf89d527454bfe4a8835d25fd5ede7b597b6a3d3252431691e8adcb08acb725427a63a44127efc9490c323f7a96dc4592ac15976a209075287e5972ae2c8bf0ece5a6a7d6cfad0c9563564a88c392a9e50649459000b1c7477c4a3525da1160e3c329925d09864f82a8fd29f2a3d477e89891dea3df147c4a65887a3d6465cc43561b8b562532bd3d7a712b53e768549110b09b0eecaa85509829239ea8a0d55d228155468d783b0b1e726941d8576f929610b4a60c95d12961e94a604f7792960becb1a82f912b61e847bb58cd927a2572906c95d04de094494c5225929263d49124ff3a35e240486a88b911760dec1a18fb112a23f2c972582b91721d9c9e84f1d81364ed28e6c94b23024e32911d789023251e29d7d08b071e497426193aeb06360c4c2b4eb79d6e3acc8ed54e5a9ca2592ac1c7bb0fb6560ab9ad735129d62464ad8d2131215e9686c97a4a7f3170c7f1542d934a307aa66cb0b299a2c22783d85720914fdea219368a63b186c4a6585799c6336c67e9856ada3396c97251b183163f6603f93769dfb33ec67c975b19b539264ae894b0f4a1c8421692c09d2b45244ad522192ba1e8c91051ddae4a4772998d12726622592bcdc52b2f35397e4a593d30f464eb28d1c9050c9552c612e94b0a7634434a58c9ab076148864ae876d2441623649f89371ca5512e4b1821d28954ee64ae80e525664a6475b90f0af830bf4be052ab8c362532789cf1325564ee2bcdc94b129e1194212979b2ce950a631d9390a7734a8c9dc58d3a092341cc695035a00e1164ba058dba6b23ebac72c38d07b5528eaae969720d13a7670e8e52b12b09641289894ac6b0be4b1a562b92ba0cf41dd8e4ca1f3253c4a5852b084a3f8cbcdd3910c7647aa908c52b1fc5410e1379042b19f2464489864aab470bec1d85671871a5cf612a83b0a75b252c7d8879f2c0957ae45495eaac335c9407293e0a4af256467596852e11518ea1e986b20be2f0489c8b8f174a2ef4c1d8c2d22564c5c61b8c29252e553ca31506998be50f4c35905f31622f0489c8c31171e2e945de983b185a4c5489d930b20ba45149918c27262e450cc1f8ce5281260844a88c392a9e532499a9068a90b253c28f8963028e253c4ad85ab1cf6252c216908f290a20f44d289ff1fee4e8492b9619288607844ac93ad2e7a59c4b9295a327c2633c3d086ff0cae18dcba891970ece4442b38c963126225942d59033223a59c4ba39210ace325644b1883d1ef624c44b289ff0ade59c47d089512f364d9cc4a90f90d2658aab9ec9592e7a3a74a51840b1ff558664ad8963134a253c0a38e7b1296495c2d593a1085a423c41e8f7b290a27fcb0c910d31ca636c4a4973d2069636e88685ab045a568cc6d942912a1636e32996712a5a4f82c72c9632c320964886895b134a253c0a38e7b129624c44b285ab206644749d0842d1fee423c41e8f7b290a24f44ff8959275a568c767979b31564e8abcdc9512f364d6480b856eac33258c4a785ab12b64e840a38e7b129610b47fb9033211e3deca42883d134a24c44b2893d13fe0ec49d68e4d07820ed4b4c95b33156048c81151778232) (q (ReplayFast.packedGroup 6 0x147c8bd910d05f20504c0385bb254e198c1d884cb2c893b1691b96e3129208d40a4894b1d8e5c9460f8b9b16465574a1e986b20be2f2c97c8c2f26062bc40548ad5266a415c5d28bc3227230ac98a9313129e33ac7628ec11f9e38744a689511872522c1ae965322561714867914f27d24c3c76c8ee3292a4c949868cd13076502c613932f262256ec7ee8fdb19be33e40a09220aed3257439087a522f548866f1894f129a147c5e5823112ba541411a8ceb12b2369c5cd8c1f288e317cb4b904b252e50649909857244237b48249769297a0cec86082fb075658d44ad939f28f65cd2bb4c94d0a3e54bc84c8623067a38349cf94431fca46bc8bd904d0bc2115426598cf2fc548864a7823512b208c44ae894d288e24cc2d7884f203a622c849922126fe1eec3e2840907fa5cdcb0197689d8f307c5cd96e312920524591821d0452252caae943d30d6417c5e592f9185e253c91b823112ba541411a8ceb12b2369c5788ec71d8a3b0470e894d288e050462f9697178244e4615931522765844c3b9927263a188c3078c97274a38344a88c3926160d74aa7965322564cd4834914327d24c14c1f904b2652608494b982f283248d49968d192de6345483b92ff22f61e943cf87a312b63484b0a8e471b5e5e6c49998f108aa170cac091af30315e6e706894f2d2e252c5e5955d1646307c6f6949d28f24fec9cf9847235e343ca20979b29da640c94a52ff9d8e3b1476094432c821cac6f6949d28f2412419e8fe506064132c93c94f129a147c4ae8ec71d8a3f3ca97992708d6115485b92ff300e4344c1984d522f662b4a2196410e563b5476d833ca5ff257422a846b216e3b1c7628fcf12a24bfc1ae85c50bce602cc5684d530673fdc7c59108b15b2574929892f315961dea5e961b2749584660f8b9b2dc625240a48b2312965574a1e986b20be2f2c97c8c2f2606050462f9145129e5a5c5e0913918564c5489d930d129a147c11a8ceb12b208c44ae8af1246e3b1c7628fcf1c3a511c27684f913ce13ec64b93a5261652f4a06961108d6115426784c3216e3fdc847939122120bec69085710aee219c7c5927919c651e467e933330ee573ca9798330bcd61de7608ec7293a37b462f895d2a0a369c60f86230c1e171c706906320923f948268303319e61dc19e561198be307c5cd96e312920524591894b2aba50f4c35905f17964be4617894f2d2e2f0489c8c2b262a44ec985923704622574a82823512b2369c5788ec51d8238744a699270c46183c706895118720d74aa7965322564cd4834914327d24c14c1f904b2b76608494b982f283248d49968d192de6345483b96112b0246bc16a939eac2325441ae823112ba541411a8ceb12b2369c7e794470b8a170481296111dc6378c6688fd5288250fc83a9307252636bc6d593fb2d6637b4a0a8933109e40748fb8fe5114a4f0448f904cb24f253428f85e9254e60cca9756e3929a618431096e30462637481b9725244a4e94a5e894f0a3e4a9c2f493973067171497f56e392ba25343109861246e511c4a7851f2dc65c9405995df26de25641129833311e2542c19c94d0a3e18841ae9029b0c2623c2f499052bde4724aea88a924d15b8e28f862130c23b1476085e9320a17142dd96e312a24e941ae94bd20de5e22863c69d115a4d4a91bd23712ca0d54863894f2052252416a9832a053253428f98610c4249ccaf795d512b148de8638fcf129a0df4311923730c255844a797e90b5e147c8fb945cb06748dc863823512b249cc4a75237828e25247638ec51d8248dcc1990c7046a256411889650292252c80e821d0452511c0a083551d8e3b047e7908b071a3ebc7e19029226e649c8735137a26e2542814c21d045225941c68faf1f86422c863823512b208c44ae8939028240a40a4894b203a511c1aa8fcf1dbe4fac77099272e4a13ec9d2894d297a253c28f9928b24f257449c8ee12e4a13ecc9393a49dc32574848922121bd40a64b28355205216ec99c8ee112a20e349aa523792ca0d549cf83a31d8e3b147609832a18f431c0a392369cf752f4847894ca46f253c91b851f129948de91b82f912b60bec4b28ec71d8a51e418183551f9e63e44a48e7b129658d4b9a91b7066e510cb6391bd2bc208c44ac895d0d1e5192b63c6132d8d48de4b28ec712a2055c91b50c792ca253c7638ec528f20d54760894d028e46ec8639925071246f487396c9235e0d0c31195cf301e179c2e29094a18f3b044b28ec71d8a51e40a38355324a4a14b64908b071e431c1d1939eb01f46bcc03990531d62522863c94f324a3b047638ec528f245948dd8303129a52f41aa8fcf0c46649cc9485c528e25e24a9790c712b25fb4c07592992a2253431183551d823f3c7f185e730c241bc453894927465684a85822926aa45c2c93c94d0c46253c8dd94bd2b9e16ec83788a71fc639ec9d190d9256e252c26495f6b24b3b047638ec528f205a48b2584fa60250f4c35933520ae3fac5e0913918624a2c5d38bbd307630b498a913b261641748a2932320964a5c6149317228660fc672940930424c14c279923a516412c94b94192252493461c58a192ba449c6d498a0b2434924907554592ba039411889652d4e5512c8fce8d1d2201bca8c50cfa29e433c8e0591d84ba4de2c8dd46912b163d64a7894931ea252c0bc9426b233) (ReplayFast.packedGroup 6 0x64b28eed1dd32593926a848e48a1f3542487c4eefb25e3bba928d92f24a14956c979254a1ff43fcc9656ffadfe64b2838d92f20e14fa6c9793e8a0af64bc82b586bb25e61aa82cd92f20b161a6c979868a79b4f34c96570fae1e64b2b05d60b32595f6ebed992caf3f5e7cc965421aa125082bced5092f395c8ec9797229f2f3e5cc9654ffa9fe64b2bc6d5092f195bf6a8496fca0c764bc8315721ae4264b2b9bd73732595ca6a849728a2c7458cc965711ae2264b2b30d661325958c6a849630ac9f593cc9656d7adae64b2b3ad675325959aeb35992caabb5574c9654e7aa12539ab16d5092c59585eb0b992cac0b5424b0255fdabfa64b29c6d5092719550eaa1992cb3275574c9654fbaa1253eaac2d5092b095626ac4992caafb5424abe54d7aa12535aa5bd4b732595386a70992ca8fb51f4c9654dda9ba64b294ad92f25294bdec9792f6a25364bc894528bb25e4a2a97ed92f25f94caec97932aa27f64bc89f52c3aa124b0a9a0d34132594aa6954992ca5835424960529da53a64b2965d2cb32594a8e951992ca407480cc9651a5aa1246928b3d1673259426684c992ca3234644c96515ba2b664b28b7d16f3259465ea849196a30754248c15185a30a64b28c3d509230d4656a849194a3034604c96513daa1244f289ad1353259446688c992cb32343fcc96511baa12446a888d1113259663e20f992cb31b106cc96598b8f5264b29e9d50927a5437686e992ca78f54249e3598989f264b2cc3c7a132596616216992ca15342a4c9659838f4664b2cc0c79f325965fe3d2992cb2fb109cc96597b884a64b2cbcc4f1325965de275992cb2eb1354c96597388d664b2cb8c4ed325965be4f3992cb2db13d4c96596b89f664b2cb4c4d33259659e267992cb2cb1344c96596389e664b2cb0c9df3259657e22a992cb2bb1194c96589daa1262729fad50927e9656e25a992cb2b312bcc965957898a64b2caac4c93259654e266992cb2a3131cc96594f899664b2ca6c4c33259652e25b992ca57b12c4c9651ebaa1247aa9c7d509271d5d7ea84938ca1c7438cc965701a6125972b1dd29b2c764e92c7ad6cf26d140a609691bcacf364b4b929678a46718449195919a88e59fc96e5031aa1255f2809d01d202564d6c9a992cabeb64b44a78869085a3fdab77d3a50152051c8e085c52ddd5c1e7b990bea57f542495f992ca4e323bcbaad1a72ea96296c968ffd085a6292a13d1272fae2572a3bd83b20d62f34b4b904aac9325744a4991f2c9158deaf89636af6f5424bdb936ea20b147cbc45949b25a618498e894d3292253cb0d851f2ca244148b1895b28ee566cb499394a8ef64b44a6894f0a3e586c98e986109e64414a3b8959284e458c4ad81d70d164a6cca492712e0e57d49c0936f128e40c48be99190bd217c4b1c902912a14416c969949129e49c4b83894d2f0e4c74882986109e60cd4a2198f52702102c4ac95ad22e65c02c7ad92d129e509c279931d2c361a2c94d994924e22534c3096510a3e051c2f49639267202bc1c45707929e5c1ca239949129a6184b28927127b15c1ec969949129a5e1c98e910530c213cc3c1877d12b22574ad6970731ea253cbaf90d2b293253cc96896332921df44ae986109e6509cbaf98f521a565264b19949325a54244a683ff128e102c4ac931d220a5e1c4b19703257a22a4a47986109e6253cb0d851f291a60ccbf68ffd2f4e443484d94cf2e516526c96931d220a2534bc39703129e586c93a5703ae0664b2ca3c8e927b14416c9694bd02ee4412a60d50929822572ca2c95d31ea4cfaca1c5cf0c9563d607298f4b28357bcb9593fcb27f25449aa90ceae8b5144a27865312a24d54ba2914eb27b64b44a4877d2be940468088958a9831c94a60593bb0c247a2babd92d2e324e248e1970f2ead4f0ec96895d216e46449e187a50f3e256c8d39350b2730d14b6e8f0cb26f64b47a58f4d226964d64ae8933232164ce7c89342b2630d141c4592faa122c8ac96d50912955fcec0692f9178244e46188c2d262a44ec985905d228a4c8ca058c27262e4944bf9592bb0f63ed2c07d1a125195cb692490a12e594a0e941894cb0e75274c39592582062e12bb1d4972ec5624ec17989320915196a23877d23394fb60b093ecb253253485695b2adb3254cb0d902ea907258ca41894c9da33b44b6c4edfa63a586c8dc50e7806a4e1286bd0d712a13b6e72392931b5e3af276acf8d1fe954260a4950912a5591eb23894eb15b3a8c9f557e78c4614a4bf34fe9929e146c7f457a5af4a3ed2c0cd00730c24e9ac41d4e331063ebac2ed125293a4134bec985d1fc950062a99400a1132524844986108fa4eb2bcdd4bd237654ba97fc72d0e3a4612c93c51f129d5826c3085bb2c115846c308621231d5f4e4ae82212fa55f2e747894925ca3ebca23901d04623f0cbe593c09d8f0b844a68ec712b151ee1ff86212729488631099049dc722e4918522fa45e252aa45d0a506b24f42a13d42712a55b7e4ae92b32dbe3932955d2ab0d153f3e89c906d179a5a5c5de4e639cc64672760d64121d159162dd86630c953b165d28ba7173a49349f44ec79292618431095dea04f4ce42dd9026a46f170cac056e3adc625240a4894b046a2564118895d246e511c4a78ec72e4a3b14b2294432c821cac0ba8ed2ac8b2534307976912b6)))) (q (q (ReplayFast.packedGroup 6 0x49244a7961b23de4aac4a682db2d46171432d931d2c721964bca56a3a2c65bfc4a682e112b24924ca48949129e4c748f7961b272a100c4a390cb05b60b54955865b2d4645e4b1c86592f265e24bcb8fb31cee0df4737919b22920394724895aa2c757044a756ff929e5bfcae08950adff65244a4894f263a47bcb0d92ab0cb65bfc8b18e99235e0d041a1980b0b8a17cc812953b31d639b432c96c89d33253cb0d92ab0cb665244a48f0d263a5a8cccf8389273e08c411a821d04522564bb0910d076205e4329944f1d324d548e493830bd2432ccba8e96a2c75bfcca48949263a667c8b183352886445c4ad979f295646bca28838904624b02a55c94f2c363c3498e91ef222e256c9d092ab0c5e179a88bc94f1e1a4c74ccf91632dfe47bcb0d92ab2c5245cc4ae89592ce65114a2885df0bce65d43179390a8a344344a7931d333e458c19a944306765bfcca489492c364aac32d91af07120ec41149450a2c75bfc786894f263a47bcb0d92ab22c6256c88b81d703b225644ae96732956657c2e185e8a957075c4ac81d9064a510ca5b8ee12955445eca48949129e4c74ccf91ef22c65bfcb0d92ab0cb60cfc88b91af068657bcc05995d0b8a17cc4a3953b31d6513c9a798bca22f5bfcca48949129e4c74ccf961b2556196c1c49447046208a480e9371221a0ec4a28c653289e5144c9f911712995bfe4a7961b2c724aaa88bc2db222e65244a48389273e511c11882352e0653a4b7f894728de256ac73d8e722e14596a3c9164afcb251c29997e4a0a73f548294e67a1ba4f1a9b9d18b26e557b631891eaa3af5c94cb591d7267d5b464a88e8d2da1550eb9693d8aa472534b0d996b263a548caa1865b02da4f82a91d96b30c2252449e89372c3647bc84c97972a46259498e8fcd05b657b433c961302824e7c4ac90a506b254bcab7916d0a863e94a2e55edb0c265ac4a4893d126e586c84c90f32f2d550ecb5997330c22524caf893f127a24dc6d3961b23de4264bcb952312ca4c74aa19165222a492417094792bda0ce493a89592f263abc74090df06ae0dcc9ff81791cce395c1408fef3139550e7868c1f173665acc308949127a24dcb0d90992f2e4934c06954330d62e3c5d28bc3303630bc70e8e0d311a2594caf99732fae2bc4cae900726064c74bec99a518be664cae7969721e6194c7e785bb228a4904b098c2b17962564675931528c64c14a97913b22864ca42a1930d1fba3f6cc1999a1281a6084caa895b0c9e5e3c8b5858d31525e8c9268af112922f2ca3191432a8661ac920930526523f6c1d8817925ce098ca778faf22524d649908c3719c24bdcc2c59a5ac3605048795523a63a601a911c965250a0dbc8b2579792ca4c744a883592f2e5784bc989592a5e488c1a094713015488e4b2895106b25e4ca25939f25ba492416d947904525e240908faf071a3abc84055dfabbe5084be789589e1b3c34b0d894e9e1b253c98e894d028e147c78659a1b30a43dab85c5430a962544b8591229e1b0d14786895d334224dc49e996b27c243cc32d963924464e7a786cf0d2a462532786cf0d334a196c4a6823129a6253cb0d86592c72194cc989223a4922544bc982db244548fe31b938eb34b6694b0d894eb34b253ca698f0d2c322534cd2923f028e5b649f0996b0a3e0bec786823129a6225cba79939321624c44ac896503c25e0291fc1471e1a08c4c989249068a48fccd294d32c322534b6c93e1332223bccb194cb05c25d3c99f854d12b6592c43296c4b34b534c7869619129a08c4cd2851f1fee40ccc85909b334f4a744ac59a5b2723c34a69894d2c32147cba759a385f621a44ad825d21860ed41d8590b929a2144c8559a192ba65ac0a396a3129d667ea5e817720f55d56ca592bd29ba5d52a61c94d32922524b0d92752f06530accec965210e409cbd1599b92b20ff4359964ab25f25648c2920307fa4ecac40cba5310264baa42d2a31e26397aba6d74d0bae52144a781472d456666a2197cd2565665eba685d7290a253c0a396a29ff3654c7fc5995916e22e4b9b55f3b2964af495195f3117225928d1d94b234545dea2393bead47254cb0d907aa90b253cba685d7028e254cb0d985512ca4f8432d948512c625342ed91af0ca625441ac906f2d465e4c8bb96baa90b051c46e88df11c2175cba685dd0bb646bc4a9893d126225744b2894f2c365d74093812927c2426493a894d22b2194ca42895103b23bfc7fe998532f64a74b9891f5128e25644a4974703165ed44cb949927093bfe8f58637272164b6a10895aaa7b54f42ef57f3b2f6251ac37c95d32da3d2cc3756f1b05e5bc2c97d92f2fe54506c97914132594bfe97f992cb09f64bcc275923b25e648aa84d5091dfe64b2bb4d76932593b16c978ec4b0bb64bcc2e5089aa124222917d509245d3b86770992ca60b64bc98255afab5e64b292ed25d32594b6e96d992c9f3b3e74c9653afa75e64b2a26d44d3259560ea849582b10f5424c4351cdaa12473293fd92f24fd3ddea848f76b1ab64bcc6a576faa125dbab47d68f325940ce819992cac6b58d4c96537daa124df272fd5091cbd3c4e789992ca9535424a545035a06a64b2a31d92f28c5541ea849506a75b54249d64f6daa123db285dd0bb3259528ec9794a3325960e6c96992f307141a6c979068a99b5334c965787af0e) (q (ReplayFast.packedGroup 6 0x586cb9690ff127a65244a497950a3e632c4ad96110bde254476f85c50cb665acccf8fe905f646bc2e7916b24325a8c2e186311dfe397c7fe87632e0662fca4593d12eea3d8cc4491caa3a7253498e894f2c365cb487f893d32922524b0897950cb63fa417d889510c6405c7da96a31f3e52348e99047235e5cf48f09464b0ff657487c58cb929e253428f893d32d64c74b0d998528424e8474b85cf2d463ca48a59770b17f253498e894f2e5a24f4ca489492f2a147cb0885ef12a2171432d996b333e3fa417d97032916408ca85818d2d4662fc8d785cf2e7a5dd41318fd8ac235cb449e99491292253498e996b333e3fa417d894f2c364e8ca9798e3288e5c0ab96d96b129a4c747f4894f2c36258c786851f2e5a2524763994930c2584444b8937284217a44ad95df02ee4f84c65987f0be25ddac65c9631d8e25944a88359273d5cb64a7996b2e5a25344b18f0d0a3e3fa417d961b2d4624dcc659796ae5b258c4a7894d0a3e65ac98e8fe905f6586cb96985521e65e5ab96c96330c2401c4a7894d0a3e65ac98e961b02ee5cb44ad99851d2e432cb5186792a465864c7b919cae5b25344b18177200e253c28f996b263a3fa417d961b2d46225c33c95232c3263dcb9693629fd3253cb0d8fe922c63c7c4ae996b3002256c889893d126e258c17c926d129a63bcbcb98cb2a4605dc87958ef9e3e2574889893d12c6253cb0d996b127e253498e926d1fd22524c3085e92bbe05dcc775777a6de511cae45113a2265a8c4b15113929e4c748b18f1f12ba65ac93699491292586c83d91132b12251c76f96a32eee401cb73946582f25192bbbc94f2c363c7c4ae931d24da4f9cbca8fe90c5e17a2936c51f12996006c00894e9e3f458c8d7894f2c3656244a3931d1e3e65ac9368963127a6524bca89492f063b7cbbb895b30036614c009420aeef652417c95c12e7a485c4a8526da4da254478f9163235e5ddcb51893d126e4d144b2526da63a253c78f9163235e3fa4b0d97772d4624f449b894d24da147ccc2909b12b625944a69787076208c492e80e525ba0ed49754f1f9e3e5dde4a498611fd24c744a7961b129a49b428f93e70bd23ca44a6851f2c3639c44ac857928a53c7e78f894ca227229cb518962b04f44341d84f1f929e49b4738894f2c364c7428f926d330a256c8b18f1f304e24ec45396a32f064cfca2396e6b04f3c7c4a7926d2136586c98e982712b2644428f896304625a8c49a896522260394bbb92d2a2273fa44a7851f12c6458c8d78f1f2d4624d44b2934512a2586c98e926d213666144ad82f924bb0ec492e92a69e3f253c28f926d2136586c98e982712b2644467593a31e3e56244a3972b330a256c6d481d905f239349a7911312c608c48eb92b330aa4f843299796a227253cb0d851f27ce49b4cc2895b05f2458c8d794b10af25a5ccc98c5f21363ff4ac4894703b246cca7e8ed71c3a2bc45cd8d211fd2307c98e8bcb1152229c82d933121b254dc4a8968524323254b918e531262444a76bce0b1c1a405647096a2b04f253c936998512b6586c28f93e722c656244a392491f12466441f90d89ce366144ad909b05f24a728ccc95902fe00d40ea822d2331458e7f4894f2c3656244a3931d129a4d04936902112923ff4cc2900712b6458c4ac817f2b6a00d49b68e71304e25740ea822d202a441c7668ed71f66426c7725827929e2534936998512b6586cac4894722c63fa498e851f2042659c9a0894926a2258c49e98272555458e4a7894d24da66144ad8fe9263a4084cb3851f0bce4d044a4961b2a5e458c4ae95312d460be44ae8937127a2534b0d95232f2e05dcc705531aa62258a8b1c94d24da3fa44a7931d204266144ad99670a3e179cb0d9341129256244a381d922c6258c76f82f921365ff449e8e4d269e63bc90c90d6affb5ff4b7c994520f5458e4a7894d263a586c28f952f263a253c4a6926d1fd24084cb3998512b6076428f85e71ffa4d044a4961b2b12251c17c909b22c646cc99e893d126e573cbcb533d8462256c0ec85c5267a4acc9cd8fd32c3261549a785ef12ca2544a9d835931d564760ec991ca0034fa48004fe9929a253c936998512b6586c28f93e71ffa3c344b1974d2b12251c98e8fe90af242b4913909b04c6257449e97fd32365372913d7870a3e3c344b1974d2c365e9c4ac99111292489ca98c93d2ff9489e9ca97872f4e2564bda8f0d12c6489c4d2895b2e9a25740ec8e4f23ea46cc7268931031e0ec44b293a907820ed490d95312b855376ca48949129e586c95489471e1a5ff44ac803532d64c74aec896512c657044a897950cb6667c03e9985314a256cbdc80fb317e4f9ca2394dd0c5e4e14c71935523aa5d249424e4fb2922524bc18e4ead834024b609066a9af65eca6b5795ac3665ac955563992c6230c3b193d0b1c7492480858bf92c6471c17c9702aa5b0974bbc58dd828e253c4a986532c36254c98e902eb1ef08c4c7b98dcad47253c8b199491292475c4ad961b2d4666147fb886b2f0a4264cb5895d04625c9498e894d1d2e432ca9696cf1d36401c0f0918f12b25c3ca988951242e5c6475791dca5a7252498e92d3317e432cc7156a3929e147c4a65163929e3afc4a791632c364262b7fc0992dfd5cf6a27973cadff4d548f082292217098c88550e7846a439a8b1d1632dfe) (ReplayFast.packedGroup 6 0x3fa460f8bcb2b4626ac32994a30c5e526cc1985e6ae0b253c4a6851f2c36618477f5261a3fe3fa4b518e1d1c16225c4b189311ca63b7cc6695d91b5225744a7933f12b64984b8298652ef5498660f8bcb1736253cb0d894d0a3e5e147f4886b2a6e24c44b2931d1d2e432c9c8912715e2498446e90a729464674803863f0bd149864a7894d2042401c8ce54b1929e586c4a698cd0a3e4c748ff8e9721963b7caec895d235e59449a085e7200e46744a7961b0a3e4e4498e862f2c3147feaec895d2d46258c4988965224e3fa470e8e0b112e394c76f894f129a633428f8c1f1b524c745cd82fb2c362f2ccbd99850b1a39c484d895b176a25640ec933f23fe6194726961929fa2bc490d955d2d62613c62f94b10c6a498276fcfe92d46387444b894f129a633428f8c1f2bb236a44ae931d17360becb0d8bcb288e08b4118899712b2258c705955d250e6194498894715e225949318e531dbe449c7f28ea5192a3cb4cc2858d12b62ed4a6296af2d62613c62f94b1235e59442f399670c6a4f82796cc1f17962e6c4ae955d287a61ac82f92f9185e449c1168959129a253c118896310a249d42048af1250e251c28f952f19d6265ca238ded260636a417d93911e5a473c8d785e7273a520c2e285f7214a4adc862895118723f3499b92af2a9e43acb1f976b266a4c4c9aa96b120ae4c8c9458ba5264a2f0c836983b1856309c895932f261e56ec988930b305e3f6ca068ec32ca652549f69868a39f257410c894f0462258c1168959250e251c4a6851f2a5e21444cb944705f644748f091cf0bce4e742fb974112a1473e17d895d223a253c4a6851f12b2473ca974ea592c624c44b2894f2c36253498e9287128e633428f952f10a261947f495d912ba0bec752978527223c8c83d91af20b64474b44507b929e253428f895d05f6179c9ce94830bee4adc8628951266e58fc90c4ea582ee258c4988965129e586cc66894d263a214493a851f2a5e61947f488972bb2257417d99852136256c0ec910106720f341dd8ea52b455a8e4a7894d0a3e57644ae931d1fd20becb0d96a312c641ecb6c92ab02ee52449d19949288e56fca59948d256e1634b9d99570282422c3245949929a4c744a7851f2c3657644ae96a312c63fa417d907b2db205dca4893a324ea4aacbc19949267e5ebc4ad9771315646bc4a897572d9e47747579354a0f75a8c4b1894d263a57644ae894f2c365e0cca4851f1fd20bec83d81770cee524493a93a321965a94a2394f7045a56fca59948d0bfa256495b8951250e5cec4a3944f242d5a964ae9783129e4cfcbd7895b218a5234b528efea0f75a8cca4894d263a57644ae894f2c365e0cc66851f20f65be499f895b330a3a5c865894f129a147c9d08963233a401cc62955eadf3196cb518963129e2534c66851f2bb2257498e8fe905f6586ca2394f72df208b4a59948d214a234c8d7895927464a1c95b85fd128e3ff4cc29967213625444ad85e903b25cf42e291f526aa0634c5358cdabb225744a6931d1fd20bec4a7961b1e1a258c0a398cd3292637485e902f12a25e0c90681e103b24a444ac895b250e21944a3807d2986647ca7b82952d1a63cca279746b23f647ca8c9895289e63caa61c94f263a088ca61520d92ba483412c822326f1483632d9949263a483432c8964a41b25444ae920d2c923b3cc6394f6b19b3c344b195d912ba253498e8fe905f6253cb0d8897319a24c40ec825d12ca63cca0f833d2492493c2909287295a4e544ac8e4d2d165ce416e83c1076a5d14b0c524f929e3fa417d8f0d12c657644ae894d319a0974498896531e607640a3931d2c36493ca5389491c9a0f0490d95c30ca64f8428f93aea94f493c4a395d912ba3c344a698cd03b23fa417d8897283e0cf49248339129e258c12e893112ca63cc1c68147263a586ccb193e1294e62b4039851f24ea61840938eff1ffa5cc2ae1ce4d076a570ac56c96512ba486c7d798ad2735493e4a395d912ba3c344a698cd1fd20bec4b1825d129e24c44b298f3071a3a341a780890316493cbb6895930ca2522a0fcfe905f63c344b195d912ba2534c66825d129e63cc498896503b20eec726939b1292507c10f986512b1507e7f482fb2bb22574786894d319a0974c79814712c6253c0ec893112ca0eec72689492c364404b92941f295a251c9cd944707660ef41c5838d263a433ca34986512b1433e4a890cf30c25262aecd31d129e586ccb595d92e5a4c744a7961b21fe051c4b2972d127a65244a4894f2f2a253498e961b32d63fa428f98cb22b6179c2f48947235e3e2ccaf8edf2b82256ccc2997f247e4e82ae0d96b129a4c744a7961b2e5a43fc7f482fb127a57044a897950caa195cb519007333e6524b08916b24325194b81948d27a24e5495b94491de265d48c08f39277d632e4a7894d0a3e4c74b0d972d12ca24f4bca865b32d63fa42e298cb12b661fc4a396110bde25448e98fcd1f163e1c81691d5317f5e4ca4a51d3929a4c744a7961b2e5a24f4ca489492f2a147cc65895b32d661fc4a396110bde25447928edf0b8a196c8e998bf2042401c7279445205b254449e994912924c74bff902d2a625bd4c7191d4a88b401c4a6931d129e586cb9690ff128e5844cb5893d333e3fa417d99292a165e140c68ffd32ea4daca328ecd288962fe4a6931d129e))) (q (ReplayFast.packedGroup 6 0x30ac98a913b261663ec7428e1d10c63f946f6963f2c9e3cc41188da6ac7f051c4b193d9288e66144ad997b128e3ff44ae98f72dba088484d962903b25c94cb396ed129259848fa81692c7e623c0c6976312a2542c8a94f3192ca63ec4b1964f25b24d44675940d1e6163ee7d28a011f6a5b84ab099550c9d3cc64b2950518be3a147d18fa7247a341c79886630cd2503c93c8c3919c644ac67e91431a2e60fc9848cdf19f2634a742cfb52dc25584caa8646b1a73e147d3947331a543f62a49180ab9715542a785591d2d48f64b2923d14264f52bc1d24d2f05664642889590aaa153c2ac99911ce23a5acc8c84d10a225644238f950aaa153c2ac924912ba426495b8ffd32f666144a3895b03ae05fc19e93db1dd26644a3495cb2daa01f4c5256d5929265b4b6a55cb90a22564426997b128e51a4924998512b6075c19e8ffd02fe4f6c7749007314a61844a458a590a22564cbd8947330a256c0bf8035314a572c87e5991a49221342aa895d3322153c84c885112b2211c7ca92b7330a256c0eb833d1ffa65ec4a3817f27b63a1419a8111021e5e9c13198fb11ba177cabd90d112a163ee924884d0aaa2574cc8854f213221444ac88471f2a4adccc2895b03ae0cf47fe997b128e05fc9ed8e85066a044408797a7221a63ec29d8541254e401cc309967129200d480890fd26da511c7258e4126e24efc4b38f391f7a4602c7dc8470a9e15547ca895d33224adc924884d213221444ac998512b6075c19e8ffd32f6251c0bf93db1d0a0cd4088810f2f4e098c12a910d0ab22544abd85df1152238cb2780352022536475090f502ea47849049119095a3fe49e9557b90a225644a3817f200e61844a4803529b243f49b6938301aa392cabd57319ffa6614b98895ab32f16ecccb98faac172524b0591af02825822c5ad32d316958264a4960930c263e44548fdf25465ca48f59635129e0ec42c4908b2bed3b5e1c79080ae0b51cca635811b09e412297bd20326d14e1e8039861270d551e4a684032a8d47168e2894caad74504b794e3fa00e606471f919ca60f41d4a1f9306a643608468b91251bda44fca0c9321246a338468990772ad64bd497b9810ab47251c03f818b26d96196803919caae3025cab854759b32365c139827b12ba54144b25427a84e51d44b25855a7a64434c43561984aa4dd2a5cd68529725062bc1d55912a1524661c85f9186d447e6f68e5328e60f3cbf056a3a64a51daaf5d9732bd54fcebd183b0a003506492090009fd34fa482556e992c620d4b7456c18b864eb2790cc5f179654dccc9933527d2253cb4b904b252e506499692951faa4bc4b428fb51e424422983d3072d815766295995d0bbd63364a7894d319a57646d4895d1fd20bec9f996a304b252c488f949103c22564b878b9b129e586c4a6851f2f0a3fa4435931d1d2e25642058af12ade2544a9792b713b21024a2190cb2722088c12c8e8b00fe48648ce8c952e4a5e0cb0c829330aa365cc3291af0c5e179ac32cfe9129e3874434961b27223f64c3286572be2394cba88e0b11de3832a48c94f2c362534c66851f1fd20becaec895d27e65a8c12c94b12f0a447c43595371c3a21a49c88223183e36a498e8b9b17964de495997252c323254c2a8965224e5244ad197051356194c57894a30c5e394c76b85e6a923253c4a6851f272246bc31785e6a23f253cb0d894d319a147c7f482fb2bb225749f996a304b252c49c8931d1d2e088c6d48b9b12b6076499f92b32e4a5e0cb0c8c9530aa225c4b28e1d224e447c4a3916707fe46bc76b8af130ca394a88fc95b0446253428f807f0316447c8d7862f0bcd52c67fe997b330a251c4ad81d923654fce4a7894d319a147caec895d263a586c4a49225320a61848d785e923fe39c44ac91e93222258c92498f727e547fe9c88edf8c7647aab51c94f129a633428f95d912ba4c747f482fb2c365a8c44b8edf23fe05dc072867f2f5e4cfcbc28e9712b6432c43594b112c624c4a488965214e56cc898895126aa40d40ab910f0b8a17a2a58c86b21962574072894d0a3e0becad689592e1e2764205956f27fe65044a8975d2b463adc90c51ff9dbe3fa4b518897129e253428f95d912ba4c7417d961b192a47fca588ffd32f66614738909b128e256c4ac81d9267e475ca9791f51fa65864c2a818d12ca39348d7933d301539367268fe905f6568cb1583b52e8952c664a91ff1dbe3fa4b51894f129a147caec895d263a0becb0d8e97219652c499f895b10d660949f099632ca242144a896cf26aa5c647579002a10b429c92488ed27e559464a69651200e4672c12c94f2c36253428f931d272247fcc12862f30156096b5198250cea253c7f495d91dbe586c4a6851f272242148868637271d421650189652262196c80195a3210a0ed432996d0b04b19d4b8254b1992a253caec895d263a586cb92961930aa52c4b828af0a96357644ae894f2c36253428f9391263a58648ff94b10c5e602aa58d5d912ba2594893894f2c36253498e9619319a147c9c88fe92d46387444b8da9173652c4c328e531dae6092a58c94d129e586cb92851f2722443431b938ea3ff3fa4b518e1d112e63344a7894d0a3e57646d4895d263a2e6cb0d89631c1624c44b28e53224e47fc9c894b124c25c94b0c970515e261948868637271d61964a7961b2722) (q (ReplayFast.packedGroup 6 0x3bdca7c8f9f12ca3c549034ef7929e16bcafa983328ba3ff4cbd91f726f6251c96d8ebb2e564862b5ed95532ce65d4a7d4effb1ee258c8f99447244a471c45493d10532253c28f822d253a2524a5a986132da22fc77f9484ae2b48d4c2b97152cf53cee4a885bb1f5a55dab30d8cd12a540deca593bca44b253cc7b89630a3e3cde423883d109a21444ac929124923cdc91253638a3e55842e097d3ae9a17aa79bc2fb25de39c48845225907a211c42889591ce25cd2c7bd1f3045608c4c7b922512b22524b92996112a63cdc424883f2fa6253c28f95cb2dda5e6c85593a5253643642dd85c12aa625449ad8903258d5f4e4a782fb109e20fc424924912a65c94ae5979b21564e94be993632536256c432928c9e6f3cdc1188949129e48944a9822b23e663dcb9290372cbe4e9428f814726823e2c85599612dda16ec4a88157288e598417d97d3253665e493a93990b52161c77a8f3b0c924a8c8c28f552d7a4d0abe9c94f2116658428f96ed0c8263ec1d8973b2fe344349e34f37a3e663dc118894932c2253c28f96ed31f63cdc845863d2b2658d4b9d4f37846225244a7922512a608ac4ac91f331ee5c9481b965f028e4d049d290ab32c2147cb7685bb12a2055c4b2929b32f265dca239661279a554c2bc8f371f223d547fa97f12c96510c4ad825d2fa6595c9cc4f37a6864ecc79b8ef72c05554eac997c7b2ae192279dcef51ed63d947b493d52fe23eac79d91850c9147ce311862123e53c5685c937f0c4640dc4b14ed7a00e61848ce53fd8a3e177c9a093fcaff75fec4a6542ba97a586c8554e5d8ff21facbaf4e659cca39748a4575bab5a25344ac96873232407aa06c9492dfe08c407291c2a70f12248659386a8135024a06975b19c5527e95191eaab2b254c0729206b07325948938e53173660e2bfdd72b2196572c9cb50dfb2e6657c86f9681277d5a6e463969ab06b65ec4a3895b03b20a449a794b126a9544ea8998352ff62542b4fd69f2b295166a2c949f23015746ae8895cacdf075c977500bb30a52a2bb7d93d30fe25744f8851f2afa251cbb7944711c61d8c3b795eb25a2256ccc294a8aedf27c4c3f851f1f3a25949df993d2ede510cabe8947201625744288959108e59bc4698f6320424b4495f99732222437c7fe99852c6a50ac7e58f751dae46ac4ad966b04c657ac10d98ea9f3b4efc4ae87bb1f3a177c2f493d311523c54923566fb0fe4efc924900b109a64f4bb794432afa251c28f8847107a27c4cc8895d10a225644b297ad2cde22a4be38ffd330a58d48d5895b04c6554c1d39080af8f60ccbe39734acdf147c872935112b666148ae966eb27b25744f889490efa64f4b274ed792ca053c76b593db0fe25744a4877d13e264f4ada986111524f4c7fc936eab6b15842ad895d13e256d4bd0593d8ac2156c4a489f12b6a4d02c3fd00b12ba21444ac89f1221a65fcc3f895b327a075c17c894723563ff40a397a192921df44f8851f30c2593cbd085e8b0ff21344ae997f12b60be4805924910a225640eb92ef221a27c441e81470a3e61fc4a395eb23564d44a238ffd29695dbe9b894472afa5dbc4a395eb12b557c6af893f0a11f253ccc2908eae631894c82567d9bda531aaf5c85131c5662ecc595eab14b47242f34ea195e2613aa74d4e9128d489698e8231244a63da8f6cb87170a618c8f6582984aa60a287dd98532fe4e3a774c231274d3b564ac93431daa4da2c07cde51bc62454440980eb28f511cca355b5908e20f4ada9108a5774a6c95d8f96ab6b213442889592b9649247fe997b330a251c4ad81d702fe56d44a48ee921f63a84a349099314a5e9c07d8255272e59f4b9858a5a7b63b7419e4ee980724e5aadad97b128e66144ad8ffd10a2256403e95b501fa05fc42681d72492426419e93db1dd26292c80d15b320217a27cad2a721b2166ccaa95f6ab9766444b185550a9e1564ae588491f123e549a08f0d028e254a7cac94912c62564b098345204265744a3935112b6661474b55cba492153ccc895cb1f2a258cc7d98cd12a64e7c1ac8951028e63e27cad99112c6572c7ca92ed1c1a2e6c2aa854f0ab249244a48af1179663349808c9720ba5b849ec959b2dba4b64b66939f045225746d38ceb2aba0d64a1e8951186e61ac926853b0a8242c482f9463178244e461890eb26264c3c991930b281a633464b895317964adccbd998d330a663c4ad8d2124b651742dd955d25da3e947d38e1d22d60504ad08d071f5e317cb58866320b2394ab70d8cd12a60d04c0596e11fa2601c4a8815706b251c2c7dd1af068a4d02ae5c9651f2a4bb4cc88e0d12c62e6c2aa854f0ab22f2cc66930112a6325c82e95cb31f646bc1a2918f285a602c1a0834326824b44803996732aa65cc61794912dc25e0caba894915e22c2ca1390eb28c650f4989930f30d64c8c9858b8f174a2ef4c1d8c27265e4c44c1f8ce528125174a488f252682413417d91f71f4e37b470e8d071fca412497290d112a14b965788949330a34844ad997b128e553c99a93e92b7660bcb3d8da731ee039484d81d925d64d3c97258fbab966614690895b32f6251ccc7998d3322258cc6689531f2a4bb45e5930120ba325c82689651c1a2e6c2aa854f0ab249249ec97bb288e051c0a08c1f18be30bccc990d928ba4514a1e82fb264661ac82f8bc12272) (ReplayFast.packedGroup 6 0xf0c880946b12b62564cc2915d23d2102cb65944cabc7258c497996d2bae4eb2a90d56131ee258cb30894f291a25249a095512116147c8f998610bd2170c45497e70282548449790b71f2d54868f9948d12924b6c4a798f712c66184bf394731ff237b47058e1d209a3f9482493411152147c2f485c3284e5584b309551211663e461c814118be307cc668c971b52495494c945b2a42578c50b93d4aa4359840a095611ff2253c28f922523e6462c19c94bd1e2a5484a815255929e5a5ccc98bcb136207644ac8ceb12b666148ae95371f6a5a1492a5913acc20504ab0948d1ff2253c28f944731ee4894c66896323e608b44ac991330c24d0496d840b2fce17a445495512cbe170c8459207274a259494d95f3142e24bcb6f944303b24da44ad998522ba3ed435892a31ccd5b7e4b283392dbe599aaf9d29b12c64f44a7c95f329e5644e1168ceb12b2553cb308223288e63dc91298cd192e523460f8bcb129e5a5c9808c2f2606050462f91452646664ca1e986b2ac23fe46f68e1d1c16258c8f98af1266a415c7f58bc1227230ac98a927f2276450c985983f281260849999913240e4e944b2904d253643547f288a711525544998908b277243c47e1981d305e48d468c98d1305653e495194f2b1a333ac4ac892f301e36a48249857300a5a14ca594f2b03b664ca1e986b2a9e2bc499a8c5f2d2e307c9948b9b26094ee6845896321aa22a44538fcb1d223aec78b97ab1a0a337c9e88d1719f224bcc078d131b524ee4824907703b2607468f98d0b227511cc7b92252cc2633464b948d183e2f2c4a79697260230bc981814118be45149919993287a61ac82b8feb178244e4615931522764c2ca04927f228660fc11689592ac23fe46f6851f1c3a382c4b191f32c9a05a4aee935917363f2ca3a9305265260bcc8991af114e22a4aa8915921163aec4b2904d1a0a3f94bd593d1125e603c6d493b920920764b9957ab91725eaccca5913a1aa644c9ce59878c764f1aaeec22d2bb9456ea5e90a6aac30be44ad96612c6a0bec8db9593319a55848ad85bb0c762544cc389652b2a2524c30944d232d661ea2398f7244a5984c668c972ac2317ca468c1f1796253cb4b9301185e456c2dd8c3921d644ec9859993287a61ac7fc82f105ea25448f698af178244e4615912b228660fcc109303228a4c8ca048b8f2c6a0becac9862f0c7618f42e182f91a3e256c28f90990b5216b48db8ded1c3a382c4b191f321aa229c45485cf2e6a55d4a139197278e53e4cb7998721ba36a4a89980919be44ccaca891712922bbc5cd9335174a4fa4a6496f1209660bcb2d9297246a5c6ca0c8d192c3e4cb498492892de63f547f08d1526325baca5095c519d944cec048bcb129e5a5ccc9943d30d662bc5e09139185630e468f895b288e41347938fe5209244cc4a4925532ee33b4c6b9646a2674c0c5e5894f2d2e4c046179145264630e4875913b261650248959143307e60849999993288e08b4675999b20c6591ccbb8af0a2b7511cc7b9661319a325c62f948d183e4c0c5e5894f2d2e4c0461791452646664ca1e986b1ff258d417d95930ae60be468f895b236e0bd46f6851f1c3a382c4b191f30bce456c7f188a711526184caf978322665cd44a48af1284e62bc5c797d9045a088c5e0924112b233ac89c93e92d0a30ac5d3940b262a49fc5de913b228660ec985983f184e6084999958f2aea53e44978da9253e41347f290492faa418cc1794ef26524bf494b8fe6a53f63dca2391f329f263344b1959512324a7aac7d44731ee5984c668c9718be523460f894f2d2e664ca1e986b1ff20bd44b191f30a3e179c4539783171e456cb1a91332fb249045e598af178244e4615927f228660fc9808c2f262a44ec9858fe330c225241168ceb2606451499182fb2e6a2564b42940b27d22e9c17c8d1f12b642642d485ad236e564c70e8e0b12ca56544a88c37253e563ca6486610c6e60bc78587f921f555860a09660a91b051cb304ff9acc2051cb3098f712c63bdc7fc8141291a253c2d7851f23e64344b6398f92aa22524845822d2ac225647c0956ea91b5984c7b8963291a24b44b28ef71ff20504cc9943d30d62f2c4a796972602147c2d795f51a42317c7058e1d24c63f9477f9225319a325c8f989511872410c8d7974d114e554488e8c1f21162e6c93a93a3185e558482f8fa121d63e0c7c0949b1782334c89d8b8f22724c2c5d28c2b299244acc179143307e608491a8d192612449c4a4822d01ca5776878935912b1449ea1e986b1736417c5e09139185644ac8a1983f246a336c980905d280a4c8c61790eb22764c2ca0491271b525774a29895919da08b44d8821f30be615c67a8aef2ba65ac468a92953141410ec7b8963291a24b44b2966112a2055c4a7922523e6511c9ce90a5208656d44a4814726813fe64a785af0a3e4262b78cc5f18722f2c4a7974d183e2e6ca6496f0ab6b63dca2391f3244a4e74852851f0432088cc75548d9dee253c2d7851f2132523277bc94f04ba426c4ad96bd90d246d2a46d8f723e6511c91291c7291e253c2d7851f2cc255440a0908b291a5586ba6894f0b5e147cc19945d23ee55842e096bc9dff253c2d7851f2cc2511cc7b9225319a258c8f9893905320a7c15091c7291e4f44ba688a9213255440a0908b2cd63bfc4a88959279a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325caa78af1303a3d247a690dd1e8a509cc018fcb32965fc44a396ff028e307c4a78bcb330a5a5c9e396ab200e606474782291f5e5ac44a68b9b309e050462f50e7a1ce2522a33cfcb129a60e4bf88946accf5edc7e5894d2cce60e485d5667af6e2e6c4a698cd192e25245788f4d1e8a509c4ae8da7028e307cb3394672cf240aca5e894f1796147c8db99a110d6526c41e933b2945599ecc2894ea8cf253c7a28f491e9a402a85dd7f1128d60e64a498cd01ca48649d2894f297a188c8dc512fb29644babdbd94b225e253ac0ed81d129d64eec9d8948ab733d147a49604ac176064ac3c12d23c95fc67a48f4d21ba652ccbe506792926184b02597db2fa65749e3581db29660729cbd991272d6076cc28bcb1a3e515c7a48f4d21ba60744ae8da720ce307c9c793c732c265ac4a4954f30062bc499a943d30d6415c87b8feb25f230bc64b895326063d347a294270282317cb4b914517824c8c89c8c2b262a44ec9859409177a60ec6139317228660fcb3d982f26524c764a68b9b260943de5cd8ba4a0cf63340a38952a25f66147a48f4d21ba3d14897900ab03b66147a48f4d21ba4e3c9e39725200e6184cae8949128e253428f9661233a432c01a895919d6586c4a98c97028e050468f94571796600ca1e986b12922e6c82f92f915e2553c99a9057174a2f0c89c8c31183e30ac98a894d2d2e49fc987930b260a4c44c1f98211a2e4c2482e931326465024999998522ba3d347a2942718be6074c1792352cf6344c6d49615331265c472390671b624a4cc238d0f2de633d49968cdb3246334c668968525e2411435786bb21ee591c2d4886b24f20f747da561b929a147cb0d931d1f7544becb093c6b26b1cacc9a4f5d9ebe3d7489757d38b765f4c95350d38eea1dac86992a32fe156664ac82f92b3157b6af685e8a17f3d147a191110bc93dd6cb98f75217e561c8885907aeaa4c648d290fb320e251a98cd4472cfe4f62ab2d95532ea3e94a7d5211b2ba484282cd6b120b14d969999062aba76184c3d99850a3e102c7f1915d2c96170c7da95d30d624372cc5cf830a3660caaeed74d183d3a4e32093d29f774e5cae59274a60f654c32451878792430a878c65f230145b65d28bc2a44b2f0489c5913a14a235c96e547b929a149ca3d5561acc225249e68783291b407c9bc4f6f9ede47aa7fcc2fb2b255986c7b9661319a325c705896323e638744a78bcb0a3e3fe4a468c1f26065584cc99697287a4c04c358c2f0282317c8a293233226254461b924d21a2559c2dd92a731f25b1c8758b8f235e22a45e0995f12922bc489d9139284e08b411194ef266a4c2c615895919d649fc762940922865324c1f982f244a422caa8973b04ba0a644ad8d1f1b524574b8a90b12a2e394a912d44731ee4894b3098cd192e050462f948d183e2f2c4a79697260230bcc898c3721d644ec9859993287a61ac4a8924d171e559c5e091391856258c8f9851f21a222a4c7c8949044653bc578933524fe450cc1f98211d8a5324c1792351a324c0c8a2932328124ccc670822d19d62564953995f284e46bcb6396170b7655847fc8e1d1c1659ac9e8916d0cbe198c33089651ca6447487896b125fa4a5ca0c932d2de6616468a8da920ee5f343fc87eb230e4c1c7ea92790b5a1024cc78fbaa60f51049835913acc20504a46894f0a3e511cc7b9225319a258c8f99913221a094412e82972136256c8ae8e93045a577487889592cbe592c7e1998b2e1e5e2caca93a512ca4a6cae992192e564e4c2d685a926ca3e8448290d91f6a3ec42e09979a406193aae9d86125b64f1c7da86b125453a4e4a7851f3226426c12e895b22ba094474995d3051a365c14c8da91a3e0a54886944731ee4894b3098cd192e523460f8bcb2d2e4c0461793030282317c8a29323332650f4c3595611ff237b470e8e0b12c647cc4a48aef30c24d04c7c92db266a5f9c2f4975d278e22a461c8fb520ae54dc2e199792546190431d863121d622fcc048feb27d2612c9d0913b27a22f045d383390b524c2c89c94c923425024615982f1bca44ac8a1983f3042337c91a8d1926125594b788b9b2cb6412cb8d92972c3e5064944932d1fc25bcc7ea93191a2a5baca508ced1ca6245cb4d5565a5463c9c9ea91850a8e5592c89d6610282317c4a796972ac2523460f8ff90a3e2f2c70e944731ee633464b8e0b12c647ccc89972501ca0a8414e8175203e582c4a48aef1b520cd419c8959187261849a092db05ba065c10f929d2fce17a49b788a92aa25e0cc2a95b924d25edc2e2908b307242ec31894672ccd644eab0948d1ff2253c28f8e1d2cc24894c7b8e0b12c647cca239913129261849a085e91152170c88089651ca6055c92a93cd32da25649d6936f253a3dac72e93d0a4ab5584c7b89632cc2253ca468949268255441c588a90a3e47ccc3085e90b86509cc7c8c392fce4b6c0a08c5f183e3fe491298cd192e36a492a929907760ed419c9151067a52f478a840b20e741cca385101b1ee258c4a7948d322625249a088a90a3e47ccc3085e90b86509cc7c8c392ac25984aa895ef2fce4b6c0a08c5f183e3fe46f68e1d244a633464b8e0b28e6578c6d49101209a54847f2862f2092495494c8e9f1d5e516c77394bd3222669c9c84ee7a1163b4c19c8ee723163a1c81c839f28460e82880c949129e) (q (ReplayFast.packedGroup 6 0x4c74994982f2fc265744a39007129a188c5cd892f12ca055c49c8e1d1b4e65f44ad8f4d1e8a509c7e593a530ee044408791b927065bfc0498e0b1ca2394abf0c94d0c46147c5cd9803287a61ac8ab895d3296660495c89492a9e2bc499a905721ee543c497896502ae24e49318bcb1b4e633464b969732fa3d347a294271f963d249d697412dda5f4cb92967932f617140a08c3930ee051c088810f128e317c8dc8c1f2abe4824a6488e12e365444c17965b00fe39440499118ac174cfcb30894ca12b03944ad933f2cc225328abd1572a1e4254072997d12b62534b30933eae2f657487c5157aa1e652c7e599810ff224bc95c91a512ca251c0ab9839129942567a28f491e9a2524c30909532da4eb284ac9492a1e051c31298612fd261eccbe895b04ba3d347a28fcb129a147c9a0966131f23f8c2e2909512ca517c939895903aa4de4b928e711edd517e12e81d905f24cfc9cd955102ea517a84ac25d125a076417c933f02824e6caa8816b02ea516c84a83c31dcd543ec6689529edf3dbcbaf4ee5af6a00e44ac510792b625640eb91071dca543a95cd86132da4f4aacfd7252cfe65aab82d97d12b63f2c0a3934128193af668c93091a2a58547238daf1a1e4c6cc23904d25263af47f24e51a87a61ac82f92f920ba30bc8a29323178244e4615931522764c2ca04933520ae49fc8a1983f309e61b4728985aadc70d7416a96e323795fc6bec8ea0af230b6c16a8fb312ca0d640ab9790ac1f6334b078952af6f25743be996d32d5626ec4d937f1292432c90c5753aea625928b4c95d125e3d147a690b73302652c7e58f4921524eb48d29253288e1df4803894712b2252401a95faaea7198cba953a9835a4fbacb5c95d125e42a2a33d97b2e8165f64a7997d12ba3d147a48f4d28ce254ccb5900aa8cf519ccc2997d12ba3d247a690dd1f963d14c6693a912c645a4bdb8141225e402cba097f112925c944a393a52e0a4a6c4b2915d27ca468c49785730b8e173cacf57b7b2fa25749d489631c1621a4bdb8e1d1ca624bc7a28f4d216e21ac8b498cd1e92402c4829725274a5c1495d5169a752382c4b19467330a65f44ae97b71e923d3486e8f45297a45a4434886b10ca3874729892f129a612c31192b920165d0486c900722ae53e29d4cf451e923d349d4900aa2d352f47fb53a9a8ce66149d494bd1fee4ea4a5e997d12ba65b44a4972522d2519ccc28f491e9a43747e5886b10ca2534c2586232572432cba090d91dae401c41e82292b394ea68b4946732fa25747a48f4d21ba3d14b8281412cf2259494d90b7125e652c482960d1f2e4ef446c88db10d64ea437693c0a2d36614cbe895d1e923d3486e8fcb1e8a45a4b8b970512ca42dc897900b2e822524b92967922aa582ab8bd97d12ba5c5cca590faae2f519ccc29169236e21a4c258f451e9a65f44ae8e0d2f6e387472990b71bda21ac7a490dd1f965c94cb6894922aa5fc42b9894728e65c5cbf05169a8ce6614cbe895d22d221a449989652e0a52f47fb51699c3a3834a33998532fa2574bdb8e5322d246dc4a695ff30956056b7f90e6abff21947a28f4d216e66147a490dd329644bc8059741120a5fc42b98571277a5c94cc499710fe61fbc80389472bfe1bc49ae98151de545a670697b71ca637b4cc2997d12ba3d247a690dd1f963d14b82904d1fca41246f289110282603c897900b2e825fc44a497252cf21fcc3f79007128e2534ac3935d27062564865884922d15c16cbe895d1e8a3d247a681572cf2402aa33c51f129965f67a48f4d21ba253ccc2997d2e83652c9e3597d929e44bc7a48f4d1e8a402cb928fcb200e63344a9894932963874bdb998521ba0504cbe8947129a147cb30915d30325c64ba093a530ee519cc258ff72bea3834b8b857310d637b4729970520995d064a7912f12923d247a68f4520165c947e598cd12a65d0486e994b32fa251c01a8959129a598428f90cb02ae4a6c77489650c465e2c42889052dee4e4cb2b86489dd325244b195871dd160de45398372e35419e7a28f492e4a039483357b7af6e2574c0e81d9129e3ea4c0e97b712ba097489789492cce4acabdbcf491e9a4374bdb8fa9029a652c0ab8965120a3d1485b93bd0db2607437986ef0dee515c497929b1f96468c32494a9278e3ca4b9299610fde401c4a4958729a24e0c4ac90cb26864d6c4a64fa9b19a254aa2bd7b728ae0534c668952a8af515cc668952a8af652cbdb981d1e923d3486e8fcb1e8a055c94d8965120a515c37a87030dfa1c049de87b328b6257412e86490c9652a49e38fa91e525c94cb090072dee51ac4a49741288e08c44ac90cb2902258aa2bd94b1e923d3486e9457278e66144a75457a8ae66144a75457a8ae633464b8c5f2f6e4a6c7a48f4502ae259448297db1872600ca1e986b30c22bc44a4954f266a415c7f590f71786606c7e78c3121d644ec985994b0c96174460f8c2b2256450cc1f98211a2e4c0ca02932328124ccc2e585c70b9e401cbf889470c923ca4c0e8f4d21ba3f2ca5496ab129e2f2c7fb915d0ae215dca648f03305e3384747959fab3e2564b97c0352e5e4192acfc9632b3e5e2c9054e8f9e9a3d14a138fcb281a4d744ae8da732e25fd2b33d66112995edebdb98cd12a55edebdb981d1f96599c4b18e8f281a42ea747cda72f6e2524b338963319a) (ReplayFast.packedGroup 6 0x6146424883f21b2213c32386490b824a6c9ad90271f4e38744b28d071d795f2e0a08952b17f2534ca5998125722524a87896328ce251c7e5997d12b65bfc8e1821d04523ebc9ac91e12706586c4a99661288e147c7a28f491e9a5caca93937f028262fc48292472b1a5f2ccb899890b92191cb0185471df25cdc7c893b2b17f258cca5998125722524a3389471f9665f44ad96ff12ca055c1ac91372e16409cc5f901721b26142c5fcfcd317d5f2e4a6994b33024ae44a4950f12c6519c4a38fcb32fa256cb7f91c3043a08a47d7935923c24e0cb0d89530a3e549c9bf81412e565c14b3094471e8a3d3448290b7248e5634be593c132e26624a21964120f260e40ab97d0b073241481398390cce43f283cd37f0bc2191ccb396031fee3be483c958aa1fb171c8a990fd2e8160e68d190db214a4722be8d97d12b64a6c0b491a321b648ac19c96330b8a429418097d0ae0b051c4a9550f929a6604ca592b91292543c31181472cad519ecae9466acaf595c4b2970530723d147a6895d216e6604a879157329665f44ad8f492e4a5aacacf93ad234a4efc8b48ffd12b2401c4a3944704c6062ca3680352b6e587488358399e8a3d34b2b89652e0a257485b8905329666049de97b70a3e543c8ab98cd1f9660e4a23996b278265c479a95eb2fd25d0495d997b274a61dc4a391b9028248247cb90f50cce25648c088512a5e3bc4b2655eb9e8a3d344b2895d216e455ccc09447278265acbdb89052a1e65f44ad8fcb1e92401ccae8947028257ac904911921ea5bfc4ac948f29f22144b9b85cf238d57aea23803523722564a5e98772c8243a495d837d291d60e6b2b89652e0a5edc4ae915732fa256c7e58f451e9a60e4803995d1dae60644a3803526aa57ac4ac826303161ddc7f99376b0733d147a68965216e6604482950f1f965fa4ba092bb32f661dc4a391b924295c16a87997d12b60394b309705128e6574cbd974133024cfab82d50f01ca5984cbe895b04ba3d147a6851f1f963d24af5970530ee60e493a9861242645dab82d66132fa256caf58f452cae25947a6950f01ca0974b7b89050a3e455cca58fcb029a4a6c8d186490b824ab445399052e0a435483289590eee6472b2bd6572a1e055c28f9157329665f44ad8fcb1d2e2574cc0913d25725d04b559679200e6574c3b89472f0a4e448dc85731dae4824ad89119215a43d4b7f895927a252d47cf979a9d2f543c0ab80e50a3e61dc9c885732f0a3fdcb30997d12b63f2c74b90cb206a4ff4ba095ef2fd23f8ccc0992928be668c8125657aa1e055c28f997d12b63f2c7a28f491e9a65ec4a3965704ba0394c1c966130ee6184af5921324ea45de4ac849f275a5de2b2bd50f02822574ca59981257265ec4a38ffd2cae543c0ab851f22ae65f44ad8fcb22ee46e47ca8fcd114e5fa442385e732ce4e8c8ea85c528e24704812962505e65bfc9aa80950126040c90a91c704c6062cad180e30eee5c344ac4f95b2f6251c8bb91b912ba652ccc092b91ffa595ca8781570a3e455ccbe895b1f963d147a48f4d1f2a4eb4b7697252cf21714904921521ea5444a23895904c601fc0c595a310a2446417c948b239647648128e591cfe392c73c92769f2b65ec4a3917723722574ca5998125723ff4b2b950f02ae147c8ab997d12b6401ccb38f950b8a173cb1295eb2bfe4e8c8ea8ed12a164092b12d6572a1e055c8ab997d12b63f2ca2396f523825dbcb7f91c69f2b659c803997b128e46e44ae994b33024ae4a87915732fa256c7e585e7235e57fca2393bf1ee653ec32385730af25b9cc9496ff224545de4ae998132f6251cb2b950f02ae455ccbe895b1e8a3d247a694bd30ee59e49d69177006a02c405389592bd61ddc929948b1ee647248b751779e9225747a28f4d2a1e055ca5e9679275a401ccbe895b05f2652ccc092b932f6251c7fe96570a3e455c8bb85cf1f2a57fc1d696252f4e25627cad8cd2dea5bba8bbcf4912ba3d147a693ad200e652ccc092b932f6251c2f3916f235e3dcc8bb95feacaf543c0ab851f22ae652ccbe895b1f963d147a698f92b9e16ec9539617200e251c0a0983912ba6604b2b998d331e659c7ca94bd0b0a45bc327908b1ee65ecc17c94bf0bfe55449df939304c6511c86595fa9f2b2574cc09617128e147c95390072b9e46bc2dd96c731f2455cca591b92bfe511c9df8f730f6a1ec4a7d924b1f2a20f49d15657ad5661dccc5978520b557fecbe895b1f964e149aa97e184c646c28abd50f028e543cc668c972d2e455c4ae8bcb2602600ca1e986b3296660495c89492a9e2bc499a90571fd643dc5e18fcf186241745de983b185a4c549899323125e2594cbe895b0282317c89d930b28125f84cae894d0c462e6c49c82f924c6283c6d38d211e9a3d14a138c1f263a49fc9889329307e60bcaff972501c60354b2b98a52b9e2384b8d965b1ca259ec1848d0706723dc47f658a5aa1e455c4ae994b33024ae44a48c5f183e57fc06a80e3319a325cc01943d30d65a5caa78af1266a2f2c98e9329305e5f84cae8947129a188c28f8b9b125e25940ab8e1d1272369ccbe8f4d1e8a509cc528e0b1ca639448349925170d6296cbe895b1f9623841ac96ff3149595ea87814118be307c0ba95ffaa1e633464b9803287a61acb4b915712ba652ccc092b91292553c57893351796))) (q (ReplayFast.packedGroup 6 0x4f9444d9390adfb6184b7e54efaa9e53bc4a853e3a212147486c91f727c55a3ea2181d926d2256c7b4968ea9836614a604ee392ca3ec485b8ee29eaf657c88896811ead5a3e897968f2f19439ecbd962cb1b30be4bd35631b30658c2bc6d9852f1962fec5f894ca9bf256ca6c94df243e0124c6c4e61a886487a732d8bf1299396e72d8e65229239848e058bf8a3e253aa87d50f129d419ec30996d2c0965f6c17931d2651543ea8798cd12a5543ea879725329665f44ad8fcb1e8a3d348338963317e055c1ac90e71ede252407295e112ba2564cc0993b05f2645c8f289a50682639c48290b71cd64ef4c678919129a5b8c328851f0af6602c30791c1023a44549d48fb2b1cf543c8338963317e055c1ac90e732fa256c7b7894932763f2c8f283410686645cca59793129a147cc0598e70c1e64fccce593ba0ce258cc5f83592a1e4e7c873997d12b6055c7b7894901ca2574cc094671e925c947a28f4d275a401c96e80a90162512c7e582291f5e64ec81395e112b2652cbc88e6b0282633ac9dc9470242005409e8e6d22913dbeb928f451e923d34c3093ad1ede257417c8e7112b22534c9d98fb2eb5439e833896321ce5524c7d894caa93439c8338963317e0d64aea927312b1439ea87894901ca2574cc09467128e3d24b928f451e9a4eb4803906712c662fc1ac81571f96479487389590e565524c8c908b1ee6421c9e283212ce56466a87894901ca2574cc08f451e9a5c947a493ad200e419c4b19467128e62fc1ac8fcb23ca439c4ac872b2a92055cc8b913d32960504323864b0b125e4cc73939f32320c84bef93c4b1cf258c1ac8fcb23ca055c4d28341301617b4c7396e31f6562fe83389632a1e5c94cbe895b1f963d147a48f4d12ca62fcc01894901ca2574cc093ad1266519c8038e6b128e60544ac5803aa1e5c94c308f6f1e923d147a693ad12ba62fc738927312b162fec5f8965120a419c4b1950f2e4a652ccbe895b1f963d147a48f4d3006618491793ad1ede5ca44a3895d212a0be40a08e71028e0764a589629307a59144ac95cd2492253428f8621081617a4c6193930b8a525c876816b221d600e5e589652a1e2524072895d2e4a65f44ad906712c66604a33894726a239ac49b8c97317e050462f89053296591461c9803287a61ac578954f266a415c7f590f717863f3c0a38c1f185644ac8a1983f320e5a5cc588c3120ba451499190eb22764c2ca048da701aa038ca64982f290d641e072895d2e4a0d04b1982db320e627aa43cce1246a60845cd8c1f32fa256c4b182f922e633ac8268e0d1c3a3f944a38ded1a423d347a29427290e5f649789045302e004c00782d525d25b8aa43d97d1a4234649848c39300650f4c35954f266a415c87b8bbd30764a2c825929718524cbc994982f209a3f946f68f4d1e8a509cc6a932d30b25bcc82495e51a2a47b4c2e58bf82ea543ac9dc94d237652f484f86212b965e6ab2bc6210bd139ae7a28f4d12ba66047355067aa1e5c9483389592cae0394c9d894cacaf25344ae998132964ae44a481472cad5f2e1319354a0cf652c0a3906712ba660495c89492cae2532833d50f2e4a3d2483394ff1ce23dbab05d60b12b951de2b886670c91586e43b91930b825cda90ac58b0c5e3f8aa87d50f12ba4854b30894ca42b543ccbe933f12b5595e3119656aa1f652c7e599812572519c4a3972f2a1e2562b97d72f1291479e4a490cb26b2479c90a550f929a6604a3389472d2e600ca1e986b32964ae44a4954f15e24cd482b8feb3162417487b8bc31f9e30c45de997d12b63d347a294271f96543c4b18e0d2dfe470cb30821d0452369c7d793592d624a2c5cd961b28ee254c64b8c2d262a4c4c99197cb18be44ec9859409317e521c0a38bcb183e613c98e992324fe4c44994932d307e60bcc108ce1298e242448290171c3a213cbb954c78c8e192494d902712ca413449989151c3a37b46f294c6a90f62fca878963129a652ccc092b91292519c4a38fcb32fa256cb7f91c3043a08a47d7935923c24e0cb5896611b4e511c70685730af24d6c80b8905290d405ecc09467128e652c95c89491f9665f44ad96ff2386586c11489530a3e25940ab835930ee549c9bf9137202e3f34bc99494a90f652ccc092b91292586cbe58c5f192e2e6c28f954f15e25a5c7a68f45284e600c85b89331c3a4ef46f694872e564dfcb828c1f1df2171cc6791a3209a24547f28de51796604277cc57133023d147a48f4d275a5d04cb899890fe616349b48ef91e7a4652a43c5770ae2586c4a99981297a16b42c28ea72e8244f48d185c732e21fcc9cc93691df2521ac5fd94b33024ae44a4894d2a1e258ca3389471f9665f44ad96ff238608741148faf26b2586c4a997cb2cc2511c7a28f491e9a62fc2d6987702ae4a6c4b291a32c1a2414923958d2c8a17042e290a50c9265c48c685790b0a580c9ad97410a92171c9cc58bf929a652ccc092b91292543c4b19467128e3f2ccbe895b2dfe470c10e82291f5e4d64b0d8c972d2e600ca1e986b2a9e2bc499a90571fd662c487b8bc31f9e30c482e8b9b177a5ac49459477185a4c54989932312a65f2c62f913b26165024b308da71c1a147c6908f4d1e8a509cc5f884f109220fc0a38bcb28ba307cc27931d24fe648c9889329265a60fcc1796f3304248d4c2889051d39) (q (ReplayFast.packedGroup 6 0xdeca9c895d06fa511cc4789510b764344b6388d511ca4554cb2997522b64e94bbe929b1e0a49ba8aac94f2a4a61844a491ef288e0dec1be8229046a2564c47895121a22394b63997332be54e44ae91551f3a42dccb393c122b65df28aac94f2a4a61844a491ef288e0dec1be8229046a2564c47895121a22394b63896522aa256c17c8ef12a4a511c1bb837b06fa61844a48229046a2564c478951129e63344a991ef2d8e4344472896522aa34844ad8bcb332665cca778af1266a50f4c3590571d8a307c61b953912ba40aca648c5f24c6387410e995d128e657ca1390071b4e5f3c7d796b126423dd49df93c132ce456c8bf5321992e5a5ccc9943d30d62bc499a90571fd62f0489c8c2b22563b145de983b184e4cbc988983f260230bc981931526264c8c987930b281225244a99877274a53c40878111270625345cd957101164934a9f9320a2ab61844a498cd12a6253c8aa99851eea456c9d257cf92ca61844a48eaf22d60e344ad90811eea4552c47c94f319a254cc30894923de65744a3997332be401ca9c895d2a1e623c88894bd2f364264a78894d33224e0cb2f809b26aa5f3cb53895d2a8242dc45c86c527695f3e886996532fe0ec4b53895b1d7652dc90f55259de20deca9c895d06fa511c4a798cd2fd261ec4a6851f20424a9c2f488e111aa239445489510b8654944ac82352f9e2524a5e996d28f650848ff8f6d128e256c7fe93bf02fe075c8715525aa1e3ec47e4894d0a3e511c4a9895d279a08a4c4794bd2cbe549484c9359128e3ebcb5390b7327e4434cb7997f0762424c75d8e60b27f257485b95412e3a510c4ad833d305259c48c5993ead4f2594b539158b11f543c4a9895d274a5df40ab8965232245f6cb79540af9f08d44a4996d28425f3a778cef1109a2532778c94d129e16bc28f95f512b60df41bb94472a7225749d193952a4a251c7728ef128861cac38f901d22fa2524cb698612e62623c9b785e91152254493485c523fe543c8c6923928b13bc64a785af0a3e54e44ae8939288e3bc4a8188672fce229c7fb995f1202659ca244ef1929e147c9ca93a31de2257429b8535238a59b4cc5895132be65cccc6998f32ea543cc7e8fb0aa0754e44ae8377129e16bc28f95f512b624e417c93952a4a251c77293a31de2511cc6689532a0650048fb88630a863e8429e8f9f0a962544480908d20824e94812914f2046043c08883331fc6401cc30935d12924eac1148e632d3e5364b0c5041aa1e24e494d815712ca41049eb908b0f821f143dd95512302481e886911aaa072234a815067a0ce22a4b985525929a0ffc9419525129154e6a9c894ea02b25641708388aa7354e44a65901aa1e2542c9fd08b246154e6a9c9725327e23a4c80986111d640544a9974d0a3e407c7f18959240e52f42d795ad1ce20becac9863b23d5481ec9f88eb11d254e480a8953203e2564ba6990130c2147c7f197251ce247faa9cd539240e2594c9f88a932025d344a6851f31f22544a8798611fc6170c7d898f730f640544a988e911ca235447088a711d652f42d796072dca2564ae9978b12b64cfc9e6840b2f9a4da2b72c9652dca63b485a5539a40e2594c9f974d320261844a6851f1fc6170cc3d901512a6239446a88e11152229c475991124ea4e8c4ac96e52a724a6c86d93d712064b22a9cd93f11522534c7b974d3202618428f8fe30b86481c4b296e50b8a63e4c3d901512a6238445393a52b8e54e44ad998530963fdc90a863d2559571e4a8837505be571a903d93f2e9a6404c30894d0a3e3f8c2e298f912a263dcc3d901512a6239445388eb235e481c0ab97ff06b252f4c94838932224e8c7e8895905be51c2c80d93f2e9a253428f901512a62524072823111ca23acc8094bd24ea432c76b8fe32d9e4e8c47488d51152229c95385c312a2543c04d97191f6266842a58fa124764ed4b7b8964b3435c64072823128ba6684c1982fb12b64ea4b055901929a147cc9f901512a62524072823111aa229c47593a521564a6cc808f831f0a15cc9b1907f0b824a34327981921166554b8c91032e696406c9f901512a62524072894d0a3e08c447488e5114e23acc80944333325f3484e8ef704ba0ebc74d895b2b5a432c8ae939329b7536cb255901b27e40544a9894901ca42ac9d2929b129a147c118974d11d2239446a88e11152229c475999d0bd2640490890071dae25644a3919b2f6a16a42d6939326d23e8486c8f790c9e480c888599d92a6252407293a5253608c42e185bb12a2481c4b2999d2dca4f5c8c5919321695b96a2d90b72dc966764b2950f1f6225244ac978b26d25b3c04d97192dee4ed2bc5c9650d623d847da890321b564fec9f8623129964fec9f978b129247bc0728231333a051cc6695d90bbe4b444a390071dae25349ae94f112b252f442890d112a2543c9039111219a588c4b2578bb27e051c9a0894cb33b64fc0a3999d26822532cced93f028e23c4aec894711de23b44a4823101ca66744b2892f267e5ebc4ad91ef0bbe179c8038ed726ba3b944ac93932c965e2c7928fa128fd6676cce851f12996676c9f80e5319a08c40a388f12bb2251c47685df21a23b5c4a88ee52cbe481ac9fd8cd12a54ea6c1a92eab017633464b56e3828263344a958e7acc22532c9dd66112995f16cbd88672f894f8ecbd93e29edf) (ReplayFast.packedGroup 6 0x5d4b92953912ba5a04a57919112b63b049a8536bb19a254c0a3894f06b24dac4a84e95b2be5764c47894f2e4a54e44ae8e952982256cbdc90150e56212ca2494d51202188c4a654d5929e54e4aec988f2e4a3a54a60895b2f72257480a872b109663344a994d529fe42447b0933927561ef40b5995f32e6515484599351dc24fac4b29449329e6574b7188a70b9e4064bd186470d4e3cbc2b990d9283a45d49db96a10a86253299cd8cd12a652ec4a498fb046a0b841c45015929e54e4aec988f2e4a3a54a60895b319a254ccae894729764d444a457b9b19a254c0a3995d128e52ec4a4995f200e253cc4797252a72257447988e90eee5a044ac950f227a05fc4a897b921a13a56c7d953912ba3a54a23877720293a564a798cd12a6051ca5d894923de5764c47816b2e4a54e44a68e950c46029c99c85e72ede42a49e1576f929e5764a9c98cd12a6051cc47972532ba251ca5d89491d2a00d44ac8e491a42602cb718c5f17965a5c9808c1f185e664ca1e986b1736417c5e0913918564c5489d930b129a2bc40538ad5266a415c93f9143307e608498e9329305e48d468c930912b60be48f7862302d64ce470e98fb01620e2416d8ceb2ede432c9cc8ded32be65cca1381751b4e25949319793224a4594bec90ed3246613c891932d209245bcb7992f52cb2414a74ac94f319a254c0a394bb129247bccaf9973284e65744a38af12bb22f2cb7196972602307c617988f02ea664ca1e986b18be602cb9295391b4e25345cd86232ede417c5e0913918564c5489d930b1d2a235445385cf1c3a5b1c4a88c37249a44ac5c79143174a60fca649821305e48d468c948912b634849a882f9261245cc8b78f49278662128b7d95f2e4a2574a7f8f5322224efc95f872d0e3a3dcc3da998d22de628ac42c965224a498c675943d30d6417c5e09139185644ac8a1983f246a33849808c2f262a44ec985982120ba451499194091bda6214b2c97dd266a336c97a93e919ea3f848258d15252e5baca0c9842a91325444a799852912402c8ae8f6525615b1ec668953028e2e6c4a694bb15e22524aec8c1f311e05d4b71894f2d2e2f2ccc9943d30d6317cc0597252a722574a87954f266a4c74994982f2786259493196c732fe392486f895923520b841d2981ead8f4494c0596e318be2f2c4a79697260263344a98147183e30bccc9943d30d6417c5e0913918564c5489d930b29762bc44a4954f266a415c93f9143307e608491a8d1919c2543c8888fc91c3a41748a29323281237b4caf9973284e65744a39007311e63ec0ba95391b4e256c690935105f245ac984965922e65bfc66d8ceb2fba4e1467a92f5045234547f08faf2dd65ac47ea992326594f0ec668953114e2354cae894729762524cb9995f2bb2623c0ba97252a722574a5793c3216e491c4ad9443221a0be419c96332aa2524c84583bf24613a56c4797252bb2253cc668953028e54e4bb78623297625248f7995d200e63ec0ba816b2b9e179c48089512dde4094a878389222222e47b19791291239d47368e94abb363344a98147311e253cc7d817502d65c94a9c895d11da23bc47888e1125e57644b296c726d6401ca5d89511292543c1ac894d23de4444bc996ef0bce0e242e2902523920b8416d9791220a029c4ac8e751cda16b42d49149228e256c349997f22c264bc87d58fbb11e63344a9817502d6253cb92953912ba46bc4d2837106860d041d583a3129a188cc7d95cf2596557c28f85e712922544803995f32e640948e4950f26aa029cb40901328aa24e449789652102488c13d8e751cda4f148a4997f12b5404e4a7894d31f62524c4789a5235e188cae798cd12a605ac1b8851f0bce472405392cb128e0eac1bc81752a722574a219013066951564ae97e328aa4242b90c69f2e414d4ecc19352b147253430b98a2a473152491c8968b2f35f6c7b99182a6d7184cae7894caf733ff44a397b90b1e46e49b54f0da746150ca2e55fd92921df4cb695fcb11f623c786814712a5623ec4786231299593e8ff939132de661ac47d88f2c9d54969eb86331dc5623ec668953311e54944a7953912ba6184caf997332ba3b5cc0c8949128e25348dc8035285616a42d6987712b265e4a9a95cf30ea25944a888b929cb543c7d85979aa7225743bb929b32e6235445385cf2d365cfc9518f3aad374a6cc30894932e6657ca87809b02ae44444b290b72d364ed486c9978ac9f63344a9988f129e54e44ae97e930f65b1c46a88e51152253428f92a70bd225442e1950f2c9e597c9d2929b02ae53944b28903216e3ed49eb8f9b2731593ea9c895d129e5494c668953311e5b1c47488a9129a593c28f85e90b864a9c4a8950f1f62239446a91af30f65fa4b4996cf013663241c482e112b245549d2929b02ae5e2cc748964a2ab0b6c47290b92a1605a481258c9aa1e3ec4c668953129e0d644b290b7025a61dc9d293b521723e847da945d12063e8c9185693b2da5a4cc96564f9292593ccb694211d8e6322b63d0211299623ea9298cd12a6253ca9c895d11c224bc4b2953520422532a9ad5d9128e618476b8949129a46e4ae7953530ed5496c668953129e54e44ae837706f65494c308949043a08a48f7988f11c224bc868896512a2055cc3b98eb21325a9ac47d52530c2252411a8959129e63344a991ef0452)))) (q (q (ReplayFast.packedGroup 6 0x2e3cc5789511872543c73294052a263f8c99193352d8243dc9f48f6917863f3c669981b186230aca0590eb225644ec8a1930b307e608490b894932da618431089630efa4dbc454974d211239947f196c11ed6170ca13894f2d2e64f49e88e9d2de2369c7388e5cb27b237479b993cabfb65044b195fd028e5cc2afec51f129d3e7eca0921712b23eac7cf89511cca543c61c894932da618431089630efa4dbcafe89472daa2bbccc9943d30d651a4aee88a92e9a544c99a905721ee3fac5e18fcf303630c461590eb225648540a0930f1fc6317c9859841242e317c9819405264650244b1877d30c265b43108ced12b2170cb6094271ed23dac66993d119be3a7467c894f17965084a6482dd12b660bcae498572cc2369a90ac8dd0ac2156c7f191ff129e39c4c9e546992c6253ca34955e9f3f2524c3086212fa6147c4a74fabaa7257541ac89511292618431097d30a3e253a90bd8cd192d6506c6689529ff765cccaf9426b09b613419c535da21a0974a6791829d973b2c4a453ff9292401c2ec972b23395d4e4b2950f0f662414ba98950b1a745744ad5545b2f647aa74ece0b12c624e44978e9ca23b5804a674edf85f658d476f93e4aa9b510c8869985036a21acaa651fb917622e44a8950f2f563ec4888852d23f54d9ec8097aab10350f4c3595371f6a2e3cb429880abe3193c2e693e4af8f253c7c0925f1206218cbe39734b1772594c5d904ca4d7469cc9a589ba00e61849c1580b929e526ca9b97351f4a5682789cf4b1e255396a728950a3374c3c985516da0be4be461790eb262a30e4615924d22722e3c8b6588fa37652f484f80e5129e42645e59661311e256c68f970f330a612c8e197851fee21ac8ad953712a25c640a08099333244248cd89631c1a602c8f3972f31364d547d0926b2be24d9ac05d80b18be30e40a38c1f1736603497c8c2f21d644ec985909f15e2664cb4b9463228660fcc1089512a9e505cc358b8f174a5324c1792351a324c2498194052646502499985732a1e21a46f6886b1c3a0394b309475223a36a4898954531a662da88ed70f2cc24474803995f22224ffc9ae91a71ff54476cbf8573330a508472e93c70fc218ec32286370bc24ab48d7911ca337253c8dd988f12b66614a5e8ff710d603948ad89512212427cb30970f23865c64c259099028e188c8dc979b2336650476b92171f563e7c8bc83b1242a456431e923d1d6d623e8dd94bd213e03944a790992cc2076412e82ad311e258c31192872cbe251cb67919b32823aac75791e0b11f0974072966103b20ab499f894f237652f484c9539311e251cb87997b32ba4aa420196652f0a47e472e8f8f26fe3ad496292b71f3e5c2c4b287c72d59623e12e80e52cc2076415691bb297a427c4a79099021e04440a391c3311e64344a8940d012a4d3c75c8eb52e96612c024857b03863ee400e801b23396436307990d2a4d623e12e80e52cc20764156933f129e46eca5e9099311e661c2dd8950b30f253ca06934f32fe6614cc3984ab11f253ca5e85c727fe5e6cae59274b1a751cc5cd904931a6528ca298af0aa7354e44ae988f2e4a253cc66895302ea051caec8e952842256cae382f922e62564b3f97e90b76170c4a8950f129a557cbf388d51152577c4b294b7216e0ce4b1994932a49577ec668953028e3a544a686232fce623c0ba894f2e4a54e44ae942112b6571c17c917312b22144aef97e90b762544c7d816b1d9259c491d902705b65bfca859547128d3b2676491eeafd33a54c668953028e253c7f1851f1299571e4a798cd12a6051c74a95c71fc6147c4a655c7929e571c28f894cab8f54e44ae95c712921df4c47972523de2594aec98cd12a6051c2e191911d2a253c31297e930f6464cbdb99051f3a235445487d52a4947bec4797251d2a54e44ae89490efa63344a981470c4a4dbc0b591ef204e1204c5f927d2d8147be74a98cd12a6051c4a78fe30a3e2532ae3c94f1d2a63344a981472b8e47bc7f155c7ab8e3afc1ba98cd12a6623c0b593df0642421a9efd8cd12a6051c2dd8951311e253c0b58ebf06ea4724ae389652e4a54e44ae8e952842256c1c696ff129a251c2d79716ab8f3afc74a98cd12a6051cae38fe30b7664049ef55c7a3de253a9efd2491d2a63344a98147311e253c0b597252a7225742e285bb0b865a04c9a8959129a4f7c31185af2fce571c9d14ebf9d2a5764c668953028e623c4a798fb2e4a54e44ae8ebf1fc616ec2e189512a1e5a04764896523224074c608389128e4294abe97172b06660c44795249d9363344a981471d2a623c4a78ebf1fc616ec4a898fb02d60d647649026b1834074c604e95abb263344a9988f129e54e44ae94bb32ba25244a38e9506ea0ddc75f94af12ca0d649b588e511d2229cbb098ff31836304bde58ffae4a25449b89975129e63fc7b75761b19a254cbb091111d2a52bc4b2837532ba251ca5d89492bb263ecc4781752a722574a44895b26a2430417c977d07665b5c1d854899d2a52bc4b2936b0b9e229c47488eb06b2623c4a78ebf214a65cccaf95d92e4a54e4a44894caec33a541ba98cd12a665744a394bb129265cccaf95d9311e05d44a797252a7225747a4998120165d849a8895aa95f5b8ca57950f32962414b228950a95f3a541ba98cd12a665744a394bb129265cccaf95d9311e) (q (ReplayFast.packedGroup 6 0x44cac91532472040c7e05213a42e4c0c9808c2f228a4c8c61c90eb22764c2ca04943d30d62e6c82f8bc1227230ac8959143307e6084999895919d659649098af120c564ee877894d235e147c84c8f9f0ff26504072993aa1df43bcab0895aa1df257446f88dd114e6614877998b1f6a3d3c9d08ff7129a578cb3085cf0b8647fc31d9725278e443486e86f90dfe4de40f0925912b13d3e28f894caac365044ae825d11be27ec4a6992703b25984959933f12925584b92903f30c2256473891feb27727ecba69717128e46e446f88dd127224bc4b2894d3276147c9d1907312b609740ec92eb1e9e6132839c94d0a3e229ca1097ed0b9e578a7a7d941129a23744fd974d235e3d3c12e81d925d605a4aa883b507763b5cc47833d1fc64a9c8395501b282633490b88dd2bba4c0c62f969717964c0461791452646664ca1e986b2e9a5c5c4a6851f213222a44539539235e25746d38e9d125e2594a8085cf0b76170cb60942127a656e44a88c39284e3f244ad863b2a26055c8758b9b2ce24f9c9d2913b20be4c2c5e09409227230ac8959143307e6084c8a938129925bc4c1793e930fa54dac8ac94723c2490499a96b115e23ebcc8a82632eb1540646e894d0a3e4264453974d1fc6578c908945d30662544caa94fb1f4a499a81fd941114e253428f90992bc648444a8974d1fc661844a488a913f654e407296e328ba60cccba995529f63e940ba903f11ba540281fd11d277e3dcc89a5211b282578cba6894d0a3e3f8cc3089492172229c4fd950f2222484407299411fc654e4a2e90d930665fb4cba995502826504a7d864f1f4a28040ba903f223a243c44b943131314846ca0974d129a147c7f19861129227ec90889472372229c8d7814131365174c1997ed32ea65544ad94fb21160ec4c1497caabc76504ba6894d0a3e3f8cc308af112923fec4fd9539107a578ca879111117e5b4ca0b80e52cc24ffaa0bd2172bba2f2ca4d954f282e61acc5792f9185e2e3c4a68f811f06147ca9c930312ba369c74e976718be664cb4b9145266a2f04991938127d244e4615931524fe44ec8a1930b307e5024c10905b2de1578e4a68f811f06147c82d8950a1736504ba69211128e229c4fd894d0a3e5bb4a5d99671292662c8849785237242e482d8950a1736334ca0894d107a2524b9289fb2a72543c9ff91112cc2626c45f895d01365b4c49787df12ca4ed40ab8fa121724e9284bc8632e9a47dc84b998b32ce5a0a87cd6ed32ce3fda7c9c5cf2a72253c7c9996d2842256c2e688a913f65d34c3b85c32d8247fc87c82f9216e578c7fe894730de3cdc4a6586fb2da24bcc379091221a510cbdf91ab12b13e4eca085cd0b9e22a44fd974d235e17144a7892f12923e4c8069877221a65bccbf85bb0b8647fc87c895b12a242dc7fe894705f253c4b38920924325444848944323653e4e2e788a9125e3e4cafe94e123d53e4e2e688a9114e54e44a7892f0b7617042e18951216e543c7d888b92da654948c58f9321b23ed44a69635243a3e8cb0755fdb2de4f1ca70c6410c625382806d8cd0b9a173c45488a7235e54e44a7892f205661dc2dd89512a1e5eacb69900d285350a49e3500db2f666144a3895b05f259c4b9797bf12b13cceaaf894ca46724bca9c8f572abd5b0e4a695cb2f355d0eba18962aecf0504ca05083970e48e45c25349929a584c7cf51ad92b609748d6534b8c46253277dce0b2a72383278dd10d04ba4d82b5bd4752d6d3c4612e81d52735575ea879680b27b422c86d53e3af8a4f8a800c94f2e4a659cc3b8ff6ae2b256c68f9714a44b4be461790eb261e44acb4b9225185545f64ae997332be45f4c7850618cc64182c2ccfc324d5414690b9301185e43ac89d930b301a2f0489c8c2b2256450cc1f982126065014991940920a261ac5c78ba5177a60ec613932f265260bc91a8ce130ae6164b2c932d299a4002a73d4e732de58b2a83d62d32de541a7cfd3cd1f3d5f6e33197daa703415c87b4f9f9f3e25949c0994112c624bc4a4986132da18840a3894f0a3e557c2f488a9327a575cb60538192924e044a88f59b282051c4a7851f31f158c6c30996d2c625bf29c0c9492b4a253c4ac894932da61847cf89652a72575431093811eb2660cb7e8f1126de4f4c78d8efb080e0fe4852851f284217a44ad86410c6248f49a593489e23051cca04f59b282051c4a4996d30c218849b7950f1eb23ec478885e90a3e253a7acc94930c21884cb69381080e0fe49b7953912b23e7caea90a512ca3d6423c90832dfa47ac886997f0762256c845894f0a3e656caf693d52ece4d269a496c2a1072524cb686212106251c4ac8ffd24664434cbf97a6a467485c7fe95391c1a3e7c8268959129218844b2996d2106251cc308f591c3a3f949b78f6919a611e47a58c1f26062bbca879513282e61ac9198c392702101c1fc95d506be33b49e98efb1e6624cc6f68ec727b263dc11293c52aba510c99a833d1736415c87b93492376253c5e5905f178637942f4942122da44e4824969d12b65e9c896913b18560954991930b22563ebca058ce32d6233f4945900c9e6742944b29247100e5cec84591d11e66436a7d5c96306b257527cfd2171f3e2524cb698610c4225647d589630efa4dbc5778ced2dc6317ccc9943d30d657f4aee88a711525d3498197832112) (ReplayFast.packedGroup 6 0x57b4b6d9798b16b485c77d995d332650f4c359537171e4cd49f48ba7177a60ec6139301185e62bc5e0913918564c5489d930b24fe450cc1f98212cc24c0c8a29323281209641288faf2d624bf494b8fe7265260bc6708f5712a230dc85894192a2e62d27abd94101ca5c64c0c562f929e4e1ca105291a49220f4948962f2e694e1ec668f4921de52f4a9c93872b2a25944978f56a70f65042e780e5129a59844a7851f114e27ec4a890b111864e4c9c393c8abdb6334ca0974d13f6229c87794bd129e25342d4851f0b5a256ccc2915d11524fe4805936f2bda401ca5080e52cc24acc948964b2e6a440c845928d25364e92b25d6db12b21ac4b2590cb233957b6ca098cd01ca66144a6987b254e5d74a108fe323d657b48568fb512a25b6c320995932b65654ccd8f2712d15286ca080e5129e253428f93f9201666148ae986125b61dacbae9421215a5b6cae9d5d312b14dbe90b8efb1152253c4ad974d129a147c9fc900b1e92544cb3095dd2606317c5e59697260230bc8a29323332650f4c3588a7330a4574a9b98af178244e4615931522764c2ca048b8f1a3e509c87785ad0b5e16a4a5e8e1d13f62524577971130c24b6c3b5933512b25d74a108fe326de4c7493f81e11b523b7ca50939b2b52608c88f4e699cd26502877d0ef129d608e90b9822a1df650487796e712ca22a445389fb2e9a253428f93f922125e14af1883d116e511cabc950f2ef253947d890cd12b625743b592cd12b22524bab96daa1df5b9c4b290ef1152229cba68ffd32f666144a392df129a58d4c9393f9216e3ffc7e5950f120a54744a8922d28ba16ec33188bb1f4654ca7ffd2df2dce2594454974d330a256c7ff894d324e4fe485b9635235e3e7ccbd894721de229ca9c97791f62578c45c945d2da64924428919912b25b8c0eb9211067a17048c595249fff4b7cb739753330a256c4b290ef11525d347ff894ca5bf22a44fd974d25be2544a87948c9fff54e428f884d27f25de47ff548db282257484d998512b62534738992703b259844ac977929194b7eca0895d213666144ad894d03b259847ac92b312915b9eb73851f129959fe88d996f293d5b9eca088a913f65d349fc96e7288e238cb3f94e51f6243344ae876b259a25644a492df03c23a6ab3fd9412dce238ca2388a72e9a543c4a898f9129259fc4ae80e52f5e429ab3fc9fb2a1e2544be990070b76652cb7388e32cfe64ec4539981256a53ec7d29266adcf4264c9d90ef114e27ec8d795e321b260ccb73950f329625442dd97d32bee42e4cba908b1ee65cec9df56e7b2824264b7395e3306665ec4a388a72fda256c7fe894d2e9a4fe487788a92a7246bc7d88f9d31ce09740ec91ad28be47d44ac8f9f2d3e55b4be68f672da53e76ca08efb11525d349fc8fb1213246bc45396e72bc65fb44ad9671306665ec4a38d21129a509cb3f993b18be2f2cb4b99931c3a27ecaee895d1b4e3e7c90885bb12a2055c7ce972532da5cbc7c992131ca53e7690b8efb2bba4c0cb4b8bcb260230bcc9d8c5f228a4c8c84c967f2dce22a4ba693f91f6248442dd8c3921d644ec9859409114e578c2e08fb51f4e341c7d1894d235e25747cf85cf1b4e5fb44ad9671306665ec4a38d21331a663c7fe90d9284e664c8778e1d13f654e47ce910d30fe5e9cb6997ab2426394a7cecefb242e369c4a3894d17965a5ccc9953927a6533c7ce91fd277e656431897bf3322638c7298f3912b22e1c7df90f517364b3c82c5211abc660cc4a690ef115227eca9c974d1fc6484485c997532aa25449df94fb299e230cb83999127915b9eba693f92cfe4264c9d90ef115227eca9c91af10d2256cb73935f1f625ba4c19909723ee1704b41997532aa53ec84583b12e764d7444991fca6bf5b9c87788a72a72543c9af8950adcf59fc434895b10c622a4453974d11c65de4a87926712a15de69fc94e512ba0974bbc53f9b2be4fe2bbcd9411f6243343b592cd12b25de44a454e58ec65a0488893f8acff426487788a713f646bc7fb945d2b123ff4cc2894712b659c4b3f895d2a3b256c7c090ef1152229c4fd9539235e253441e8f9f2372578ca2387770efa2564c6c826324ce2544a8793552a3a4d72af1c94d107a43bc45495392da6578cac888bf0b865392b3fcff7330a256cac489471ffa54e4c73825d235a07644ac967f26f21ddcb73567fb28259fc80f894cb2770504ca050efb282485c46f88a72a72577498191af33265a5c877993b287a2f2c74e8da730d64c04617894d0a3e42640a08f9f18be4514991903f217265b43ef85bb15e236644a88c392a9e43ac5cd93352276417c834930527024c2c5e0949b2a6e4ca47e7940928ba60bc615987130f940feca090ef129a46bc28f90991f3e0504c9d88df11ba229c4fd903f2a0241ccbe99975214d41ceca090ef11be64ec4a691af0a3e42647cf8141207e54043eb8d99221a41cc690895b2e9a5c5c4a38c5f1b4e54e474e8bcb2d2e664c45489fb2bba254490885cf2d8247fc9098ffd31b140feca090ef125e25948d7894d0a3e426446f907312b645ac4fd8f9f2e9a5c5c4a391b91a4264ec6d3814118be54e474e8bcb2d2e664c46e88a92bba0354071903f0b8a173c2dd85c32d8247fc4a894271f923ff4cc7998d02ae4e8c8f0921331b205fc0eb826326da6154a4c9511001a))) (q (ReplayFast.packedGroup 6 0x25949b3c92f20364d9cb6955179df665044a6929105f246bc7cf90ef297a5664454974d129e147c9fc9427332616bc5e58e1d114e54e4aee8da72a2e3ec47e5950f2f5266044a88c370cc6419ca33924d12ca498c7298af1128e5c6cc16933515aa2b5ca7e860104c6062c7ec96d301523a9ac16d2172606317cb4b9301185e45149919993287a61acab39225261650245e09139185644ac8a1983f30424ccc6728b8f1d8a4fa45de94c9307660bc6139257265e2e6cc165517b19a650490b8da7129a4a4417c91af1f3e33ac4ac90ef297a5664aee930318be2f2c4a79697260230bc8a29323332650f4c3588a92e9a147c9fc94270b5e27eca9c8f492cb2544ca05951732de3a74b69963930563d8c7b5895118722594931909102ae43acb8d9443274a44ec19c80e301aa4c2c183830919c633f4999924120ae4e047f58bc31f9e5324615982f24fe6104b845241a4824cd4c2d8af132ba57a274ed96f11523d24a8989592cb243bca5e92912b32664c4a689fb1d3a1f9c99a8af130c2102c98f84acaa2f22a47a4951312b259647e48da7129a4a448d790ef297a5664cc9894f0b5a16a44fd95392a2e3ff4cbd9985128e533c4978e9d12ca490499a916b2d622bc47d792b90816062c870920327ed533eca09639299e60acc3d5517a42e3bec67595dd2606317c5e5894f2d2e4c04617914526462564b2c940b11523d24a898da7129a4a4417c91af1f3e43bca5e9599332650f4c35974d0a3e4fe4a1385af1c3a27eca9c96fd15e24cd482b8feb178244e4615931524fe44ec8a1930b307e608499995171a423a74b1c982b20c6394a74ed21719d6317caee8bcb129a664ca1e986b20ae253cb4b8feb178244e4615927f228660fc66f8cf9260230bc98a913b26164c0c8a29323281622a4ba6851f27f2509ca9c8e9d32fa615aa8bd21719d62564b2c8c5f2bba2f2c4a69993287a61ac4548f492a26253cb7e8af1266a415cb4b8feb178244e4615927f228660fc66f8cf9260230bc98a913b26164c0c8a293232816369c877974d0a3e4fe4a1385af1c3a54e4a8b9857305e4c7499455179df63a74b8e8e52ab3325344289598a5236504ba6894f129a147c9fc90ef297a22a4453895b330a4574948895d32fe5bf44a495170ec6666c46e883d215a4364b9a85c12d060becb00994d0c9e4a6cb3c5517b28266149518fb12d56545accdd941129e256ccc2929112ba65fc4a6851f21de52f445488a713f654e47a4999b2e6a0beca9b88d12f56230c88e987b92ca25440ab9678aa6f485c453894f129a147c4ad998522ba666c7da90d918be57745e59697260230bccc9943d30d654dcc578bc1227230ac98a913b26162e3c948895d32fe5bf457888a91e92544c99a927f228660fcc1093e9174e5d344fd90ef297a61ec2e78da726064514991940927f2509c2d685a92a725b4c74e96f121624eecbd690fb22c246147769392af5b65044fd929112ba24bc4b2894d114e253c28f895b330a457485897ad21de52f4b3c599bb282485c62f95dd1796253cb4b9301185e664ca1e986b114e253428f895b330a4574a9b98af178244e4615931522764c2c5c7929112ba65fcb7e8af111523d24a89933524fe450cc1f982127d22e9cba689fb21de52f4c3d85cf1b4e4c0c8a2932328124fe4a1385ad0b5e16a4a9c88bf2da63a7449789652de242c4bd6967912ba65fc4a79985129a43ec8b0918533361af424393b70c16468431b8ff92b5161eeca0998532fe4fe4a9c987b254e5084ba08fb512a23ec445f96d32cf224bc9635291914e253c4a6851f12b666148ae9537332650f4c35974d21de16bca5e88a913f65984948936f2e4a62d44a48aef32da6184c7c912f25b6434c6d49513266a4fa49c095d303c24de488f8e42aba7574c4a7511f9df6485c62f95dd1796253cb4b9301185e664ca1e986b114e253428f998522ba54dcc578bc1227230ac98a913b261630e48959143307e6084ba690ef297a16bc98191452646502445493f9284e38741d7828f06725bc488f58b5b2824dbc45390ef297a25344a785af0a3e256ccc2929122ba5d349fc88a92a7262d43fc87f12da64e1c7d8950f2f52254494d95912cd65cd4845928122054e1e4a788a72e9a22fc9c3992ab16b63349b79725114e43bca5e894d129e16bc28f895b330a4a44b30915d2a6e22a4ba693f9284e37b45e589fb2a725774c5a987b254e3ed44a8950f2b2a3ec44b2904d117e60dcb258af10942123c24f95d303c2390c9c9945b1f424ed2b25d2172d2e664c6d48b9b20d162d66d4936f2e4a229c87794bd129a253c2d7851f12b66614948966122ba347c454974d27f2509c5e58e1d13f6577480398610b9e6534c5a96db12b2545c7d890cd2c964364b9a86472116440aa8bd8cd3282543cbd4929b274962d677d921730c22bc4b30930318be5a5c9808c2f228a4c8ccc9943d30d654dcc578bc1227230ac98a913b261650245c782591eae53bc4a88c37316a4cd48588ec5225653247e49517228660bc8888e53307e59da9b7c8a721de52f44a6894f0b5e147c4ad998525224574454974d27f2509cb4b8c5f179638744fd95dd20163d247e4951326de5284578962f1b5257b4bae85cf316957b6ca0895b129e253428f998522ba229c87794bd0b5e4a44454974d27f2402c9b7962f01ca) (q (ReplayFast.packedGroup 6 0x5c94cb684a1091e2574c6f97b1267e5ebc9c9895b22ba536a850d941319a3becc968959129a147c94889631c3a50aca39974d235e25249e698612cae1884205895d31ee4f64bd882db2142597c5cd927327265e0c6f698c32e4a4cfc855957f12b6317c5e5904d330a45747f28fb524a24122c61c9490c426184c6197110bea6402c96c94d2522258c8d7961305c225249ec98612cc225749a4996d05f264b2928d2171f025a5ccc98ceb12b236a4aee925131023f1ca135251b32625647c0968524a141868308fb4a4a3485caee943d30d6417c97c8c2f171e2e945e1913918564c54b4b8bbd3076309c98b930f26164944988983f304233ac66f8cf91a324c0c989932328164ccc577894912b236a44ae974d31024ca4a3a94e3305e5fbc66d933519ea4fa468a904b20ee402494b8fd5265a50648948c392d6214acc7c541ba83625727ddc51f1f75581632485853287650c9e3557faafe61da861c8cb2fb551864b194611d5b5c944b1821d25ba3aa475690c332da470aa15d94128565814b928fc31e9a3d2c7a3929112c65d348d7894d0a3e481c4ae998932e265b4cb789492c2664dc4a8944b207a050484c88b32866170c88d97371ffa65eccc2998d2b7a251c80c895b26f651867d7826323614deeca0895b02824af44ac929112c646bcc14825521163aec789947726f6581ca309443065a651c9d551b1845246c2c9bcf470c1e64da903d8cd3282253428f942b2c0a5c949488963235e59849ec97b105c2256484f8949240e623c855550d92b665ec4a391c31d5a5434a5896bf0559481eca0894d0a3e4a444b196612f6246bc9ec82e112b2427c4a48f4d1e963d1c9038f13311e581a903c94d0a3e422c84c83b12e76481aa15d9412c0a5c94caf8f4d1e963d1c94891af285661dc94d85c3257a3c4c327908b0b061614b76911b2cfe44344ae83b1129a47cc9ec832926f158164a6960528e6533690b8efb221a657c7a58f472522258caee91af299a3a8c9ec97b117360b6cbc1978d1c3a40f445a943928763a24a8294212b4e3b1c3f187e50fa6256c57896e31b4e0be45e583b1257a422c1dc91d12c8a4134b0d94a32cf93a26caf8f4d1e963d1c948974d1d12625cb2b998525855e36948896305c23d1c8d7903d116622d4a19943b2dc6256428f910d32be3d347a58f470b864af4a4f978d29ae5cdccc79635312e40641d8908b1e26191ca3b86691fea16142c6975127661c741fe95089d474434caf8fc31e9a3d2c7a3929112c646bca2398f71d462574a10895b207a0be445996e31f3e4d241d894330452422c2e192bd293e535c7d78f132e6e191c7fe998f20323aec33495bd26f6510cba854cdb2be4a444b1974d235e57549cf92dd12b233ac16d944731ee2e6cbc197692dc62f2c2e196571df6485caee93031e8e3d2ca66943d30d6417c5c78ba51786606c6178c5f228a4c8cb4b894d22da256c17c8e1d2522258cc7b895d2a0a369c7a695131f8646bc4a48af10452087499a8faf27d259c4c149325209a422c8368fe52fb6412c61c98b2ac0b657c7a58f472c09595e28f9656b21f511c118990ea5235b8cca0894d129e147c87785af297a22a445389fb2e9a46bc9fc929105f239a40eb936712ba598412e8e711e224cfca2f92b32aa23abcb9289651292516cc3092db293e3f2477353679cd24a444a6894f0a3e22a4453974d26ce5de4a8797a912a2198c8338da71ce21fc489e5367a42e3bec4a6929105f246bc7cf8c5f17965774cc9943d30d643bc4a785af1cd22e6c8b6913b2616229c0eb92ef05ba5e0ca5e95a92b3222a4ba6851f27f2509cb4b8e1d26ce25947298309222a457c6768fe32036369c83395132fe1406eca0894d25220be48d78f9f2cc2039480d4fe3b19a485cca08c5f2d2e664ca1e986b20be2f0489c8c2b171e2e945de983b184e4c5c8a1983f26064c046179145264650244a88c392b2a055ca648da72cf24e94c17906901c6035491a8af130ae61846698cd128420644c36515f9df6650490b8e69129e43bc94882f9129a16bc0eb92ef05ba52f4ad488a7115256649b38965222a0c2470e8e53235e3e7c62f95dd17965a5ccc9943d30d62e6c82f8bc1227230acbc18b8f174a2ef4c1d8c27262e450cc1f9303260230bc8a2932322da44ec98594092e9a147c9fc942713f6457c80d972501ca038c06a8da720ce544cbf88951187241a40ab94c915e260bcc30840b015650847f1939322a60414c36501b9df66504c668e69129e43bc94882f9129a16bc0eb92ef05ba52f4ad488a7115256649b38965222a38747298b9b2e9a147c9fc94272d2e317c5e595dd2036369c83395132fe248144a857f1a42e664cb0b98f92fe1419e77d92171cd2253c877929105f225342d781d725de0b74a5e95a912ca44548d7916b1c3a394c7cf8b9b11525d3428f93f9284e5a5ccc98c5f179627ecaee8f492a1e66044a8906728ce16ec57889472fb245e4c2794fd04c653aa9b3d53926cd406e734894f21de4a4417c894d0b5e075c97782dd297a56a4acc974d0a3e4fe445488a72a72097415695510776422c4b2892f2036524c4a8950f1dc539a694889fb12b239a43bb95169cd325344ae96611cd24cfaa8bc95921de52f4948959905f225344a785af1152229c4fd95392a2e598412e81d91cd20ab4aa883390776) (ReplayFast.packedGroup 6 0x5684ca599590b9e16ec9358951187237b4aa7815721d64cd4826913b20ae4e047f2930b1fd62f0c7e794c920925024615982f2256624c8a18cd319a23c5cc1f86bb0d5e660cc3e91cd0b525172bf6d8cd3282485caee93032dc6317cb4b8bcb260230bc8a29323332650f4c3598df15e24284c968ceb12b2253428f92911c3a51cc8d797252fda4e94b0399692a863ed4c1997a52e6a240cbe3915d0b5216b478c995b1f4656846f6895b24f216ecb05940b12a230e4a82954f02ae43ac99a923d2276415c9c090a526163fac5e18fcf25ba30acb308da73125550ec66921732d25c94bf69607274a577498196e318be5a5c5e59301185e45149919993287a61ac97098df15e24284c968ceb12b2253428f8e1d285651cc7c0949b2d0a62bca058bc1227230ac98a913b2616550c78c994d32966544b2295053312469c7cc8da7283637b4c498f558c1e5f4ac49d9411df6485c62f943d30d6254461c954f02ae44ac99a904d22864e047f2983f2992624aa0dc959234e24cc3958f6f28363d54ba84f999f025c949488963235e63dc3fb87e10ff24b7485283cb2aee4f5c0968f9931e959164a6929112c646bc4ae98f725ba4cfc852895b2aee5c4cb875543b2826334cb497252522258cbf69607274a5b8c850894d285646bcaa196450c92650c4a8910d1ea265bc0ab903d12ba5744a1798f72dba2514b7b832f12824ab2aa1d94132d242849488963235e422caa183b12be24f1ccb7895d2ba20ca4b6e55f1b19a3becca0992d12b225349488963211646bcaa183b105f2256cb87996905f646d46f6851f213216b4b7197252fda581caf8863d0ae22414a4d93a517965a5ccc998df15e2428470e94732bba401c2ea8ffb2222231c79d8157209a3f9482495b1025a04bc96b969b2c95550ec668efb32825b8cb92929112c65fb4b039969211657c431e8571120a4e945e5969733264b84c6f90a1325a25644a6851f1c3a50aca3995dd221a4f1c803995d0baa3fec88889470d62231c79d8157209a3f94aa185af0b5a37b482495b1025a5c6496b969b12b956c690b949b1f022bc428f91c3270659848658da72c862e6c8345543b2e617548039725129a4a444b191af2e56550cc4d95b12cc2026cc74895cabe346bc32795f10b9e0becc1393c6b2d36334ca092171df65c9494889632fda581c9d295dd26065b8c62f969717964c0461791452646664ca1e986b25c2637c57890a1325a33ac4ac894d1c3a50aca3991af1ffa663ccbd99852c6a65a4cab894712b6348475697a529365a145c798af28162f0489c8c2b262a44ec9858ce319fa581484589052e760ec4c14900512ba369ca3093352a0a469cb5893e924fe4bf45d39143252e2ef4c1f983b19be309c67c8fe71a324ca4984982f30ae479c32785bb23c6254461c815302ae4824a0c8033005e4cb4a9f98baa3cf659c28f85850c7a5bb430791e712a158164ad9725325a25644a6851f2522258c8d7864b2c8a581432485c912a25caca8799092412469ccb8946130523aec12a921f23b2510cb4f9750afdb650490b8efb2bba4c0cb718c5f2d2e2f2c9808c2f228a4c8ccc9943d30d64b84c6f8af1214264b46758959129a147c9488e1d28e646bca5e988f22b62e6c4ae8da712a230e482f9505331265c4aa7922517824cd4985913920ae4e0498e9409185649fca649311305e60fc91a9821282a3ed4c1997ed28ba240c7d3998d32ae3484431987d28ee341c93c952b1d79505690b8efb287a61ac5cd905f1872489498589512a9e4cd45e091391856253482b927f263a4c44c1f982127025324c1792351a32317c4b1949b2d0a4fa48348cdb209633d494b8d15283241dc9968fd528825bac83a943f282a391c7f28daf209a4fec1ac8ded06624e7a8f3d97133125c944ac997b330a6634cab894712b609548f3937f2506151c7d0853d29b625a2941cfb521b2240c323564db2822534b26928323ce251a8adc94d22b6183ccb397d2a5c33bec8d7929112c64924850955d2dba2574a828da7325a25644a6883f25da213c6f6906f31be2bc470e94732bba4b84307855712a22e1c5cd8359209a3f948249217328205045e59068a5c36504c66992d12b225349ad89030af246bc948896324924284bd882292aba50f4c3596dd12ba20fc97692e120de213cbdd98df15e233aca1595dd2b965b0c5c398af31622f046178fd72e4a59e485596070796554c7d1923c9faf3bec90b943d30d62e3cc57895d2efa54146d38ded1c3a51ccaee9303235e5da48bd895b221a66047a882f921820ec4a778fb12dc6462c1e396a9266a59645e5923d209a45149f491390cc63f949918ba7185630e4824940b299244ac9128fd6b1bf6334ca090a1325a25644a6929112c650ac8d7862131be5a3c92497bb2f62213c837935b2d864b84b6e80b32ed225749d2895b25360f2c86089032b4f462c91e568f929a64b44ac840b0c425d34c3096570a3e4a444b191af2d1e2574ad39861095a25744ac991127263cac77a85f512a2543cb189459275a397ccc192ff22f551664ac8f431ed25164a6dc71d26d158c6c3089592c6247ac7b492ff26d15a3eca0894d0c4264b44ac840b30c24a444b198f72eba66647ac89512a1e4804256936926865a3c7b48f55275a4acac6fd941129a64b44ac840b0c42618428f929112c6))))) (q (q (q (ReplayFast.packedGroup 6 0x553c99a93811f9e30ac98a931326464fa4a87929112c60dccbb4895b05f2348470e821d045233ac6d39505171e15cc2e0851b1f8a37946f1949d25f6221c5cd8bcb260a49fc988930f307e4c2cc1094091ea240c48bd989f2bce251cbbe92ef031a583cab79109313230e47fe998d10e256ec9ed91f5286e60bc758903b246a3ebc6838ebd2d6255aa7a8cd211c3a664ca1e986b2bba46bc8868f5127620ec481e95af18be422c45992830c8e50d4683995b20754d9677d92172bba50ac7c192ed1efe664ca1e986b315e62c46179303178225347c290b1214a55e4c968959279a553c99a93811f9e30ac98a931326463874948896306b241347f2950f2ed2256c17c8d2119d6369ca828b8f0b8246bca669049179649fc987930b2812579c8868f5127620ec4ad78c5f2116338cad08cfd0cc64d92af3d217325a2564bb4895b179650ac7bf93e905f234846759993287a61ac2b98f8325da146c7c295dd22f6627c38e977d25de583c5cd931d2ade4424c4c931118726634438983f2b7650dcc17903b1a0e579abbfd21718be664c834984f2c2e5ac2858cefb328264b44ac976912b638744a693cd2522258c6d39505332650ac7e28f851f0646bc9cf82db28f255d45cd951b2dc642c4abc950f2a9e4cd4a668ded24f65794bbf81570716445488697eb277e2464489928ca4f7485caee942b1f064bb47bf9993287a61acc578bc1171e2e947e78c2b27d25a8c6139317260662c46178c5f228a4c8c98a913b26165024690894d30462f2c77754cdb25a2564a66894ca163485c77d95dd260650ac7c192ed1efe664ca1e986b315e62c46178c5f228a4c8c5e08b8f174a3f3c615931522764c2ca04992d12b25da44ad951b1a4225349e68ceb1b4e54142b985c10a365d3485889511872543caa7933527d249eca9495e51bda5336499926b0e5653349b850b18b823e14ba686630c1e42c446591a31e1217a2a15d2172522258caee91af28e650ac70e894d0a3e64b44ac8ceb2142637c57892e133265a5ca1e986b2dc6317c5e59301185e5fb4bd28f8129365a14c578bc1227230ac98a913b2616634ca8295771b4e60c4a238229043a64d4bb4895b1a420be49b9939f1736518c8a1983f19be33e48138951119255e2813d2171df6650494889631bda5414aee9303260230bc8a293232816664ca1e986b129a51ccba6954f266a4a0c98e951b29da4ca4a3c93551f5e60bc090985720923f948268157204e470409e96170c1e39b473a894722f2590cbda9148a6e73bec90b8ded2bba4c0c9808c2f228a4c8cb42940b332650f4c35949b315e2f0489c8c2b262a44ec9858ce319fa4ccc7c0894d28e64a444b1974d214a0dccabc950f06b241347f2904920c616ec30785430bd25e6c8889373067560c677d92171b4e5414aee9301185e664ca1e986b315e2f0489c8c2b262a44ec9859303228a4c8ca05894d252246bc96e90a5173655e4a31950f2a9e4d1c8a1926b266a4134c1f8ded263a3f9466f9831209155deca098cd325a25647c098d3129a4a444b191af31ee0394c4797cd25ba58ec9d290a52aee543c09691a723865b3c4a3936932f61ac4b1658d3b28263344a6929112c646bc4ae98f701ca623cb1d964527495e96ca090a1129a147c94889631f6a5e944ae98f701ca4cfcbd798d2af4b6504c668fb512065fb4b7192e1214264b44ac894d0a3e4a444b191af2f4a63dc072988f25ba58ec9d290a50796568491e85cf10e6462ca108edf29ea0ce2bd2d42b325a2564b718fb512063d148d397ed129a5e946698cd12cb21aec35791111f62397ccc1995922f64e348c086c50b52199c7dd85c92b413d167a48f452a1e5f6c4a857a5b2825e940ba90a101aa038c6d38fb52fda5774b718c5f31be2bc4c968ceb12b2253428f929112c63874a15947324d6469cbb4895b1a423d5477d9217332650f4c35933520ae37b4981969717964c0461791452646502ca828fd1129a2e6c82f916d178244ec89c930b1856338c67e931d24fe4a0c98893291a0e3414c1f982f1f4e069466d92352e6a33d468c985732f6345498490491fca4134b0f92891fc25bac7ea932d3246616cbec830928f243027aad54f2a262544cb98f54af4b5e946d395051f6a240c86c8bcb2dc6317ccc9943d30d65a5cc6f8af1214264b4675894d0a3e3874aee987728ba44249d088631f4e348468390371fd6503ccaa9283266a553c7aa8950a507485c77d8b9b22da44ec9858ce319fa4c0c9808c2f228a4c8ca04905f178244e4615950520ae4c7493f93112652608cc1f982f19b648d467a8ebca81f633490b8efb325a33acb718c5f129a57745e59993287a61ac9488963274a2e6c8b6913b2616338c67e8fb50a3e61dca2e8fa71a0e43649d08d2126065a5c9808c2f228a4c8ca04940f20be2f0489c8c2b10c637b44ad890325c2637c57890a112b23874a3991af250657dc2e285c912a2418ca9d964d209245acc5b50378f66660481b4febb19a6504c96895919a6334435786bb2cb2253428f97a530ee4424cc793a51f6a240cbf696e325c250ac8d391111f62397ccc1918522f6199c36295a10b92597abd2d9411df6485c6d395051f6a240cbf695dd26065b8c62f969717964c0461791452646664ca1e986b31be2bc4850992d19d625644a6851f1c3a50aca39929b2f4a) (q (ReplayFast.packedGroup 6 0x6334cc2895b32f6251c0a390ef12c659849a881d9213e470cbfb8951025a023c9d2832b2a195fde30797d2a7270d644a8860f254d43be877955e9f77183c28f8fbb272616b49255051a42e49348288c372fee4d1c059955d1d4150beca0992d12b24a444b1894d235e3dfc4b2942f268e0d640ab9661273e2574bc893cd2e8608a4bb392292d4e0e34be152299f5e479491457679df6485cca095dd260646bc94889631efe25944a6851f2ece317cb4b9993287a61aca178b9b20be62c4617914526462f041ac939f05b65e0c5c78ba51f9e30ac98a913b26165024c968959268e59844ae93cd2a9e5e446d3906f2a1e498c70e8fe5269a33acba685bb31f2585c3078af12fb217a4945913f1ff64444b519659184e338c98b8fe719fa450c9949333307e60bcb8485af214d50be90b929112c63dfc4a6851f2ece317ccc9943d30d65a5c9a6992d2bba4c0cba68951186e64dc2dd98f90c1e4934ab3940512922bc42f48b8f31622f049919973185e40f4875942f22762514985940931ee3c34a23822929de4cd47628fcf185644ac8a1983f3042392493a8f53305e2f2ca645275929a147c724974d12a216ec30785e92ece4d34c968959109e429a7a9cefb319a33849998da71ff6498c70e8fe512ca33ac4ac89432e125f746698f530d861b1493a4e499df6633490b91af2522258c7bf8965129a147cbb38c5f2bba4c0c61b940526465a5ccc9943d30d62544ab398b1185e43ac89d930b28122f049268b8f2e9a63e457889490b76183c2f499731e1a08a4a7793351d8a3f3c615912b228660fcc109333177a63dc6d3903d285e25147fd97432c2e64dc9318e1d1fca4d34c968ceb12b216bc2d485ad1ca6250c724895b1a420be4b388faf2d624bf48358c27265e4ca4c11982f1a0e341492b97092ad2436433099590c9d3c3677d921731ee369c94889631efe253428f976718be57749818c37280a4c8cb4b9993287a61ac4a89567316230bc875913b261650242dd974d0c1e17a4cb98ffb178249345c79617128e63e44a4917915e264dc70e934d325a33ac4ac97b1229a2e6c5d28fcf185644ac8a1983f17965324c1790a70b5e16b472998692e2a442ca7750a78c1e16ec28f90a71e1a5594ab758f7b28225442dd894d0a3e5d3430785e932e6585c4a398f9129264dc8d7929112c65d9c9a6992d12b263dc07292dd2f62470c8529577311e4364b1d864f2e7e4a8a8c4c9510b76183c8c493c90a8251f48c0938e9eff3becca092172bba5a5ccc9943d30d650ac7bf98af316230bcba6894d0b82595c578894917822e3c7e28f85269a64b44ac929112c64c0c8d78e1d216262e49ec92dd2f62555c16d90a531a62e6cb719579174a317ca87954f28963e0c9a38fcf228a4cd4072904d18564c8c9f48fe5262a5a8c89d8c2726164c5ca049143307e51e41d8910d17964c74994982f30526614bb49585234d60a6aab83b11b4e54144ad8d213052098cc0b8faf30b237b2a3cd9411df65d344a6942b0b82595c4a48f852522258c8d790b125ba4294abc8f8301ca369ccc98af12a9e4cd49a3950f325a2564bd898d32a0a3f149ec94792dc62e6c70e8573269a422c77586471a0a4af4baa926b2ed237b493d95e49f076334ca0974d129a50ac2e09657129215cc7e2929112c6147c8d78f83274a61dcc25998b12b665ec4a39663074e46c485893d91d960e4ca3c50b1ae9a2534a1585c12cae2bc4b3090b112b9598ec66994128564a444b18f8330ee662ccbd89470ae6253428f93a53096256c7e291af2cc6555cba685c12cae2bc41d8973b3052098c4ae90b11d953e0eca096e328563f148d7929112c6598caab974d129a1704b2b8f83269a4a6cb2295a1128e422cc139030acaf6184b2b5645b28250ac94d8f85325a256494891af15e25914858971325b942c69a6894d2cc242c29a6d6e3319a650477d96972522258cb928bcb325a25644a6851f2e9a57748d7934d1f063e04a4d883f2856259491d966912a263e4307915b0a86252457885e9274a467cba18ffb32e64a6c85293cb25ba3f2cb3082291c3a53f45cd94031b4e3ebcbbf8e52acd36334ca08965325a25644a6883f1f023e0c94889630a3e46bc0ab9347274a61dcb349453071a2524b85944b0452636c9bf523bb28263349488963129a17242dd923b12a2152c0ab979b27494d36ca097252522258c4a6851f235e4d342e285c90b8216eca158fb512a225947e8815706b261dc9cf906f05b65e229a6d941242e3bec86c95dd26064a444b1972517965a5c9808c2f18be45149919993287a61acc968ceb12b2253428f974d235e4d347bc95a10c9e422c78c9957329a656c70e98332e6a3dbcc0596ed2cae16a42d6987705f63e946f68b8f315e183c4a48af124f259141d88fb512a230e45cd8f5528c6502c7e28157244a2e9499a914312ca413498594c927d260fca828fe5305e412cc10923519b64a5c9998d19308a33d4a0c8da71a2a4cb4b6e825d20ee3f54a3c8d1f2df657929a6d941319a4364b92894d0a3e4a448d7929b274a61dc884996732ae5bb4323860f211628049a68950a163511c4a6942b1f0a4a444b190b1214a0dccabc950f25da53346f69364a5db3bec90b95dd28563e0c9768f7f332650f4c3598af316230bc9818bc1129a3e14a2390b1214a55e4c968959279a) (ReplayFast.packedGroup 6 0x639c9a3551baa364b72ae7d941028e573c4a755419e863d2c4ae872b12665502a9cd539279d471ea9c91c6a73b54e49ce50e5aa724392a8dc35712c547b610e8962a513085c4b1561f86b2258a982c2df12c560fe16a8962a2870d0c4b1586b8682258a991c22912c5589e11a8962a7170b6c4b15835b30a60d2be2d7c5271563c673598f0b26b64d44ae53e3a7c6253ac6cd8d912b549ae935895caf8b5f144a75997b32e63e2863d973218d4f76cb893dcab97155cae5571f93de572a766cecd2e3d4bd697a8efb2c4d4c4e90b9313264544b690b912d2645501690b9405264550f6a1e986aa337485c8cd5879a42e61e283ed21720f9610690b9840a617051cca0513b9df6485c6f6950519d625645e5916d22764c2c82b894f2d2e417c5e09139185649fc8a1983f30424c14994982f246a3464670930325f230bc989932328125964bee8cdb1fca33d4b0f8d15251241dc7f096eb1faa4cb4a0c929720964fa4a4d91ed211e256c690951b25056486ca096613242623a8e4d5812a7a4722b5ec94f330a5af2a62cefb1a423a44a7694c520ba4c6c6d396612d7141761998327269e0f6a935d26b126639aa7ddd00730c24e128c2c1413281559e2dd995f32e62534307851f229a5f8cab3872d0e3a656ccac918507fa3eeac06d2171df625344a7851f0c1e5f4ccb994ef1b4e4934c068bcb25f2417462f8c1f185e4514991940933265a5ca319143307e3fec86885bb326e4e8c85385431f16423cc19997532aa559cacd8e532efe5552ab3d8cf248d3d2661b8da7129e147c30797d30b763d24b9f86632acd5fee90b8efb186e2534b0b89470a3e183cbe999731ff643442dd9937183e45349268ee52ff600d405385af0b5a256456a9869285e394c7c88663234649bc89a91a72ca938feca08efb25ba42949a3894d0a3e183cbe999731ff616ec4a48ed71c7e6064bfd8033297a16bcc3b963b02b605741e5973f1ca6402cc365773b282051c4a6851f0c1e5f4ccb985bb326e3d644a4966101ca4d1496e8ed730324294bfd94bd30ee58ec1e4973f2016256c12e92eaafc75f8c8bd994f319d557677d921719c26084aae8e1d1ca65dccb8a932d22d6640c99552d5a5aa2532759d34f243e3acc1ed5187b19a461c9d25567a42e3bec4a7969717964c04cc9943d30d6559c5e0913918624174aee8c2b262a4c4c991922526165024895924d171e2e945de983b184e4cbc988983f30424cccba6860f24c66184578903d32e63feca899135266a59649f495bb305e5c2470e8fe4ab373becca0926312ca566ca1985d5235e253c4b19861129240f42dd85af236a4f9c87c972b32ea6634cc79955321e38747f295f50462039476b55f5b28250cc8d7894f207a16bcafa8141141a6574c3089492b361754b95974d2bba258ccb99913288e08d49e28f7312b1644e90b8da7129e5a5c5e59301332650f4c359567178244e4618905d18564c54989932318be44ec98594090ae234844ad924d171e61844a489632e8665744a38af1207a657ccb98ffb200e16ec9c29913268e442c61b94ef22564cd47628bbd299260ecc178c27265e40647a086392a2a4f248c485411f9644d4b93927127893f2e90b9143307e608491a8d19261233847e587b11f5e4ef4b5886e325fa341494b98232ac55456c30894932e61224a8a4f41b0c22524cb9926f2e7e545604895152305643eca0986112925cac4b190070b76643c76b938525ba4d1c07290a51e824e8c92590198cc21214937559bab3650ce4a794331de5566ec308949235e258cacd894ca867051cca04ef3a07a253430790d0a07b147c4a64f73b282253c2dd872b0fb21f7c7b98141207a21047c88ef2a07b1f7c3ec872b129e4a4481e88b3286640647798837113a5172779cef327563d8479f9183257e65e43da90f09ee765049488f8b112221a40a0903d116650cc80c93ab1ec2460c9518f7329f543be4a790ef285e6334ca0851f2522258c8d7966127b20b844ac92dd214a5ec4456988f27264e942ea995f3032173c94d890526a23ec2877d8cd3282147c9488963235e59849ec82e112b24b7485297b1311e5b8c9c993a51e8a1754c0c85cf22224a6c9a8c12d2e7d4e4ec6699412522258c8d7966127b20b844ac92dd214a051ca17988f2dc63e2c7c888ad274a4a6c9c9935121de16a42d6993d0b0a661484d97af2c6a256c97594b1076207647578ea90f8e3ebc845833927aa436c7e18f450c92554ca42888724e264bac9ed8cd32820b844ac988f274a4a6cb7190a52cc2564cc9e895b1e26422c3228f1b23d64f1c1d7832932de5742789d8cd32820b844ac9661214a623c9d2929b327a256cb8795932dc63d147898fb133323c6c1d783292dee574472e90da9e376504b87929b2cc2051c1d8910d04b23c6c128954d278e5f3419c863b1c8639f4b2b8ecab33365044ad8959074e66649b08f5b32fe432c2058eb72ec964f60ec933f04ba0be41568e5d07621f1cc9e50efa85e3e2c94891af2cc24f6496e90ef1fed4d46a178f8b252246bcb3093d925ba16bc87791b4b33b6504b3081472abe4b749ec9941319a42940a3953d12a2543caaf89632b024884b3082e112b2623c9d2812d0b82170c8e196cf128e5c3ccbd895b2fca490c34b9941319a598499f988f2f9a39748d3999cabb765ecaed50efb282))) (q (ReplayFast.packedGroup 6 0x251c4a79341129245148e195352c3e25748a2913123c954d631195352abd48decae894d2c2e149c4a897012596587c91b9725274a52f44a7912f32f656244ae9661268e46bcac09221239218ec4a4808f1f6e450c90d5589929a585c4a89701259648dcb92894f32f64e94a5e912f2b12587c293995d32da65bccb8998912924f1c31d9581235e3e2cc1995d5268e56f44ac944708064b5438e8ed4a46f2534b0b89512596587c91b895d255246bcaea9347273e2564a23924927164f34acb932312b6253c818910d1fe245acb5d91371ce6546a954c94d2c2e30e45cd9993287a417c4a8852724422524aa78af1266a415c87b8bc31f9e3d64c3393152256466ca04950f32be48dc4ae92cb2c3e4aa4af08959234e100c675970132ba4724ac091671b4e253c5e5997b2d2e508487391ff23d64c744ad8d212cb2157c2a885a90b5a18ecb4e8e1d20fa2e1c90195932652479466f982127d24ecc7c6982f29da3bf4a5c931aa46f2534965961712a2149ccae9661268e46bc8b395812d0e52f491b894ea5974a4496552a9929a149ccae894f255227cc433997b23fe50bcac05867b0ce4e0a98ad86726293bbec338eeea0a3619c828530ba61664dabfdd30b2ff554d69859534a7f34c2c9fc54e5a6165392909d867242544eec33913aa2db619c8b65405b0ce5012c06d30b3019472698591c89e674c2c79951fba61647eaa9ed30b2a794c0e9819312a25b4c0c8965415b0ce5052919d30b246542fe98590bea63b619c98e5217b0ce485a790d8671e414506c339140a4434c2c910584fb0ce613ac91d867324556069859580a4cb4c2c932585db0ce6172c7cd30b31f149fec33927eb1ab619cc6a54a3b0ce528a834d86720d141c6c339070aabf4c2caaf5853b0ce614ab36d30b2cd95c8ec339722a993619ca645063b0ce418a953d30b254d56eec3395baaceb4c2cb3a5617a616585a94ad86725294bcec3392f2a833619ca0c5341a6164d02965d30b2595459e9859166acaf4c2c2f35021a61640829b1d867184d3d66c338c2aa26b619c6175603a616177aa5cd8672de633d499694b919b53ede8f593c7221a65bc8ed4f01aa7e3c047db96030c9148decbd91fea21f0484887595fa616657c91b55d7a6162534acc9232afc339444a4914326465f829a5d30b25224d2c49c894d1de64084426895132be575c8e34ef3a6163bca981d30330cf4c2c60f5621a65a3f52769cded1da6605aa9cc92f2d023ec445c9538a7074c0c98a912caa3725449aa951aafa7149ccae97d2aae32524017957127054c56cc9943d262a45b46178bcd2d2e5882be9c60f2fa53ace759934f1d760f6aaedc9470a42576a777d43d249a2e3c5d28bbd3076309c9978eef30ce30da828d05131225f64b5d54e7b2f6539a9cacb9b20bd52964ac9849294954b68a2952ca977256c80889469ca3394498594bb129e18949ca894cadfb21444a652a98b5e4aa2b6dc95d228a5b6a75ec92f238d39467288ebd2dfa44d4b92996d2616253c4a68f592cc218849b193412cae25449ec909d25b6426c94e85c32a1e639c924944312b248044b2840b326650aa89ad135129d546eb0f970123814a26944951aa26b44d4bae895131f2147c4a6575d9ca244d4bae910d332e2594b7e950f129a4d04b2b85c326c64a744ac9711228a43babaec94d1ca24c2cc30975d2dfa4e3494e89592b724df4ccb89651d7a5c449a0851f2cc24514ab69392b32f394475e98e712a2665c28f894ca6c7394475e930b2976253c3108f592cc24d04b2b936312a24f642e1950f31ce49244b2942b1f163e44ac9863b325a58f48f54e51929e39444a6895d32da3af4b7e930b29764d04b2b86211eb24d24a1785c312a2256445688492a1e5694c88840b275a16a4a2c84ac9ca325344ae98611ca159bec24966e9ca365b48f5930b2682595c28f863b32824f9275ec94d129e46bc98593409dbf317c996512fb2f614ac9c857118c425c42b7ec94d2616618417d82f92c6a256c4a795932dfa44bc9a096570a3e2574c96942f1f123e442e18edf0c765984b1ec9592e4a4f1c20592012c7a4d0a855d7012c3e409296cd249109e4b644ac5305b0d64c1496c55f9a28a47c48ce4f7d9efa57e2ca0cf8b285d5bf6cbf96fcb11f623cca05535aa6a650298cd31932816336ca098cd21555656c6695949df73bec75e4f5d9eba650290bd2171ca161b60a09940acab0504ca05135828e6502790d2171e415bbec6696ef328158eeb1d9940a283485c8a0584fa42e613ac2ecefb242e617289bd1373281528e90b94a2a0d3485c8344e539df6394a838d21720e160be90b982ea6373bec98d5853a42e614ac25d84b32815f36be69940abcb3becaf25723a42e5c8ab43d6873281418e90b9062acbf597cca056abad566502a5dd4bb32814a6e94d9940a52b485c94a4fe59df63f92979d21725e54cb690b932ca5674accca052a5a54a65028dbd1b7328140aec66902ab0d3053cca0577f82226502caac10f3281429e0719940a1a30354ca0546382ea65028a2c0e532815ae60a99940a0bb0554ca0528382de6502b80c15732814e96c6693a4a80b485c66f8cf919b633d468a9303280a502c5cd894d22da4a5cc3c94193042615c9968d191faa5c029cad29120414e5e4a6939727294f3e45f939caed325748d39768b1cf) (q (ReplayFast.packedGroup 6 0x3fec803934126963bcc61c9993287a553c578933520ae4e5487b8bc31f9e3d648958bcb2d2e2ef4c1d9363265e41f4980913521d64c0c8cd94090a3e5c048f88da7246e251c8dc93971d1a3a4404796b131d64e14c6a90a52dea4c9c9ce892f305e211c8568e1d1ca661f4a2e53cf8c4620f49e75397aa1e253c8e4955f2c764d049a5851f32be5a04cc9954f15e24cd477996e3272e46cc7fb5397929e4d047798c39332650f4aa78af1266a415c87b8bcb299260bc28f86232c764e5cb2b966d2abe3feca87995f2d024e545e18fcf1eb244acb4b8bbd30764d8c997907d260244d4875930323365024b8091f11b4e38748d993912212452c7e69233273a5a6472990a5312251c28d9ce1d129e30e4cc9943d20ae43dc5e594c9305e317c3119237128e46e44ad91252a1e44447e4963b17363fec803939517863f3c7ac912b2d2e2ef4c1d9363265e41f4980913521d64c0c8cd94090a3e47c46d38ffd32ce65d48d98faf2aaa09548b58e5331b23b4489d51b392b60be4690826323666364c4f92131ca547264a793411de630e45e59993287a553c578933520ae43dc8e4982f205653228e4d61f2bc2253c9a08ef318722f2cb4b9301226a43accc9943d2a9e2bc499a9057272a43dc5e18fcf1eb244ac8cd8bbd30764d8c997907d304248d468c950f239244447e48ffb260650248f88da72c7648dc4a3895919d65964c2b8cdb19ea2e6c68a90772dde5af44ad8d212fc258547238daf22fa498c70e8fe52ab7556c6d59293308e343cc0994ed2a3545f6395893322f95bbeb1d894f26823bcc61c8bcb2d2e4c0489a90eb332650f4aa78af1266a415c9ca90f717863f3c7ac912b233647c46d3930328122ef4c1d9363265e41f491a91c91ff6543c88889592cb233acc2b8b9b19b633d467096ef30425f74892909923ca256cb71908f1c3a317ca0a8e5330d644ea8f2d1251bda30e45e5894f2d2e4c0489a90eb332650f4aa7933520ae4e5487b8bc31f9e3d64895919b177a60ec9b1932f20fa608468c8d1520ee2e6ca8791112cb23f247fd851f23e2369c91b89472fc247947f096eb1faa546ca768d0f20ea391c6d796b31b564a4cc238d212dc64e84847998524be3dec790551b9f5e546cb58811f31aa3b7a84cd1251bda253c9a08ef318722f2cb4b9301226a43accc9943d2a9e2bc499a9057272a43dc5e18fcf1eb244ac8cd8bbd30764d8c997907d3042346468a90772dde47247fd851f2e0247c46d39237274a434485391e51fc25b8c84c96eb18be3f5499698d528324a5c82593e9170e2e14a4d8103211e616c4ad830703a20ce2b77d50f239244447fd961f129e4d047798c3917965a5c980913521d6664ca1e954f15e24cd482b939521ee2f0c7e78f592256466c5de983b26c64cbc83e98212606502428f970123e2369c91b94bd30ee16bc86890a71bda4494af08b9b12b233acb2c8cdf19f23464b718c5f299260bcbee8cdb19ea345483b91e51fc25bac7ea932d31aa5064bec929720964fa45c38b850aa2041c08196572dde555cc2d9917268e44841838e8131c9479670e92f4a393587c4a7851f2e0247248f2963b2e02587c4a7851f2392024c04a958121564d047798c3917965a5c980913521d6664ca1e954f15e24cd482b939521ee2f0c7e78f592256466c5de983b26c64cbc83e98212606502491b9595274a61dc73c8b9b20565324c179235298a256c17c902b18be4e9470e9054a98b253ccbf998528514156bbf838d128e256c12a9055298a487cb7981d1265a616cc6a5595ab2a560485597012c3e253c28f91c92c7648dcb9280a90146029ca10920f237e256cb48963b129e50844ad8ed92492543ccaf8959234e5c0428f90212b0248dc4a382f9222a5b24759975f23d647fca2199830aba16a42d692f71f615b264ad82f92e0248dc4a396c91f6644540d38eb327de52dcc4f857b30da24644899306ab2b587caf051f1a3e22534c66959512b24994ac085bb12a2253caaf961f2bc149964a6959512b247c48d792911f5625442dd860f24ca253aacac94d2cc247c4aca91af25224d1c4a885bb0c1e49944a75595929a6334b3091f12b0216ec4a89595129e557c9079249311d63367288948a3e325348f8986112924514aca93a5253663344a8963b2f9a65cc8039237128e5984b43919d274e3b9401a895930d246ec8d792dd2ada42944a7973f1f224d0c3f89772a377573c4a85869a52261a28f8d4bd30c225248a29007246e251c8f8894d2cc2188c8ce91bb29e147c6a5e9861129247c49a291af2a4e492490789511de6253aa93d861129248dc4a390072bf23b9401a8959237652f44a69527324225429a2d237128e61844a490072bf200d44ac91f1129a3b949a2956d12a2549c81e894eac7758eca9a91af12ba4a449449237128e461c8a291f12dba4d1492489511ca2477c4a68ee50c1e597a8c3ce51129158ee4ae963b274a45147288948ac7758ecb8089510b7625744a7894d2d0e4992b1dd535252246bc4ae9237128e401cc309973129245148f893452bf24e94c66963b30324b7401a83c9129a42948c3895923b6390cb9f895b2a9a253aa9ac94d2a6a2544779894eae7f254430785bb2e7e4a8c79d5869b0d24a6c4a885bb0c1e42fcb2b95812a3e3eb4ca592a32796230c7ae854f273954d64ae9661246e) (ReplayFast.packedGroup 6 0x468c9e591112e3e150c29b88cb20c242bc9378f91313653447af8f691dca4eca9e6d1f1129a4f3499192b32e1e01fc4ae8e5122864514b308965274e43bccaf8fc72b9e25427e3cfc72a1e3a2c7d896fd219a22e49ce514392ba4514b3086230c1e4e9c4a88e8b92ba451474582592286561c9bc96dd065a4e92991ce5112914ace4a693cd12ba59844ad825703b24acc7288948a79b3f1c8f88b9b129a41344b299932a0a4f3470e8e511fca2bc4b1d932322864f6496e89331bda584c9c58ceb333a657c4a78bcb2d2e3bcc4a8950f2a9e3ec4b2c940b04c65f8417c89472e1e0ec4cae84032cea65ec69096a91cba1704bf28da728e65564b919048a81747c4b1d894d279a450c4b292dd1266584c6758b9b332650f45e5916d1ca266744a78ef31872417cb4b8bc122723d64895919b32be3f1c4a8950f1f6259646718cfd15e2553c99a931d20fa337c67c8d19225a502c999905721ee469c99193d9271637b4ab68e1d2a0a3a2c4ad8d1f2e1e5b8cacb930900fe317ca64982f19b633d49509145311e3ba49d252a19a2a47c48268fe5173625344b299931b4e5f2482495e52ca66172851d76912b56676cce90a312b665fc4a7994192b647c44b29941330a4a8296ed1f112ca4b74cce90a312b665fc4a79941330a4a869509360a14747c4b1d97e1129e47c44a6894732ba428c4b2599da3e258ec4a689650e42256cbf0894732ba253c851d5db25433e447bf52dda3e225944a693cd2c76450c99192dd214a55b47e3995f216e4a84851910d32fe65bc4ad97e1128e65742939581333a4644b2083b12116436c4a786312a896676cce894ca1473f1c8f88965129a4f34b1d914326464b74852995f254242dcab690a3128e5c3ccae852712b6560413192a5278266768a2999d129d4a9685291f1129a4f34be6964124a60ec484592a521b659e44a7862f297a44ba851d7e121465db2950d1f112ca469c3b0950f25425832bb6d7e112b601fc8a18e5127820964bb696372bf158ee4a689652522188c49796fd0eee471a8f8c94d23e2369cb1d9237332647248d79291319a5d0cc30961312b24934a8793472a9e4c8c4a78bcb2d2e38748c28e51285e317c57888ad1f163e4492291251f5e45ac4ad997f330a1c849b05125973650f48b69879266a415c82f8bc122723d6493f931d20fa6084994982f246a346467092f9226a4c0ca048ceb12b244946f68fc32d623ec4c9196592fba4cb497a96f31faa5ad27a6cf4b1e9a460a926cc3730c22e6ccc9943d20be25449268b8f174a2f0c7e78f5930ce4c54895919b28122f2c4a796970a3e63e45788eef20fa608499992a71ff665cc985860f0b7647248d7963b25226334b09895923e2369ca178f891f1638748c2914d299260bc67092351a325574cb7997133126534cb3900127ca4a6c2bb97f51ca6468cc6793cb234e5634925555d986e2e6ccc9943d12a249345c78ba51796253c28f91c9235e4a44b1d98cd285e4614a64982f1c3a3e2482f8bc31f9e3d64895969731f22bc4777907d2616619c98a919b281247c46d39237128e557496e90a5233a5fec71f519da3924a44c6691af25ba429461b98611736664ca1e8951249a2e3c5d28bcb129e147c8c294c9305e317c70e8fcd20be2f0c7e78f5922565a5cc7c8af11dde41f49538ffb32e648dc4a3860f0b7645e49859867262a466ca04961319d625648f88da71f7646747a491112016414472986632345557661b98611736664ca1e8951249a2e3c5d28bcb129e147c8e491af252258ecc66942f230a5324c178c5f1f12417c5e18fcf1eb244acb4b98f915e23bbc83e92a71ff665cc9859867262a466ca0485bb2c2633ac4ac974323e2369c91b9447264653bcaae86632ace5f8c886994f2c824fcac30d861129e147c953895123924a448d797012c3e4e7c7d5833127494a9e30792a69f575af45cd9993287a2f2c8b6894f2d2e3944578963b23924a44c66954f266a417c5e091391eb2415c93f919b263a46bc8c28c5f265260bc70e8fab12b2587c9cf9347288e5c0491b894712b65f842d792d92e8647c4b9280b1015260348e0914f1ce63b64be096711f5e3f0c72d926b2f263b32c30d6bd12b6253c2d791c90bb217542e79861200e4a44c6691af25b248dc4a397e127465c94cb390f92f0a0bec7c596712b394e8e4a785af23921764948963b319a46bc96c85d527464c042a18537306647dccba998d331e566c499990ea6032f2ccc9943d173645b44a7969730c22bc4b1d91c925226334cb996bd12b648dc4a397e129de4cd482b905f178244e47ac927f23364c7483e9821260244d49819409266643dc6908ffb235e5d0c8f88da712a230e4a878fab22222564675965922fa38748c28cdf24c6317ca648cf91fca418cc178d1919b64c2467a8d152c2a391c6d7955aa39363348e489511de6253a8e4d7012a1e657cb1d894f0a3e4724aaf86232d024444b369657279e4d04cbf908f330a61dc8ae96ab1f6a18ec4359592a68358ec8e48b9b129e4d049a5851f0c46595caaf8ffb2a1e657cb409993287a553c578933520ae43dc7798c392d2e2f2cb8091f11b4e48dc4ad9395297a61dcc3695d72b3243448538c5f29924e74c1790a51c3a409472994a3242e040c5c35395a39258eca87995f2d02253caaf9111279e3f245cd86232cda)))) (q (q (ReplayFast.packedGroup 6 0x590417c96352b2646d44ad8d1f0ae637b4cbf83ab26c2584c3478ceb2fa94d568f88965267e2574a828da7209a38747f2894d129e147c5e596552fa6543c5788b9b26aa4e34cae9617080659fcc9690212b02170497194732a8237b482494a3170e526c2a892b6aa8325743b08f4b2a8265bcc9a52e3afa6543c99f895d26aa47c44a6938d0806253cb3f992d2cb23d0cb0b8c3932ba2594a828da7209a38747f28b9b332650f482f8af12a9e4cd482b90f717863f3c7ac93152caa317cc3c8bcb25f244d498194092d2e4c74994982f24fe41f49e68fcd25c62124bf290b31bda61dc4ad8d2119d6504ca028fe9b0c63fa2c96c7611e9647c44a6894f0a3e2594a17992d1ef621247c58f9126ae4d0cc1993b3236e1cb42d486b31ed2581c90193dd2c8d59fecae967f0eda541c456942ea71b4d5499f895d23e2413470e8fe5129e5954be9954f2a1e2bc49e6894730ee33ac83b91112cfe1db4cc1938d278e6624cad91ed32824a9c690979d218e50baca0c95b0e426504bce51ed813247b48e15877929a253c28f96272c2664b4af08035238604b476b93a530ee56041d699552efe5314a6f507798be253cb4b9993287a47c499a8bcb263a4ca4c17965919b63d0c7a5896512ba54146d3904d1c3a3f944a68b9b20be415c87b8bc31f9e3d6498a987924fe41f4c1092351a324be489a930328124ccc675980519ea345483b96b132464cb47ea9813287e41d476d56b19f923d0c7a591f112ca2574a828da7209a38747f2894d129e147c9e697d92d623ebc7588d0f20ea391c6d7928f1b564a4cc238d2132fe5c74b5e915d1bda41246f28de3293a221448889151f9a4a32758cd0529da3ac475d895b07625af4c359872a6ab47c44b2933f12ba54146d3904d1c3a3f944a68b9b332650f482f8af12fa6553c99a905721ee2f0c7e78f59262a595462f9879129e5a5c5e5927f263a41f4c109329305e48d468c92f9226a4c0ca0493330a3e543c9e68ffd330a65eccc7998d12b634844a3930926aa470cb1391ed19d64a9c7a58f432cb2601466d8cf51a2a58547238daf251e36ac94998471a1e604ca76932d1f5e5ac4c9152a7a3e225345cd9993287a417c57897d32a9e4cd482b90f717863f3c7ac93152caa317cc3c894f2d2e2f2c93f931d20fa6084994982f246a3464984894712ca2574a828da725f244d498194092666147ca8793cd22224a9c61c92f11a2a5f24b0a8e471b5e4a3c6d59293308e343ca208d071a0a53b40d781a51f5e4784b5892092ae2635494a8033265a2e1c5c28fd5020614fc4b38fbd24f14bc6a879111332650f48f89335263a4ca4c178b9b129a2594b798cf5265a336cc91941919a6334497892970d5e412c9f4908332b265c433493dd1e1e397a9aad1f1129a2e6ccc9943d20be415c87b8bc31f9e3d6498a987924fe4c7483e9821265260bc91a8d191a424c244ad89652a0a4be489a93032812543c9e6935501360954a7696b72f4e344c67596151c8e36bc9478dab2526611c68796f319ea4cb466d8cd319a259643579111254e30e4a0c929720964fa484199590cd24f7299fd1f1209a38747f2894d1736664ca1e905f15e25f4caa7933520ae43dc5e18fcf1eb24c54b2a8c5f30f22f2c97c9135260650244a79697263a4ca4c17927f20fa4f34b30933f2e1e256c12e82f925d643bccbd98352d2943be8f8894d279a5f4c5cd9993287a417c578954f266a415c87b8bc31f9e3d6498a965518be61e44a79697179649fc98e907d265260bc97c9135260650248268e1d1fca4cfc4b2970f12b60974b3092eb0f8e0be40ec950f21de657c8d397cd0a3e4424c4793a520ba4d3c8e196cf2712251cc0c92432a0e599434d8fc91d6a3a0c8fa8e4504fe3954143942527e944264a6894f0a3e49244278849107e4bbc884534fa6aa04b475a934f2bc253a49ba570fafa6543c8f8894d12ca43bccaf93cd1736664ca1e905f15e2553c99a905721ee2f0c7e78f59262a595462f9879129e5a5c5e5927f263a41f4994982f25f244d49819409209a38747f2933f234e54147798c392cc2608491a8d19266665fcb8796bd330a470c6f68e7b274a04ac0969719170a46fc8de95e11a3e4fa4924983f19d6565caa5904b1a264a5c83b9419265a5bcc68790751c8e5ae4b2c8fd5287e4a4c6d89411209e57946d68fb32fb241c2b5cd1112f3939ee4a79985129a623c41f8e7aae335f4c8f8894d2cc25c3c8e1971901264f349aa808f2d7a37b4a87896521de657c5cd9993287a417c578954f266a415c87b8bc31f9e3d6498a965518be61e44a79697179649fc98e907d265260bc97c9135260650248268e1d1fca4cfc8d38ef31872608491a8d192666147cb5c812b025a2e148df91bd2bc24fa4924983f19d6565c825929728324cb4b79985b055a3ad468297f92bca41247d995751f8a3df2c2dd993266a50f48f88b9b20be415c87b8bc31f9e3d644a6927f263a41f4994982f246a4fa4825929728324cb4b798d15262a61e4c108d1926124be489a930328124ccc4b281e703a60c74c2d8de3252a5bec824533facc236a499f895b1a3e5c3cb5e91c31bda026404797192192476cc4190491bc60c8c18e902927495f4e4a689510b765f4c3078947129e147c8bc96e323e225344a8851f254e65cc77997d3128e2594331860f0b76) (q (ReplayFast.packedGroup 6 0x60bc91a94131a32618cbec93093246613c99690492de63454b2e985d1faa30e4b2c97da9e9b47c44a68b9b332650f482f97d32e4a4514c358e5115e24f344b2895d1cd624cc7bf94ef266a415c87b8bc31f9e3d6498a894f2d2e62c489a9303285e3e444248fcd0a3e46bcb1d961319d637b48268e1d1fca3ddc6d38f4d20625b8c5e58c5f263a49fcc3c932920fa5024c179821246a4ccc68c8f452ed2460c8d39077300a256c6908fc92cb245eccc79049280a1c746f285bb0c1e198c8a6992f1222192a7a2d1f112ca24147a24f7fa3e225944568f7e9cd747c4c3589651cd622b47bfcf7f129d39aebe99725228a47c44b28e6b2ed234844ad986b1ca22bc44ae963b1c3a3ddc8d793cd24a644349d883b128c6422c4a78bcb1ffa44447a58fc92cb25504c7890e92716501433190c321b54446be99725228a2574c358f7723e22594735976924a658ec8d7910d0762422c7fe8bcb129e256c9d88d211ca22bc470e93cd2222539c7d892a32fb65b04a4f9485128e3f0ca3b89510c8e663ccc6866924f2512c2b98faf28563aec7e6921f280a510c197931921213ff68f8894f235e4ec4886894d12ca1eec3e287c10fa61f5488894e725465b04a4f894728ee191c7fe918124be15ccbd383fd26b664cc7bf5253a3e22594735895d24a61eec8c14f7785f2256c7bb976992ba47c44b2997f2ed23d1c7a6586bafa64514b9291f1129a2594caf986b05f23ddc851586bafa65c948a291f112ca25744a6995f2c76253c5e58ef312a2543c8d3986b22f652dc9c594632ef952debe9914512ba47c44a6995f12ca394477989512a1e469cb92917b0e3a1cb48188b9b332650f48b68c39225a417cb4b8bc122723d64895919b28122bc4aa79335263a41f4c10933320ae43dcbb48d2112b652dc8268e1d1fca49ac6f6963b2a0a369c85390d1279a61b462f94c9305e48d4c0b8d1927d2528c984904b20924a5c6f28de32832244448a830d11124cb4b798efb25423414a9f8f0119d6536401899592c4e3eec9e9586bafa645148f8894d32be2594b92895d129e3bcc4a8950f2ed234844ad8bcb296e38749358ded2c7654146d393cd221a660c7d88fc92cb261acb7191f1129a2e6ccc9943d22da30e4896905f2d2e2f0489c8f592256466ca048e5115e22544aa79335263a41f482b90f7209a3f946f68965228a2574a828da7299260bc91a94051f9a4c14c078ceb1e0d501661c9993287a47c45cd905f2d2e2f0489c8f5922562544aa79335263a41f482b90f7299260bc91a8c5f129a45b48cd9821225a50248268fe51bda25948a2895d2a0a369c85390d1302e4fa4a51904b20924a5ca028de51bc65274a0c8ceb061a4cb4c2481d72de60cd477d928329da54fcab98faf01fe443ac0bcb87170a618c0839816b0d747c44a68b9b332650f48b68c39225a417cb4b8bc122723d64895919b2812394457889512a9e4cd498e907d20ae43dc8268e1d1fca2594845891107625b8c6f2986b29924124c1794a33122594aa5bd1f1209a5f4cb9291451c3a3f944b2895d1ca22bc44a6995f24d637b4b1d95051b4e4f34cc9943d1736417c7359769234e256c69094b723220be4923910d330653bc7d893352cb2415c87b8bc31f9e3d6498a953d21160ec4a3196e330d643a44a78bcb18be6124b4b8ef3263a49fcc3c9841265233ac61c8ce3305e5014c3394071fd23b4aa9ed7d3228a5c948f889651cd62534caf895d248e660c7d893cd29de469c8c887d52ed2256c17c8e5115e258eca9e995d32ea251c4a78ef312a25b8c83b96272bc200d436390a51e3a3eeaa9ec94f23e22534ac085c12fa65c944b2914532be49ac4ae8e6b2ed2256cc93953d279a491ccc194ef234e46443ea82f9296e413470e8fe51ca22bc46f695051b4e2e6cc4592492b96212419e8b8728e6462c5e59049245618d4a51588ba3e225344ae8da712ca657c9358ded209a38747f28e6b2ed2256c69091a7311652dc8c882f933263944578933533063ec4b2c9581324e54f461c96972d3e576c3ea910d0e5a58ec8ff995323d619a49ee8f6b21b547fe4ad97a72cde3ff48ff51eba3e22534cc9943d1736417c4b2895d1ca22bc499a905721ee2f0c7e78f5932be49acbb4895b324e54f461c9867262a44ac8cd94092d2e2f2c98e907d30424ccccc18fb12cb2337caed9581221a0be469091a7209a38747f28ded2a0a369c9e68ceb19f23464984995323d6621ccbd998d031a420c9f495bb30a660bc66d941319ea5f6468a965d22823f52ca9c94d32a664bc2d491fead3f47c44a69993287a2e6c82f905721ee2f0c7e78f5922561cb44b295052d3e1b24c2a8ceb32b2656cb4e908330824fa4b51904b26c64cbc994982f17965012923d7d3228a2574b9291f1129a657c4b28e6b234e4644396926b2ed2649cc458d21209a38747f28e5115e237b4a828da733262e6c923925332e64d4c3e2953d2b024f4c34a86c10d9225442e0995b2d3a18ec6698ceb2a9e51cc8418bb520922f2cb9157d39ca247c44a689652fa6543cb2a894f0a3e4be494886232dfa4fe479990cd32e647ec9ce52f9a3e225345cd9993287a417c57897d32a9e4cd482b90f717863f3c7ac93152caa317cc3c8bcb25f244d49819409129e5a5c98e9329305e49fc83e904d12ca38747f2933f12ba369ca82935505f6) (ReplayFast.packedGroup 5 0x25647288949221a2534a9696bd12b55d4e9e68959235e44348f8894d2d7a256c4a785af279a2564ba989651ca22524b13966f32be42dc49998492bc240448528947246265ecbe25753a21a59bc8f8894d12ca4a44ba9884d32be54e2886d66f279a25648f8894d12ca46bccaf910d129e147c77989512a1e3ec4cc98623125e539445c90e4b327664c9e689591ca22bc44a491af129e3bcc4a8954f266a2534caf950f1f6230e428f8ded2c4e61249829613297a50f4808894732ba65ecb279674a87b47c44a68b9b332650f45e5916d225a417c4a79697178244e47ac912b2336502498e907d30424ccc82b90f7279a33b4826896512b6347cb71908f18be532470e8f7b29366024c178fe52aea4fa466d92352092412c67a8d19252e345498494192c425beab09d1f1279a25648d78e5112924c14c249613129e3bcc61c894d1736664ca1e8bcb22da44b482f9697178244e47ac912b2336502457889512a9e4cd498e907d20ae43dccaf94271bda33b4826986d18be5324c17923507563874ad495ab066a3f946d3944303ae256c68f997f330a3794824906930ae608cc318cd11dba3412cc2d1f1129a2e6ccc9943d22da4f344ac8e51235e3bcc61c905f2d2e2f0489c8f592256466c578894912a2553c99a931d20fa608491a8d191a3e4c244ad9985225a50249998ced12ca524c180900f10d6594c9b086a12fb24a849798cf4a21b4f344ac96db235f39444a491af2522584ab6dc94d129e147c9e689591ca22524b6d910d12ba07848a296611de642744a88f572abe5604a14961330920ea4977552daa5a2572b37d3cd12b239444a4966f235e4a44b09566fa79a25647288949129a59bc4ae9661228a54b44ad90cb03c23a6a865d3cd12b239444a49973129a432c01a89470a4e5c82b37d66f279a256472889491e66589ccc1894d32e65604c24902113da4f34728894932e625344a796bd0b5e5fcc4ad566fa79a256472889491e66660c8f8894d32e656042e089652c265784852902113da253cb37895b330a53149e394bd0c7618c41d595932b5221acad3566f929e4f344ac98491ca22524b13997305f259bcbf9d0112fe650a27a1d3cd1ca225247a199732842439ca5d5021929a65cc810894e9e6765cc799894ea79b4f347288948a79b4f34cc9943d23e22e6c82f894d209a2594be99725228a25746d395052c7661ac8d78f771c3a39447f28af11cd624cc6f6961319d63dfca77933520ae43dc5e18fcf1eb24c544a79697285e62c47e688491f2244d49818f4d221a65fccc087e30fce0ec44ad8d2126865b8c84596a908062f2cc3c931d24fe502483e93293042))) (q (ReplayFast.packedGroup 3 0x5c944a78f4333254a468f889652ea639444a494472a5a45144ae89051206253494886231e66657cb3690ad2a71511e8f889652ea639444a48903279a25644a694472cc2589c4ae92910c4624bcb3690ad238d54b6ba993cd12b22534a96894732ba46bcac0863d0c8244bcb6d894d259665744a7912f32f6664ccc193c6a25f25344a785af225d54b64a6952d0a3e253aa96d52d12b64f344ac91af2ea639444a48035129a6194311860f23863b5caf089512b0204b431e984b2749619672898652c0554b69e68959235e47c44b297531ca2252401a8905129a54b40bf992720225294a7292490c463af2ba9d753279a) (q (ReplayFast.packedGroup 2 0x2524a23952d228a2574b92894d1e8665cccc18e932b013d0e7a191f1129a657c4b28e511292511ca96914512ba42dc8f8894d2d7a256c4a785af12ca5d4c7288949288e54b48a2895d12664a4450093cd12b26124af09011214a251c9eb887727c53d0e94893cd12b261247288949288e54b4948914512ba) (ReplayFast.packedGroup 0 0x279a25648d797531ca2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000182000000000000120020000000000002100110000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000182000000000000120020000000000002100110000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000182000000000000120020000000000002100110000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 44, 56, 61, 113, 125, 128, 181, 187, 188, 252] 0x1000000000000000182000000000000120020000000000002100110000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
