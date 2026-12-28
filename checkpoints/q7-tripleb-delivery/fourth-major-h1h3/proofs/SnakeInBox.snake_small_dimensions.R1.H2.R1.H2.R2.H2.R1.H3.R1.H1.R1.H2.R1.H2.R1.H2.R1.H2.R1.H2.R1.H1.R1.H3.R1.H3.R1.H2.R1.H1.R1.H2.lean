import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x85)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15787e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842e821) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b9)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x11518d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x173ee02a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10815f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x4f01e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e195) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1161a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x63e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1141b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(finish h)⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x172ede2a0)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10115f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1131e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bd)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1518f2)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f851) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2b5)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61b43584b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac32863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1762744d81b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232463889)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12e25449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17def42a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69897)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x151872)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2b3)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x115195) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10d18f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a6ed2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1736df2a0)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x10615f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba1540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bf)) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0xf61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822e45a899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e859) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b7)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153876)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10ea1b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10c17b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3382204c3f119bd0f2e66884090796330a248c409197d122e5c0871688fb2e04312446f970a17a2236cb810b9d0d9e5c1836682ef2dfc0bb40ad970602b2055cb83015501965c1806488cf275463489d888c72e645a588b5151d11864ae8a0513a511465c6879d18621e6a226c71f0f35112e3cf87090ec5111636c86db175110665cb889b154229aa209c89b1542233205cc0b9070d10460918b88881f3a540008e96881b24fc4a08ba8880b084c5c641939706063c0c940379712047c01b812487fb024c04543e997161d8c613876087bb33dc67c80a18c4602845c943cd8c6a2e521e4cd7d074e35fa0c8cd9b1b3a063e0c78723171e06445cc418f971a063c5c743c79b162f8c6c643c59b6e36e40e0c1c103962e2c3a18b8c877f36a41d68daa822735a46b38d3b17b634f2083cd51020e354a005c00b1ac635446a98201001610042018d63022634446908d330016100c1e78d63022635946a48d4b1a7634f46978d1f081a343a100cd2517b2349a089cd531aa2341c5e78d088017103c08984031a46100468a83fd1a0a0fbc67a8201078a0f1c1e483cd077e002c82b90551909002e0058c92877f0efc65043cd87ba32aa1e4c3cd19710f1e1e48cc8878b0f1466c420187d2339a089c40308020f3c1f783f11a6e34e46928d271a4234446898d071a1234046778ce102260f2c1e38cc1198632f46588201195d044e6688ccb199a044c202440f880610041e78d4d1a9e34ec69e840b1a663484689840d99fe33dc5e48cf8881734f469d8d2517aa349a204c409195a0e3c6574409878e32c2202c6ad1711100e68b83a91a3110061e783fd1a050f3e2008403079e0f2c1e38cd319aa33346608cc3197a32c40f98cae88070fc4671440187de33c21fec3fd07e20fa467243fd87de33ca1f8ccdb000633721f7cce9074233aa1f4c3c5079e335a1e2c3c9078a331a1e4c3cd079232da1e6c3dd079a32a21eec3dd07d241548298c8287d3002c64843dd877e327a1e7c3c5079633121e2c3c9078a32d21e4c3cd0792329a1e6c3cd079e414c8288c80879f002c64743cd877e32721e5c3c5078e32ca1e2c3c9078a32921e4c3c9079641448278c7e8797002c64643c9877e326a1e3c3c519460f1c1e4904d209631ea1e4c00b19110f1e1df8c96878b0f141e3904f209a31f21e3c00b19150f1664c83bf97063252005cb7f190d00260048c2500150ef60048c2300150eee0048c2100150ee60048c1f00150ebe0048c150015001e0048c09001500160028bb9000d0eb60028bb7000d0ea60028bb5000d000e0028bb3000d00060008bb100050e9e0008baf00050e860008bad00050e3e0008bab00050e365c28b8117490e2e5c18b7f17450e265c08b8517410e1e5bf8b83173d0e165bb800a87072dcc005437b96ae002a1bccaed00150dde575800a86eb28a40054373944e002a1b8ca2300150dbe465800686db2324003436b918e001a1b2c8c5000d0d76461800686b72304003434b917e001a1a4c8bd000d0d1e45d8006868b22e40034343911a000a1a0c88900050cfe4428002867b220c001433b9102000a19cc87f00050cde43d800a866b21e4005433390ee002a198c739000d0cbe39b8006865b1cd4003432b8e66001a193c731000d0c96397800686471cb400343218e56001a181c729000d0b2e379800285931bc400142c78dde000a162c645000d0b0e3218006857f190400342bd8c7e001a158c63d000d0a8e31d8006853f18e4003429b8c6e001a143c60b00050a16304800284eb181400142718c06000a137c5ff000d096e2fe800684af17ec00342418bf2001a11ec5f5000d08ae2f98006842317bc003420f8bda001a101c5b3000508062d7800283e716b400141f1800e16ac00241ef800e16a400241ed800e169c00241eb800e169400241e9800e168c00241d9800e168400241c58006167400041b78006166c00041ab8006166400041a98006165c00041a78006165400041a58006164c00041a38b1a00220d0c58b0011067e2c48008833b160c004419b8abe00220ccc4ff0011065627c800882ff103c004417d86f600120bdc3790009058e1bb800482bf0dd4002415b86e600120acc3710009055e1b7800482ab0db4002415386960002095c349000104561a3800082130d1400040f386860002078c341000103be19f800081d70cf400040e786760002072c3330011038e0d5800481c306a400240c7834e0012062c1a50009030e0d180048183068400240bf833a001205ec19b000902ee0cc80048173056c00040b782ae000205ac1550001023e0a980008113031c002408781860012042c0c10009020e05f8004810302f4002407f8176001203ec0b9000901ee05a800480ef02240004075810e0002039c085000101c6041800080df0204000406d80fe0002035c07d000101a603d800080a301dc002404f80ea0012026c0730009012e0388004809301bc002403980da001201bc06b000900d60348004806700e40004031806e0002017c02f000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2c400c8407172a286c2d9868d03420ffa314c38f172a286c5c683cd0e860c4c5c745eb96961ce22cfca1f0bc61c8a0c9c193170d11f6324860e88df0cbc195875a832727bc38a86b90d35045e37a8998815700fc01e8041005600b40148b89022e19740c980ab0fae2e6a055c1930cba2e2408b80a90cfa00fc01e804d008200ac01680270052000c5c6821d0b662fa4055829717362e3410e85b317d22e640c78b9d172a0e3c34684f1142e22d4320846f0bd6167c314857317322e745ca8b8b170e0e3c00786b713de1bdc39a885111a2196c47d89db0d2a24a4142833b12da2584158838d07122e4c2cd847d0e8a1bfc0cb47d7973a15cc5ce8b8713de1f5c12a82e28faf2e2c5ce86b7170e214439f868f0ebe0c945c388510c211bce29f824d0a5119ce339836b11ed184632d88d10d2a23ec15885a289ef2e543088285071a229c4d041978f8e1bf20c9c65d1712045c5cd8b9d007e2e2c01e8041005600a42b9863d04aa0b8a059cb9d0aae18da055c01d0036003c00680ab032602cc27b81968cbb013401f802b007a00a40138041171202a408b802d071e1bcc5cd8b95142e2e1c3a1865d13de1bea32ecb8713de19741718bff05cd1bce3eb8b9b172a1bcc37d47d79712045c01580290fae00fc5c5803d008218f23ebc2e317fe0b9a3eacb951696174c2fd82bd07191ede32d8b6913b11e3e1eb8c0b07b119765c58b95142e1a2c3038735170e000c428873f0d1e1d7c19286730cba229c1c682b10cb61a52339c2bd0ce51e365c5879f0dfe1d92379c03d13de2e1a346cb8d09de16ca345cb9517321a3445a8b4b0d161bca3c0c7a10f4a2ea23b9c3b90ee51df67e884871fa51dce267847f09ba140a3b4cb8b0ede1df43af4757a02e153480c475395ce13023a4c9251862248a3a1cb95171a08742d984f1031e139c2318635173231e44b28739916a266239bc909121e23ea39ac8f918ca23da399c9b917511c9e81383bb205118263048b868cfb1c9c39a87270cfa2e243998b9a8e6b2e742b98b9a8e471c8c5c44733807a2e1c2bc89ef0c9e284c4ec895d17291cc618183210eb51cbe2bc89ef0e5b234437847179712178c38b472b8fa61f441c44729968229ec3598ba9158e1ee457746f592ca1bd2393c67d171200f45c380a1007e2e2c020802b005227bc31e869b10be0b941238b8e8e4b24b456388fa8e471aec61d86bc8e2f2e24433864d0d751a6e34d8b868e2b2e1c428864d0d2519f633e8b9a8e27195434946f38de62e5237dc5790df3234431546f784c60b8a354c3890e8a0b1c3ae460993de1aa442886088deb258c1c446f38e422d2c45a838912c6266210ec21d17191bc632786ef941e275a35cc85f04aa0b9235bcacb15a62e5c20e84c28d6b1e4c62687948d6724ac4968ba88d532e1c17384110d4f217c34dc69318761a4233ecb8f0cfa00f45c380a1007e2e2c02580410056009c0148bcd172a1a6c2b98579173a27bc4ae86970d26193c2088a0b11a2277234dcbcd0cfa00ac014824705c51a5e42f85ee8d1f2e2c3ae8c4d0eb51a365ca8b9915be22d45a586350d1725944cc467d807a010401f8b8b170e028431e42cb85960e2233dcb4316922ea233bc4591816116a303cad30c0e30642614637973a093431b467386ba0e3232ecb95134231c44cd464586de0e32321c18d09ce087a320c91d18ca246a31fc62b173918f65c388510c11181e5658ad30c0e2e5a31dc89f165a299a31ccc470c7116262c48b928c731c141c488cf112a23e231bc53b0a5518d65cc85a508c518ae4ae8a0513b9189e4b4838882eb05d43898b96815302a45c7462586360bb2311c41d0846118c5ce45278a4e2e72306c8cf0c17224c47c4609970e27bc32d86928c0f10542634605871a168c45389228c072e5c22a845d018a120c1c545ff971a063427384048bfb2e2c2e287a30ec917ee4cc8349133d17e61d387cd0e061bf22fbc18d08e117d63db87bd0b0d17ce17c825505d117c65c687210f2517be12382ec8bdb2e5445889988bd30bb460382e68ba72684631899e8b9f2e545a589491331172639e857e8b732b7c57085b3842e2e322d8cb5d16562b445ba45af8fea168a2d6c85510b62ea22d5c91f18c2248a2d4cb9d163631cc58b45a7970e027417c80fa8b4b28ec51e83888b4724bc494838c8b4315cc13481d105c516765a58b9c8b370d0c1c48a41147a28c45ce8b970a7214922ccc5c5125e23f22cbc697170d165621485570a45164e4ff8a07175116462ac8b8e8b0f26a42c3458d93d227845d4458b97322d144558aab152116262b0897d0b0f26b41c645838d362e1a2c0c0a7054915fe3908a3d0df915ee5c6879d18961e5a2bac12d025e0e2a2b6cb3f166614aa2b3cb4b172915965c782af17d60aaa2b1c42314722e5a2b0cb9312f20d744be455f8e422e3c2ab8b988a370ed41d983868a2f412482c440f881e3a8228ac40f1d3d143e2078e9c8a1b103c74d4507881e3a621dfc3bf1b6914061df8db289ff0efc6d844fd877e36ba27dc3bf1b5906460c88da689f306446d244f38322368a26dc1911b4112fe0c88d9e87930f246c444b78792361a25ac3c91b0912be1e48d82895b0f246c044a9801635e2253c4031a4112862018d1e893f100c68e449d8806346a24dc3cf19fd0fbe1f78cee89330fbc67643f187e2)) (q (ReplayFast.packedGroup 6 0x1394339467d89822e6a33cc29b05621b02322d0010772400a08ec029005600f45c3803f17161f5c0d08019009601040168027071e19145c58b8700061924406811d17162e1c33c86070e5119e65c5873f064a178c40688670c9a1c5c3948b9b172a1f7457389ef0cf9047608e8607065904763478b8b173620342f1832d023a1e7c32e870b172e10543f1875306260c643ca411d901a0cb45cd85e3023a1a2c573867d0cf219fc3f1831506321afa345c80d065a2e545cd85e30d1630644f7867c8c8b00fc5c5803d170e00ac01486451022217c3558696902300a4013804b0032192401e8b87008227bc34d47d790a2217c34b86aa8e2b27bc38a411d901a0a6c3eb811d0fc51f762f1880d10ce193438b838d114e168c46889268e532034196471785360ac436346ab98060b92345c38d114e19041d184c0865b2e543458633065919265c483150251191601f8b8b007a010431e46078c0e2e6a196cb9517321a2c56f88b51696169431a8a990e421c7c37a89a305970a8c32241a1803200fc01e804b009a0104015802d004e00a41c78729171a1ae45c58b8700060b2c5c686ab171a000c1898b8717162e3435c87170e622e64406821d0b6616e40c781a1074627bc3ee82b10c920cb432088b517291aae18987e285972e741e689ef0596063410c84e717350b2e5c6831317322e745c38b8b171a1c5c406821d0b661bdc2dc818f0746193440f87dd17260ac41db8b950d560b2a394c029005600f45c3803f17162e3438b8027009600640208b8d0d722e1c4f7869a8d530c4c37b44f78e6a2e2c165865d063a0e3427b88910d511aae45a86aa85972e645ce8b95116a0b2c40d83ff17362a442ac872885972e545cc873517160c741c685d309ee204c44882cb07121d143ae43b7876e1d0e46889da8e6f3f447e98ab115660e3208bcb95116a2d2c08b464997322b1c5688ad31736130c2708a3f0c911cc65c6818d0432139c5cd471790a20c4c34b46b997121ade18f81288d571a8432046a782522e22306c8510d710a561c68899130104665ca8a090ba500665c78295023200fc5c58041007a00ac01680290d4e0f3408c8029004e012c00c81230bc600b4015803f17160e3c01e8041052a1a9c5cd8607170e02a44f7860d173a02a45c387dd0d6e02a4355868a8d6f283c38b460d8fc62f3418c8723142a2e52304c7351716187430b860d113218241c683890f3e1cf43b046098e6a1874304412397122f3409146a7852e02a45c387e3179a2e242f1861106321c8a308ca151729182630b860d11320e2437f838c852f2e1c4f78b8b10a21cfc1928610852b00a4013802b007a0104025803f171600643048b8713de0a5c14a8b8e879b1adc5cd40a981520f345c444f19e523cfa14acb87179a0a545c486a705c910e67ca83af1f2d0a768118810852f00f4020803f0c7a2e2a08ccb9b0e862e742b98027005a00645c68743173a00fc01e804b009a0104015802900060e3c411883d052e2e2c5ce86b7170e27bc42887dd0562234447d85a3064a046441086f082332e2c5ce86b710a20c943a2865d07fe234447d8a0f103e2e4c32683cd0e6a13c408c87230e6e242c5c78119171621441e68b9d171a0a54150829d0432139c40d8731087220e2278cb8d043a16cc5f484f1067a0e2414289da852f0a5c5c7483d9712048c5e68b8e907728545ca4839982614aa41bc41d0a490cf65cc88af067a0d0a40fcb8b10a21cd430688990c3a185c40f48239716064c3048b890635206e1ff865d06851d0e3a180290032009c025881b142a2e5240fc389071a1d1419247438e862e6a14bcb8d0626087414b82e28e870e3c014802700560134025801910362e341e68b8f0e860c4a38ac64f11a2276c63986f08c932e1c3ee86cf0d9a2e643248714865b1cd439b832d064e0ffc1c6481b9712048c5e68b8e9033196c5b488d113ad204e3ec87e506851c9e393902c90231c9c815471588de1c523c7c78f172502ae54f8a9d175100665cd80ab101a006401e8b870e5d203650d8b94900f193c34a48058e7a1c842fc47f1955a2ea23f7cb6316f91fa65a38b411751046e20b80b280330064055803d005600a408d459f90ce21cc37b8b8e86872a545cc42cb86860b2a08dcb87079a046c38b859f10e61f8a39cc7390d811f961b2836d11ed1dee5c5876d0ef61d7a3f1c2e717fe0b8a3eecb8710a2193434a47d9868a0d1c47b47d78e2e167c4398b8f048e0b8a39ccc2d0d85101e1aa84068e632e645c5885110de19741ff87230e6e1ca454a8911121623ea394cb9d0872148c600852c8e2b2e645c388510c9a192434a82b10d9a1b3c1c68ba911522d045558a988cfb1cd41c6889b172e19ce20a84c08c932d945a3886d16f911be2378b9917521ca45568a9688df2e641938a8f155a11ba314cb9911520c9c5478aab08df2d1c5d4440791462e5a192cb8b0ebe0c943ae43ff88de2e2a193c32717310cb65cc88a906ca0c9e5488c791529006600c8b9a863b0af433940b1865a0c9c3ad4019805a00ac01f8b8b004e013401e8b870156046c1e68629173a1adc4f78b9514362e340208649063a1c8c33e80ab02360f345ca8a1b0c92003400d80ad0162006420381a307fd19ce339838c8cfb245448688fa8cbb1cc45c546498056009c02680ab0236003400d83cd015a) (q (ReplayFast.packedGroup 6 0x44c2508d491ac2002c6bd4985878a370a1e3cdd71baa26146e283c71b8d26161f78d9509f2140425bc3c51b810fbe25b8985093e35841f784a11a9526166bb849f1ab635446a98d751ad22f746b3449f87de351c6a2840b07e30f2c69543ef8796126c69843cb893e26144c583ef07e226041e5498b87ba33f24c2c9171a1926064c08b891996179466649819996018c66649779d0e001c74449759d820014761496d9d9e237476840419f1601047c4495992b22e5c7f78acd1fd925667f684d71fdd064e0c990190a82405a0c9cb970326406429e90168327064c5ce4943a0720ef481d44a7a082002482144a1893634d425389170802344224dc4a112860f7424d4943922e343a1eeccf707ba2e1c04f8cf8927f2e5475988b71d690a961528b8e927b13dc1c488d913a524d65cb84150c05245e68380a91a111b9e6b38d690dda1b9c1c642179dfe3c4c78a8f051e0e3be46088ef08427235c4f785bd11f102f65c68213017a085a48ac5c713de1cd2489c5c10ec9243e38f879892172e5c1a5834514c9242644c8900920b23ec48085c5068a0e3247ac61b0fe5232e5588a98919324d41c648c7831e02a4152448d9fa212347e948c5971a1e5c3c988c384de0e32460cb9714d6317453648bf97120a8c16186bc917b22cc3fb86b2917725dc5c948b9848a2e9a3c9cb8d0f260c843cb48b38ff61ffc2d142af855e2e3a29ec53d114715045cb45298a522e72446c8670d751d7e3af8b8a8a832cc42a08b9c91172e2435f884511131b2c1c648878492092c1c34885916a268a34cc699170d220e5e5827e91030ad40b582808a8b151415c827c90ff062c15245e78496022a0b0c2b50492058414040638bce018c5c6487b972e135420f845490f3120c242838a90ef034c06a838690eb10dc21a838690e7134426c8ba690df24f44a1838c90d72e4c44f89e712a22cb441d484f972625f462e897e908b2e2435f829f0d7520ee4bc8b92903f14e420e852e9033299c5cb42cb972a268c16589988fdf0ad415640bf854a0aac05f87e9856e0e2a375c09d01ed1ba637486eb17511f5e5518a9f153a2a841c686e30dca2ea23eacfd1154a3f4a3e2c9db188627723e0c27b178a09fa26bc4d717351efe0b686768f271e4c5c647bd9736132460784c28eaf28045068ba88e632da44b5866f13a5158e2b1867c86ab2e4c1f5854306aa0f42386cb8f0a42144c152467f8c2e1a4a313c7c10f7a2ea2306c7bf0f8a2ea227bc96b0c4d00f65a58b990bfe2e3a00cc03d173a00642b98b9a868323541c4429792d20a5a19ec341052f23544ea42198caa25ac4ea4193a02e40643ab8b35172504763cd8c2d0f3100f65cd8019007a15e45c38b9513de1be2020ca0b172900fe4ae8b94805726f44db838c804f2f9c10c4019807e2e2c01e8b8700960104001802b005a009c014838f003204740938297173a0f343068193067a2e1c3478b9d13de2e2c41d86090cfe2e4c385853f04aa2e5c3278b9b083a0edc292433d805a00ac14b8b9d171a20345cc8b8d005200b4015803d008200fc013804b003204740938297009a000c1c7833d15c216e410c8be7171d0cf65c68b8f17162e741e68b870c1a064c33f865d13de1cd41ff833d064a07b441d881f0fd22e4c61d83b70d521d141c4827109ed1a6e4ce8b948cff2e1c4f78818852f0a5c5c7446f8b4623ea14bc29708dd18a6508867e8c0f37cc704432d9c7a0aec71f4297807a010401480270096006408e8127005a2e1c4f7802b007e2e2c3eb869b0bc60cb4303868f052e1f8c189887310321e7c32e870b0f2a2e5c57384c0865b00a4013804b003204740938003071e0cb2308c73d0be10cb6308832c88df00a4013804b00320474093803f009a010401e8003005600b43868b8f1716181c5cc8b8713de1fa423786a30fa911be5c389ef171a1fa43648ac715a2181c5cd8ad30986158c5cc84c515c213b436686cf0e6211bc5c68629031e0874189446f871a1384189821d031e11bc50e87ee8fd32e1c3eb864f0d291cc636686cf0fd11c36026803f0056012c0148027007a010400c838f005a04743868b8f024e2e1c5c587d70e620ffc192865d13de1a6c5c68735067a211413883890e8a0c4c3f148458e621f545cc481f903e0c4c3f147d5972a257450a85ea8e1b00a4013804b00320474093803d007e2e2c0268041000600ac5c78b8713de1f5c398869b17320c745ca8b4b12ba1c3461c829b108a268a386cb95142a1f52324cb951696258c45881a1934630e44ce4127824e2e2208ec019007e2e2c01e8b8700960104015802d004e00a408e8b9d079a18340d0868f109e0c94384870d0e161cfc5cb87e3173614ec12a841d0a5619240c980a104f60a345c746498c922e3a427c84f171d06860d08b8e909f2e2c5ce83cd170e18344f788190c9121163ec838c90832e6c21484e50cf920fe4c08b92907b2b8c2604637883a18da411c34111aa276a410c8b515be1902406c82117350cf65cc833d112a2b8440648218852206e273867c90332e1c468864f11f61a5436485a286830cec1a088f8902719544b589da90232e2c3cf873d0dfe1d82406c4c1172d1f764f78818823b04745c747299526318454b40b181622e2a38bcb89063604a234bc7450d171c1437e467f90e21fba260cb9b0982305c26246739736) (ReplayFast.packedGroup 6 0x143621c8f9c89ff13fc0208f8c89ff10e47cc44fd89fa13fc49f8ebe89ff25d476644fd92da3b6a279c4f309fa24fc75e44fd92ea3b2a279c96d1db1136e26d84f3127e3aea279c9751d91136e4b68ed6895f12bc26d893f1d71136e4ba8ec6895f25b476a440f881e12bc33a8e84895f25dc749449d8a2a127433a8e82893b25dc74844998a1e126433a8e80893325dc74744918a1a124433a8e7e892325dc746442f885e13fc1008d9309e510be1e28dbe8813102427e84db095e3642204c3c51b790f7624e891707ba126420484911301108e2178b99084628cc5cb46bf9fee12847fc4609942e2e522accc350c11132e5c48b8d10ca1afc19b8794898b155c2ac8885173102fe05f8b8e81732e6c5b584c50996074c05c45e78742029c2f3415d874e071c0c3815c95070bdc0b8827e91972e6445488ca911f000446c88af111d244e0df83ce921f2e343cf890e81170e84048808a91070e9c20d816702b922065c587a312251fbe1d080cb014e022a3ebc2b502d6220c440468b874e1a2a3dfc3a10bcd1ba65cb84850f7d19fe5c781810fdd194e54e8a9f0dd21f5a314cb870ca619fa004c0090c5118463088b8c8c471054311444b88962e2a540c2f90bdd104e002841294ff2e745978a35162915fe1d3857e8b930e9c2e445958b2a2e721f8c36506da0fc43f241298f5a08ec6b48d670dae1b444a78147170d013e5c4804f007204a234acb870d2a30d42c14a7d93aa31044ee4a7b85ca2fcc17440ad80e202a405641238246049a33cc679171117ee2fd8b948cef19dc5cb4805947a2012064c3a901911e5e3cb8b8c8f3b1e745c6452b8a562e72291c523173914b62968b9c88e311c45cc487d800e21f23ccc79917191e6e3cd8b8c8ecb1d945c543d387a62e4a53cc001111d29d61dc8aee94d329a45cb4a7395222e62537ca99173129b65498b9887770eec5ad48cd800a2332535ca8f1731299e54b8b988b0b0ef42c240fb81f62e1a349c693170d1a463488b8694cb1a545c346478752191a4bfc97f172526864d08b949337266c5ca49a393462e524bdc97b17250d36000834c92fb25f45c9460180061802515c3af1455115622a8b96948b0e9c0ae43d187a22e4a1eac3d517250f5e1eb8b9287b70f6c5c943d987b22e4a39dc3ad0e75290e1d0808a81eb03d45c340ff81fe2e1a07bc0f7170d03e607c8b8681fb03f45c3403b871e00ea1bec00506f9117622e8b9688a7114c5cb445988b22e5a22bc457172d116e22d8b96948311cc5cc447b88f62e6223cc479173111de23b8b98835b0eb40d645038772140a10ac2151719081e1038b8a80f3000c03c4205840a2e2a264c4c91735130e2618b9a898f131c5cd4a3f898a2e6a37ec3a70df90aa61548b8e85570aac5c742a7854e2e3a156c2ad171d28e62658b9a945329ac5cb4a2794da2e5a3b0c76117151d6e3ad8b8a8ec71d8c5c5475d8eba2e2a512ca6f172d288e1de8b74933f267c5ca499993322e5250fcb171739286e58d8b9c943300245be4a1396262e72508ca65172d278658e8b9c8d8b2c645ce46c3962a2e72090c1211711047e08f8b888a4b14945ce46c18d822e222e9c5d31729183e1d0860e8d7b1b145c446bb8d762e222e6c6c3171112d635e8b88891f1afc5c444898912123c5d343f198ce23f2023c0470b9a2e2a100c4b5040235c46b98d691ace044c4f082011ae2044c6b38d691ae61b445c48d531aae35041f88d2501ba349a4f0cb87026a2e246a88d571a820fc424fcd250cda349a100c9e1093e354c6a88201093e354450989e114220fc46a18d29093a245c1ee8499081226042488cbb177a32f2509c49f1aa227845c38d3d1a8228441f842019a76350410083f0942334940688d269417091c503c31505dd00ae7ac802b1eb507fe0ff8b8a940727ac32d846694030dfc1c083868b9f2e5445a85ce93f72e340e38187080927d64e98c6713b112a65cd84c9098e2dbc25446439bda1e9c6f7463b8c762e5a2c7ca0f11a2248a210c421070d014600485710b1d012602880490c8504960928b888b6b0e3c46985e10b6911365c6879f089927065c6857b0f261e8c1c649bf937e27045d449819302333a24fc49f1ab5064e0c9901c93d3064c80d49e1893e35721eec3dd19f5245e48b8d0a92f32e4c44f89f912f127163ca8b8c935f09f45f2828081c705bc071827e933b2e6c26a84a1082a13224c6cf59135e3d6a4c5c9ef052e275446b8388930b23744ea494f8f66090c1c68909800a0e2a33ace7b063239e22f2ce4d1c5238c2274cf0512623c1a254c8dd13a5128657084e9173102d60c68478811f02d4047840480c7018c2f28b888937168c484838c8437086c5c6447596562c945d4440b9356269c5d44403837e0bdc17544018b7e23e218cc319171d0f3e17e82e484d70bf4172826984d609a41c343c9837e0b921e3c1730f810efe11e825b11ed0ec61f389af1725064623a8b9882eb0e3c2da417382e605d45c5410792a6253c1c441039e0a0ec478340df93ae31b44e9400b878e26141df819107de36641e484a10936002c1e78401080635e46b38d7b1a4a102c0818d271a4a35a46b38cf719f2037c33a8b86820733fc68981071a4e34946b48d671a0e3424081869f1711041e6908d0f1a3e34d46a481071abd126e24d8d2f0952044c6a244a18952)))) (q (q (ReplayFast.packedGroup 6 0x2e2418d811e99433d447b2408d811a290a64fc31b193b0724171436389ca28e21a6c3630699326e5ca88a713460dac4924c99862a1bda64bc5a3071a325645389248b332b2c2cc4c939f6e32467e48fd8991f0ec41c54c8d966214543938a95096e0a742804c8b88fe2e9a644c3151711321e39e87410711321670d8e3096f32de45cd4905925e07640f487490bb6247c5cd8ae70ea628e40df8b8b15a62412641c8fb18b223f2604cb9b09ce3022640c8e70e9131fe2f1882098fb0a8c2628b8e98f72b2c5c54c6d8c3e260a632cb950b0e0e3445389a298c32e1c2e188fb13ca096c619869898bb18543074bef85c62fbc1744c538d7a30e42474c51913e090647c824112010a565c985890b0e187c14a4c4d8b861b2c34c4c458b0e0e3444c897e98832e6c0df8c3f973613543de4c2597121b2431886c098472e7412a8c218a7e149260fcb93113e2cf441d4bdb97b62e6a60cc5c7159623e260ac6330c1d302e5c389f70b8e2e1c31088590d2530265cd81c90cf9301e2eb879704ae123a5edc1c909de19f217ac2f5061e0ba2451c85117b5153e2a788a298032e4c30f8baa93cb096c1208a6492f32e1c364861b0b2d24de5cb8b83174523265c98b3d12f1200e4f289f301551fe63fc87fd100224da3fcc7f91002200c3fe88c9175124de49b838c97ff1284277891a97e72e5c5138b83047a2fb612b875a97cf0aa45f382aa97d30e245e4817497c71c3c5608a1097bb21245edc73f10852f665c38045029a03e25bdc53916f52f560da881a82a31284272891a829f05440a78ba6979f16f40ba4bc98e9a1d2c1c44bc383760e1a5dfcb8d15b21e943cb4bbd908a123c12d8b828e531ca45cc4bb986260bba462c91b123e0d1c4624bb78e8e1d141c44bb585860b1443e4bb38b7e05d25d8c0430dd52ebe5c98619167a2eaa5d6c669170e212c364861b13de165a5d5cb93113e16c25d2c38d0b4622a44924ba3972e2894513889b0e1e0e325d0ca2706ca20625cfca2f14620e225c8c89514f115062a085390d892e1612f815c910f0e1c443815c97072a84551838c9703108c20a8429172e2cbc3614b7d8a122dea050c0a1170d009e5c680270b652dee2a086c296f3130c5fa8a388843107c21046eb970e0c143754b77973a14fc12e85288de71bcc5ce4b7584ce09941c34b7386a20d325b8c187148910c62198431070d2db6110822507152d9604e83d28a9b0c4c17e81b105dd15062a0854d172d2d7e330860e93f30fdc4fc8b9296b730a45c3804713e2279c07b809d17252d6651a8a3707112d5e51a885b915a29e22d8cb9313ce20ea1dec9ed077a216c2d84b55970e03fc5e380f896a72e1c0a38b4d813203ea5a0cfb11f8d2cfe7d88fc289ff3e947c084fe966b3d747b74aa79e663d3a548cf331e912a3e7858f209513124477a4a859dc23bd24b6cee11df519d633a896c9467390c72c4a219c86397a34bc6971c59285e70b8e2c9303385c71944fb89f638221e2c3c51bc925de6e58de492eb0f146ef49599b96377a49fc93f15223cd249fc507151e3c8a283c4af12ee3c32257c49112ea3bda248c93f092212bc2838eaa927f24fc7714491929e12445448e70929f250c5428e5a9287245c5198e44922f1a5c50b8e2e8d2f1a5c4c08e188d2f13ec4ac8e0a89f712fc27d8df4897f0f1425f8de087fb0e84009851b07f90f1625683c51b9919163d6823b129d065e3a58a31074e1c84383819688fb259430a83a10f9e18cc23e45d1874e28dc3e886968afb28842e843598afa0d620bcc57d02f10f2e1e58aa688130f2c6ab8409128635ba256c3cb095a245c6ac41938c8a064a549ca9303252a5e3228a9696632a4c54b4b2b9f9a3f7a58ecfcf1fb92c6e7e68fdc96333eac7de4b179f563eea58acf790a192c4e7ab8f6a96233d547b54b0f9eae3da257ecf551ed12bee7948f4095ef3cac79f4aef9e023c5a576cf031e2d2bae7818f1895d313f4776440f9cca103a571ce67081d2b4671c8e4e958738ec7284ab99c22388a005c00b1c012aae0058dfe954f355c25643cb954e0f2c6964aa79a52350a253d031094d140681784a689f340c481a44b7a05e40d2100c2011bd110be1008de6801708040058dea87df10bc6e74201954e12dc28084f904020fbc6cb4aa7885e374a54cc42f1ba1129e81984a68e4f40943934193a02a064a54bd013032527a680889e8952b403c4f446459fd61912549cfe90c891e567f387948a2b3f943ca450f9fc61452286cf870a1d10e67c2850c80833e0c21c80411f1d10e621c8f9a95233c7c547cf0912ef3bcc4bac93f1dbd13f675884fc89e73abc27944db9d5a136a4b6cea9095d24fe283896d12ea3a9c49f8eb692eb25d4762496d92da3b4a207ce77081d127673a849c893339cc24c46759cde1242283ca890a0e25dc73686751cf925de4bb8e8a9513395c542ce41146738ac50bce151303381c4accdf109f7377425fc3c51b9112b66b68408878b250c1e284fb097e363c6b584ac878b0f146dd49439aaa245e6948d3e87bb32f41ee451799760f72253c517094e250c81f44a7894e411a28bc517122e250c81e4917894e4112322c6451ffe25647fa46458c8a40223cac7951ffa25647f947958c8a401a28ac5151ff625647f845158c8a4012287c50f00823e4a287c4391f3d143628680411f21) (ReplayFast.packedGroup 6 0x2212690cb9707122d646904dcd93e2279c1e94dcb8ce219bc1a04dc98712169445888d514f1370e5048b949b8301546dfc31f080918f65c385c70c7936f65168dbb96962c7a666c65b0cd233345c340d181a219b45c44db989d23c3a120c90104820dac1c64db78cc6305267acb9d1b1e2e544ae86c484872e344328cf4847737b46f7823b04860e2a444c6c9111136d646889ef13ad36ce13c80c304f936c62f1848e9b5f04c40998ba69b5b219c5ee4837973a14e441b4dab970e19442cb4da98af215cc3614b77973a36a421b8b7710e936a65ce853f0a5614b412c851a96ef146c5bb43f787ee23443e24da7822612b46948d509b4b14ec67e4da38cca1d1c6d0c5df1765344e29f83d2996b283c33489d2991b27c430489dc986b2d645c84b1597262ccc6894a99880e351c53c497b95b224b466046bf972630d44bd43ef8d7e376c5c68b8b1b8e337c1f78de31bed145e28b8c8c9527145c54949fd93fa2c5227fccb513fa13fa287c5170a1d01064fe80408ceb1afc54c4491991619d21eec6bf19160f742488efa89b7322c26d49438d7e0f744a18e5e89e7322c2794ae999162ba2217c6bf085d367e35f83ee878b0f7435f83c484031afc100493f87ba322c35f893f1e9112be35f8c8b07ba12ba544c3dd0d7e322c54446978d7e0f7434b49178d7e0f7448b450787ba1afc64585071e4125d61ee86bf12e9253e35f83dd129d36761ee86bf1286396227dc6bf07ba13ea25fc6bf07ba12fa256c6bf07ba12b2089c6bf07ba044a55cc00b15712cc628b8b308327145c0c94a978a2e2a5a3cac5170f29145628b8514963332d458c4b17996a2c5a21cc9fd087114364fe8f7b0a19366e65a8fa6914332d47d444079142101c5c94d99831629126cbc31515013656331896b13a5364e5cb838b10f20d4c22b4d9183fe01341024d8f996e2e526c6cb991b1706341564d89882a2e626c3c1d103a60e1a6c2c4c717ee28e26c1c32d1c9536065c481eb0bae222a3fec8010ffa0e326bfcb99071a2e0c45483429afb2e2c17e81bf03fd2b86570867c977703f45dd80fa9af722bc6634c5992f631644be4d7997161d94623875e97eb08545fa821c9aef2e6c27781cd0cf935d62f18adf12350b3671e82cd1c7d35ce5c9809d0a960f4253dc2f914f51b466b486d11acd35c65c18a2d0e5135be0b9871105011e765c688670f3935b65168b83144d35ae2bc89d895572d6455583889acb07246b1c31305d5358644e838c9abf21643ae4d5d9fa234bc7e94d5b862a033c1744d5987ba1afc25f860709f6190c6ed4d57940a277a6aac09d013e20ea6a7c8d713ce27525e2cb8701f22f1407e4cd799ae2e526a6c097056e0a02678c54b19e1352e18982ec9a933be476e8ee49a8b1c9c54a829d1a89351e46788d30711350e55284971731339e428809d170d2aae5cb8b2d112e2062005c6bf1556339c6ec8cb91a86002a673c42f001532e666f8dc4996b2e6c7d084231f451afe6c581731b19145e35f8b9a87bb0f746738b870b96145a645cc8b19722e4a4fecf7f1efa32d44fe8b869a8b40dc2534d4387de0802622cc451725350627284cc9a7f199c2ee8bb29a732e1c06a82fd008603da69bc6431b8d34d627284709a672e2c02184d502e207fa698c1bd1a35014e0298019007534be5608abf071934b61f983f5174d34ae4f88a7c97c72f8c5cb48a58cce17740ba48919122229453c4d299ad204d46b3434b8696299a691cb970e1e348644a88189a3f2e24076c6630cce0e22074c0ed01d20f4a02ec05d1a350d761ae8345134534761b583471345346e021803a9a3327c44ed4d178d82084435d4c33970e1b2c2e18c4d1866299268ac6cd0d9e2ea2626cc4d170d344e5c988a10c4220ea61acc35107d34465c4838d0bb2222a687c4e70999343645a8a9a9a17072418d87e2959b2b346834d0997162b2c388868e9a0f135c5cb49c591f60d6c47c46b58d6a2e3236acb8d0f3e1c7c4e2434b869629aa369c6d50da62ea2682cb9b037e13542614d0381c20e2a657c5a3195d34062d1838d11362402656ccad120133fe250891e95a724bc56943ab87560e2a67ec5570a5d33ee5c5879f0e12112c615876499f3133c5d34c9d8626327267bc79f07190a8e4cc8c9b13460a8c1c64cf58f421e5a679cfd91fb61df47df8fc499e302746684cef85620a6c25a4ced9f8a3f52204cded046e37ba1e5c6431bb62562089c3cb02261022675c44708f133a602385c701ed339e28b804707b933967728ef899c737b43dd8dee99c33f445608fd2809703ec02580f699bf37b41148dee99bb2e542c381a10ba622ac318838c99b718cc1c4479b971a1c7c533832f0f3506860d08b94981b2e640c88c0d08f133665c587090f761d8a66bc9ad0c62267a5bfcfb31f890d5e5c988a116fe0d5a66ac4b70a01334e6f687b31bdd33460b88278999f14ec2974ccd825e2e22665c17108b5332641f82bd1075331e4498a78998b097c13083869987094412983869983247c62f8920997f176448f4ad38b8a2b4c6414cbd9e5e3cda65dcded0f5a37ba65ccea3080e3a9265bcb4b0aba2e6265acf7d13f23dfa645cea311423a92240c481191532ce4d182a3133132c637f86fc995f0e3424d8899195b30ac47f4cab8bc62e22654cd691ace329e0a3814d0715329637e83889947)) (q (ReplayFast.packedGroup 6 0x30865ce851b18410d8e214836280bb070c02e4a69972e29a462d8a268c6f18dc5ce4eef971a06d420246618cc219941c44227844e088c5d34eed8c2e183a040c38b0fd2026c03dc081010a01ec0644eeb9b8e25dc5c58df71bf2337c6ec89588d572e3418c831519561e5a173c6ab05cd3ba617b8cc305c93b8e18584f713a52ee61238bb89dc3193442145ed972a258c2f64edf9d0e3b6e7b08f63131a3d1454849b185f221dc172473393621cca76ccb8b0f3e1c2c3b148b7916e2e5276bc09d04f1259e4b38b949dab227435f4ed3972a161c1c688ab13453b4644a8c189ac32e1c30e86c90d3102865cb8b2d170635b4050870b1ac12f2e13f8bcb05013b3e4ae8a0913a53aae2a485849c730b945eb82ea9bfb36cc1c54db796720eea561cac31c5238d26cdcb97165e20626c6ca6505621a4a6a5c2f9191709541774b5784c6356a308cb8d15be184258bcb170af22e6a58bcb6905c927f60e48d4a89af135c5cb48a193fa2282286c50d1141136e2868b168933126426d442f885e37ea58cc2011bf922864508b1889fb22847dc404180823d747b944f389e6322c27e8eee90bf13cc775466d89e63ba2020c0411b3510e67bb84388ca303743288b888abb15745c7430b81ba19b45c44307860e2e2c185885f170d19ae06e866b17110ce619c8b569b1307a47554c5798ae38e261ac1b7186935c66b88b989adb35b45cb4aab95562e5a3cdc79b173136064a286191b6d260e4fb898296cb2e4c2a58b6499eb155c67a4cb7971e2d2c65b8d8c9a7f1d0469f40cd83d2360202ec0cd00b92b9e5cd8ae715be362451c4d7b919e35ea366c64d10c61b342474bd597aa2e6a6f2c96316ad02d65cc855701690ff600683fc8367016c0d94d8592be36da2dac9691bc9124e2df85b4891b3f447e9848d0925128e25284a298b331645c94bf597ea2e32698c0d51a6111ce6c28b9a82f72e640ab817b08e52d7e3e4862d0c262d7a29ec5770a7a2bd429449778cea25da766c9eb0c9e27625a6cb4d170d36a66d48b9a9d971b14764c579173504965c480a502493b1e18a8b8e9d8b2d2c4f04ddd96d23772761cb330d893b06215842d070d3afe3e586c2910b2e54155856517322d444424ebd973a21d42924ebb973a15cc29249838c42260a75cc5c311fd3ade5968b9c9307227c59e89829d6b22d45cc4eb3837e2e2a758c8dd13ce276a32fcb4b0b51035e4ed87c505ce197c06b8b869d5f3dd421c4eab9d562e5a4a5cb95129618cc2e94ead85f60bc45d34eab97061c3c5344ea98e0e1bf2753cb8f0626061c1574ea597322a844558a6c9d471e8c3cc4ea18e3632c226bc45708ba05cc26b875c9d3f098c67e4e9d84aa3a6e17c827c9d3303f45e980f4884b109421383869d2f2e2402d87169d2b036406d83869d27227c60c4e9193fa2c5a0d9c0cd0366346a747c7d517313a3625f84fb0c0e337c6ec4e839d062e544c68b929d1727ac4ec4bc1971204945e086a680f701ec03e827c9d133d84743cd9b1ee20102742cab71fa52f9e4f38984847337b411c8dee810f2f9c5c74085810a022413e40818102021c13e40bf8046006c5c78315017d309e5c38597184e1a6267bc7a319ed3a0e7ac83ed1eb53a0601180211ad2359c6548139170e1b445c44e7f9cf627d45028b9498231df439b8b98966b3c146088f0689ff2cd427f4e7d93a639ee4b08b949cf337741a0c8d70681247e50785e3123d288e5c681c9144532565028c949cef2e2450786ba9b4f2e64242818518190346068865f1a4e044c6a98d510da2033c69d84ac81a32e1c69e80d11a4e369a73acb89062a04920dec1b9037a0e1a5ddcbbb170d39ce2408145029621e2586cb07161a29f2041c279010609fa738ce311c8d357e5c585c71abd0a0e2a5809d050539be5c38d3d1b4d324e4508c929cdb283c5c44c3d88c230f43154209808a08941044e6793ba30f44e947e9856a1fa2732cb87019e169a72fc47102b611e272dcb970e16206272cc95b12be0e2249acb970a960d4c49a4489826204cc24485749a9f19a47294cf989a633e214bc9e712a2353c14b83889caf0bac5e982e29ca7257450489f49ca3091c2a247398e722e22727cb8710b2390a726c609007e27d2722c5e10e8216ec0ba449389262e9a2dac7410b69390e5c389ef0b8e2992720c95113d627523fece3d0ffa38fa6ddc5a51b7537c606580cd070d128e24384a317320e2c5588df09c773d947ec8f751f9210e4564c8a11f6d288e2778404909b21345648a229c730a5c4ea88d70e5538ce04e886a9c5f34bc5c18b991c5b062c6064e2b8c3a0e32711cb9909ce11c2552cb9909ce11e224ac495154a2e6270cc4d51715385e338866f071138565c9835307b52f4668e87488b63027404f85b08243047c5e881209c1702a44cc4e0993e2279c1eb4e07940a26625e3c4a109ca2e645a58a6e87b72e4c1ed8bc707a938061a9838a988f311c5cb4dff973229bc6258a6c9beb015c09140a1972e2cb45168c46813f027c0504df39a5e000c1c54dc19b822e32623ca69188e28920c4c18908e137c6001838c9bd722c453c4de9965e2c7a6f3c461140a236c49e4821940a20826f2ca351ba92f365c782ad179a0aa26f0c1651bbf0c1413c4ddd8cb627bc4ea4dd782d211526eac8d51721374e18582789ba32b7c2314dcf940a) (q (ReplayFast.packedGroup 6 0x354436884be855f1fa4157449f81ba12b473740dd9a4a349c24f80dd17110d9670e8e310ac10d161a283651bfd3f9e2f18a15124d3f9650789269fc725145ca4fdf8cda3bf245dcb9313ee188445d4fdd8a72107441b8c050a593f3e4b0883699972e5c26a8cca9f9b39544174fc7813e09e27e1c7c70f920e227dec87712253eee0b7827a895b12b408986d11aa53ee62de88d713de23fa7dbcb9b083a15cc6204fb19726279c41f4d3f91ae34fa7d5cb970a9613540b88f770842116a7d4c9cb13a21aea7d3cdaf029e123a533c1c91771238e47188e50d250d0e1a18c6314cd3e9617b825507913e8e5cb838b06a6180a7d0cb87025e3e2a7cfc659179d3e7624c8e471cb91466290851905c93e6e063838a9f333a1c7d945ef85ee17ba7c9cf9314253e5e0b384549f2b2e4c3108f949107062c441449996321262248cb190921127658c849c95c72c64571440f9632103a257cb19095d2a2658c8a888a0f2c642834f9597262ccc41d4f9398aa27824efc64f13de277a7c8c70f111133fe2728cfe9f1f283c46245378a6e16127c6c57312093e2e5c3804516a93e265cd8429098d0cc65348ba106620e327c3cb9b082a01ce26a84c680df01bc03982a49f0b018c2ee84049eff0bdc5dc4f7d93ae3dee63989da8e2b283c38a4c93970e27dc2e3869295ef3b9477f821715d63c9c57b8f3b15fa3d447488f6516363abc64985169eef05c417b8cc3012a09e27a3cb9d16d225745094f458c9a212c4214f31972e05bc242845a990726347a2449b8b46126c2e28c829d47152c13c4df38a9e2cbc13c4c65892a350c1c5442388462e6a5e9c5dd0cad24e65c685db1d4516462c8855714e524166b28bd319391f0e6f687c31bdd1f7e5c685e310ce1e4a30fcf0512723c1a2b0c32d1c8d15666a18df28a17236c2f0891a86c72e645358c7514e509d64f388d10f8904265ca896107662e4c0778109022a054c00085190a42142c2898b9b1e8e2e344f385590ac2027c50288d10df23d243e28b0b16022c1c185827512262e2c64387df171a2e545c989e71e9209d45cd8a0511a21f1418589131716321c37c8b0716022c2c30f83630e2205cc384845515a632ba1b1c3631f0a24147c08c6517121e7c7bf47df85f209e40b9829b1f0a1f7c7c08f7d17111f7e5c68b9b13ce2e5450288d10f8a3d2418589131716321c37c8b0716022c2c7c28c651f021e7c7bf8b8885372e544d6829b133d0d8e5c68b930c32321c2b689e717360d8c79887a30b8a17f47be87df17123dec68f4f3197261864643861f052a1e7c67d87e71e621e7c64388050e3e0e2439d85bf15462acc3b08acd08b93cc65cc8d3509ca063c23d873b1a5e121c5cb4d1f94123e021b1cb9b06c606fc6828b9909862e5c5668f7692fb3f547eb87d51f5e2cfa251c0ed1ca50eae7e88fd31566128a081cf051e0e040c1d546ff965a36f21b1cb9b06c62fc442045618766146408a815310d62e5c68283b310d615645c989e71e8e2e34289850b0a4214645ca896101de042408a815300022e2c50288d10df23d243e28af5160225f42b089ad19ee3e1c0b9845515a6319437f8f311a3d3e1e4f38b95140a23443e28f490df22c1c5858b8b171a2e6c7c280ed17123dfc0e082f91c713e1639e8ea11e9624146574f8398ae1f4470b4f8181da0e2446b89da9eff2e2c7bf830718571d9461587629eff356c5c74f7d971a17f41838d5b171d3cc67988b8e9ef72e6c2bf876117322b341b145598ab22e1a7bcc1eb03de31127a5c57f1e961bf27bbca2d0c7515661d98b9313ce2e6c2908b9512c21be47a4830b1eee2e544b083b31726279c7a4865900022814468881307121be45838b0116162bd47a38b8d1736144c28c8109022a054c6438ea10ab22e540c787211a6a11c448284a1193638aa2accf47171a2e541d98b9313ce1be45858b0712c23d2432c8001140a23444098389190e3a842e38af51736142c07781530dfa1a2c0b9845510f62b3456985590b113dde5c581bf05ee2c5a7bac9e71e913dce66b8c6490a7211c4298ba89ee31c8431a4f6f8bb61e8c3cb4f6b96d2069c0d286711bcd38ae7158b929ed31e843d285929ebf00141c64dad96d21f2c6d64df3892a37ca7aec27f04f60c1c04f86929e9f031422e4c27984e1a441858f4e9eaf18cc35d4f5596d21cac6de4f4f860e0ba2715ce2b0b113b565c989a91da934d669a8b989e972e640c78d34817f029405f4f47971e14642908b9507662e4c7a3896113ce3d226a7cb691a9d3d2650287429e8f2e6c1858c9d16d2279c37c4f4185720acc5d34f3f83961aa279ac0a517813cc60678f309e672e3c15a818517993cc618a85f29e571f343e7838890df3c144378f06991332245f74f239e462e62794c6671d9d3c8e27a85f69e430adc04b8e9c9cd72e744b38a129cd3153c29c8a1a9bf72e3418981c90bfd2c6673583071cd1080658c820117f6378a100c2011bf52fee6f68def1bb62fec6ec44a39fa2128c7e946578cae2f3a78fcb5919493c665cb8711113e3c5e5088c7510313c3612b838c9e17153c59683d68dbb1b5c36e838c9e1309242168d989e070274182827904ef2ff413b4f01806a081a77dc8fd16b6240277bc31905de091c5c74ef582aa05641ec4ef382fa058c1ec4e0993ce27c4704815f07a517de5cc85570bed) (ReplayFast.packedGroup 6 0x250e0b98278819b2e240f580cc8933250c24c50a9970629ba853c7d70a7e0202852c6550cb20e22445c2f704aa0baa35ecb8911121af444550a3925e176c49350a1865e29ca668c53b19a1427e57e8f511d223d94757909d9f7e2e645cb8fad0faa324284dc5871305415630389809e4b07b482a4a338d2e0cb45194cd58a2a143c66a48cd8c661ce244ec8ab113a233216cc2d905ba0a921f7c3ef1c193bae7758e0c9e233c447925099837a281a84bc25f1b3142566b4813d1acd41de6b48d6720ee32a25f0cb9708ba2f8422b4e05916e24820d7c1af1c09424e04c838a95ef3b7457b5091913224a447f5061827e4182499c933092117a600286dc84d3395c2f480d504d1423e0de82e48ff338f43fc8e3ea11b2e6455088a914dd22ce0d788b29f930c7c08f4f078c12328a6bfc1f103d607bc6bf45618ac22e3a782c4fd1f9124ce4f48a328c3f3c14783861f1265422e4578d74a06f40dc3495089971a376c66f8916a10f21dc1e74db99b723c92842cef91e1d420e5c485ef862a17ba840cb8f065a391a83fc043070d05260a48e729cc3398424e4c659fa231947e94df79bee383283ec1b9110541ee0b28d98a0f319146f74f0f9e1e3c9283bc3ad0db941d62228b82a0e72564303507184b209741c3506f93ce29f26cbc0cf1b2d2ff65fe82a68a2f3c4c57e8f271d223cec58d8f510a2d2f7e13d8bdf04f941b63038e1c93d3181c50b429d93d20a72835cee71df141a67878f251e6d38ee6f68def04760ea43d645179c76145a833c0050dcd41967a68e889cbb397424c50638c0e38747184d459d5e2c6c5648fc91fb214546a2506182822e9a212c425199d253e4a7849099232c6c5648c910a2d417e44f8b2d199141767e890211fa5416e3cf870b0ec13dbe7b78b8ca0b319841c485df02e922ce1328e048b5f22cc2d75057819e0be45054dd7972e14ec6eb5025a04a2e5a29ac5510a6a14aa547ca85151d41560ec8b950b0e18c408c412182422e22829c7810af50b0671e82c11c7d41461918a6ea09f02941c54611971a178c308469582d229121a5c34b19ed17062e086cb0d2941361898b8ea09717644f2891ca07f2c6c278903e97cb2f945cb4f73972a28547b95049889a2e341c685d71381411e45581a0a08b2e2c3cf87090ec9410e5c587a30b821d7a820c595173140fe57e8e90a07b196c327903b99322e2281acdd9206a2e3281cca0f13b540de11e8596a06b25d481848978bc205d242dc89710b5307e3108c1e85531fa41545033848e359266ac19313d2335237fc9490dfd40c63038d3701b93a367788ee7042e3be47938db91e763a32817cb97113a3fea816ced51c551eb63d687b3071930e60b28f08819b222406685d70d7b30e435e4e8d9ea23c947b28f371d1940ae0b28a448423084412b87969e3b0ea41c641ad830a06b2617c2f3061e0baa544ca89151d24864908c2f12492f3e2ef8bce926724cc1c64f1b928a28144ed4cd58e4e0a7466a497d97323efc7e2897c9d1b3d347578f6115923a1c7e48fb31fb23f1454b8fd50e4e1e5466a8a95952a0a72712c9eb128a3842298cb9d0a6215442954e118c9e380e50489da9ab325145048ecc95ef3c6c78e8af681bb380c06e8e8c9633380c06e8d588a2f3c7428b4a8f9e362a3a1eece0301ba2c641ee494381ba380c4a14afb9e362bea278cf1b09e10f1606e83c4927f3c6c06e8e03163224fa544c0dd1c062a2234bc0dd1c061a5a48bc0dd1c06245a4bac0dd12e9253e06e8e03129d367606e8e031b3913ee06e8e0309f512fe06e84be8227037408946079c06181a55cce031571002e701800b1c223892393cf1d0e4d0a7678e829c9e4b3c6c7924e0f9c06383a706ce031c193c9e78d8f26983f27dc60f5029942a176464b4c05942a177c48d48bd916a29ba2d7c8bd0b5e1aca296cb9d0a5a3014292502797321c7c551834282cf059c522502582e214ec22a45079712193450a8c251a2112be7018f1b01ba12bc54790070a0d351678e8a971a89408e1968e26a04331941d48d2ea03f37cc80ecb2d013a2e4a462c5e3108a231280dce0301ba25d43038cb909f540665cd8a010ce528865108498a02f283c13a501591a232d275fcb9d165e3afa809c1691d4540462a78449113e2892807c6c518ee39aa7d8c89f1f6140260b88ea2a00f2cd47784f1d972a3c745cc901f16a2408278ed01f0aba408278dcf1b1cf63c72802ce370bc9400e0c7855d151630325bdc539173a153c5bd8c790d89160e2cb8c290b050b061608b8e9c0b059c5b84e039c06093c7024d83971e38a471a8d82849f093c5c74681891e1a040ba4be588ba2f9422c50018fd226ba7cccfd51e9a3f147b08f9886971dac3b8834a9fff2b247e44ffd91b2236c1c44ffb972e2a8451248579a2a215c7214bc3862a3a5417441c383862f0a7f9c7d71fe53fe651984909fef0c5474a8bee9feb19644f788d713ad391632c88db1c893fce3f4838b01360a021b6cb971542311a1a3c34706da37fa7f8ce13065a386c7384fef862a06fc17e80cf0ae60bba7f6c1711fd90dbe20e853b19950d261a4836f1bfd3fb61828d4c9fd71f646ff4fe997322e544558dff06de0682370cd691ace1b8436f8ba89cdf03745c48d531a5212fa4cdcb950d3631bc4cd4d27959a28fa692c3891cb229e2256c0dd1712))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8a882c9451412441259bc945166e26ac7d85131863e27ea6e9c3071ba544be6b486df1acd44b63d18760a2572ccc14a4e5b913e2cb47b282410b7e2d6472d4f0d938a3c32313c9ab0c4d3a4e4fb8e92a2532b3451c5047972a161c823838c9e332cf478c512786be0e2a31dcacb0e2218ea78ccb9715963c6210bc66d042d01ee3f4807b07150a66148829904fd1cd64fb85c70e693b864288ee09d872e5c5658705146e18ea01ec03d063e2e3a552cb99031a2a9202fc1c7070e017c2ff422f845e0e2a2c0c31f0b0135161e3875c8297052c1c54627934e161c2e28626962718243db4359973a1f2c761435786b20d5a10bcee5042e3bfc7068aeb1ea22bec5898d449ba709dc6e95125836a3e1a0aac16302aa4492200c8d7080144965cc818d08ed448e3d38c2aa2432514636511f863e17fa039c1b500e54476504866913e933b65cc8fc10efa33b288dc3bb175144665c386210c79445e1a08240a22b2b3451c497f852a161c4bf41c7839a071a3c3c18f0f0e101235cc7b90815021e5c48b8f010e1ae409787e887970f2c65c8df6a2273f8428a511183062a92313c6270ebd3a167428fd0a21f0974045510d8ce219bc86a4369972e1c2c5518a2886b30d641b4407b812e01ea137c8f704de1d82885c633133141d654e8a9f20e94426183885101ed441e5c78557031a0a926c5cb8f0aae362a882c9e70682276a738ce1b1ce239721e5c9771bee0f2c6fc4d4b8ae6033c6a55103916e266279acb89025a3cd2880cb990306121460650fd856a43f2658c71d196143fe2778d77038e19f2554caa91fa1071e0e38386a1fb05bc3e04d4b83920c6c6a54d7b947635ea63cc6c518f21b0a87dcb89025a0492723ce470939431e33690c6a19b2e1c2e186cb14c939be24f90cc894312845cd4c6b970e34f473748bb98d622ea87ccf1315f543de44f9024a19b25dc6fb4f958ae625445ce4f65913e23e2481c89f12052fbe20e8c3e951f03645f7486f9de213a4547410382060ea44374d7d971613540b88d7c9dd343347b24e2b8a76095429246bf8d7e38aa3d8c5870f62102a35fc8990d7d32ae5c582fd037e34cc7744c5f998626c25ebccab1ced1b5e0678bd688bf13540b8854b08bd191e4fb8f9489f31b5c32344a789f2129a34dc99f18be1a6a87ac06317fd43ce4f590111e3543c64f59038a1df4034296853b213943b618c840298ff285463f50eb916a28546ba50e99c521262873c5e310894396433874b179219847ab46578bc2195a677c8bf19de3162871ccc9048220fa066c1e9019943862d18ba50bb216aa86fcf61087136de5a28db6a1bb217c77e50db85861ce286cc1e30f79435e1df90c096fb000c2c347ef93ce2da45be453784ce1fba186c30d0a6d31b64d68c6c9983168c64b85db1981416e0cb8388994b2f246524e6d9716416c5cd89e711a239b479e8b94a1ab2e7c6ea8388987306ec61c509f9c1e2bec84f50d389e2383484f4e6d9f4a222c5ebc30b1cd9222e0df8fa517ae222a81cc64f207139b673689da90b728147b5873116b2216c1c450d18e021bf2505c2f7141514065cc8b4b117912de25b8500a19f1c7c53950cda1023d42505ce95140d03465c7832d1b8e367c1008e131c3e38a471a8e4b1bc62e2c24e8ff105ee37e44ac811301a2282c6a847ab84220e3236ecd690dba359a3d4c7a90f562ea2865c84f1f8f153c7e34c1b98361492864c11312b1431e77e90819e26383283dcf431521358e0d88d62a0f314fc04e827ca0bf3fe44b64f839ad2053c6b34b7d8dfe3e0c46a88b116f9416e5cd85729eef3b747934e798c2e39e2464c0ff01f22d5404f88c89e7b281413a4f3b9c26386c4c09080847f37b411f8dee9e4f25b42748f0e986f384c48b8ff9204636724bfcc3712fd398e83c8dec837306e482d45599fa215647e947ad9bda1eb46f74bcf8e1e1cea571c5d70f2d258e74a8877171235645c3433f802a00347bb4339867e258c19c464b91a6192c5e744f395c613ca207c40f09e52ba65718ae88e4f103c57444f98e4e13e225bc727096d2bee7938afa9c1f3c9c79e4e0d9e4e3cea217c42f1c1d08061008e0e893b398c24e4df99bf238327aac95d1ea9135e5f084d6a0b7092483d45c18b822e1a81ed05b1715251e82f8b9290b7251c42d45358a6a2e72808c30b20793fbe1318feea01f403c5ce4fdd9fba2e727bccacd202136b60f88f7897a71d345e94d898cd236b261ac1ed1b111aae18986aa926b008c00f8934953306dc0e28a9896fb06a461a48b388462df2213c4271165307e60f8b928b07160c5c34f9f91ae3e7a1a1c34317310dbe1b78b969d431cf47504da391a6368a366c6cd17110196031806482ef05cc0bb4367916e0d9a245c17309150d961b28b8e94670114097822500aa01e2248ca33092143160c78a72a1872e345c48a150bc63f9c3ef88450b4537d65c4812f1be943062eb848ea17f09740488278a17b02443f7413d9ad2359c2f48ca880af015c09e8410858f2e5c85d8b99071a2e0c20c82c7068542ee5cc8aa30e3a0d0a85cc53b0a4942de7b28f431ea1179e04a85e6a16b161c26250b397320d0c5378b51118d3dfe0d88f7e9b3b36742484aa995523f4a6a2ce911eca3512858ce4714410d967148364a15f3d0c7a6489d8b0e2e0c44e838ca15b1cac37f50ab9182) (ReplayFast.packedGroup 6 0x44927d8d131171935ee326914e8caf1d3432b430d87ea0c32323c647172531c67d88b92886710cc1328d9890732e7441c852294372e7450d8c710d8514de1da85368aff1d2c2bf408d8196023259bcb371725255e4ab8d7a8497092c85e405d87020172647cc8f1eb10f2e8d583caa3c3098c6174ec59d8a2e728efc01f003608ba8eec025004208ba8edc96b18b94766079812b08e1475e02380f696bf2d7c1c451d58a9e2cbc80e8de098f331fc5cc49bb88b626ec1024bf1973619f45f88a3895af1c0453446a3972e28b459789368d432e545c68b9913323fa431986a30d422b5a21cc4391ec23d8c4c68f2f15212b5e6438cf70af529d656b8a749037155c5c7479d973a2e6c63c86c31732108c40d42a9945a3b1212bcb8d1712219c5c48b8d0bae345c0548b89171e0934001848f04ae1e74108857b031e12845cc85571cbe0aa28e9c35d071941ce1d6802aa06b40d483951d199ee11428e7cb8314514736101872a9b1f363c67a8c771425450e8a18b9c9f37086c01c8f9aa397361c33e51c982e6059434751c798f22e722b3c567134543f65c3804b21f94716183885105d1263e444898e90f72e5c2a58b9706a221ea8dfc487237d11ee5cc847b17d611da755c4d91d55470e04a824b04f147061839032854f24bc300407f811201fc1534be186a62f82739c1710a9609dc804445f882a0e2c43c835308bd323e7ad8e83191d340e1d8822e931f263c4c885cc911b2e24444838d0c621732332cb890bba19944464be599ee1d824ddcd911a0505265cb809910f22f920a1ce730292050c43c41df97161c0c6af411183c2077c07b410d972e10542408676821704b40868111021e042c4dd4f01825a2d32614cc2911f908ce5b6838b1e0216ca111c22304660fa211bc38b16da08dc1f451bf82e619da88dc225223546f618a8cc505c544fe5c681c909de0c4c89f51b3a3662e6289fc0270436016489f4039843600e42024597909629942cb85c30c362e0a8ddc18f08093bae35d81350d8d0f2e1e58eeaa3732e5c3888b2f17410abe1578b8ea36f2d645ce4537812614da501cb69140524f65ca8a05169622d44ae8cb28b7719348db85bb127946de65a8ffd12d241628dac711165e289a8d9c35f1e4546c604d8bde9a0f1c142e447d7848e0bdc3eb4acf959e341a8d7cacd098546b62a78b2f0a5900fe304803f1ccd46ae6fb86431dd546a60e084c2a34f10d421b851f210d41ce6ec8b8d1716371432190729083280442051a589ba138c6d74ed785f214fc12a8ed6937702f42d9804f071526ce4d989bb175138b65cc85571c59411642c90449a3f06a40d281a71a3d37ae44a8deaa34734fc4028388a3433edc5c54c33970e27bc6195153849e098c2d44fe795be3f9a8a8c575091245425e6c98d1e5d1f065cc9153071502ee5c787e907161f0405d8bcca33f2e6456f83628aff1f442bf519d8e0a435242dcffd10b5466e1b28e5c9cb72e4c4f38b97165a2b2c7d889471cb5466650285eaa223027c04e863c9c172e641c588792221320670586a694f3234450286f9115a320453c51979ec63a1a65acffd1969465602380fc9bd31f2c6f451938c120fda8c8c9f108cd3ad62738eb49b9f373c5ca518f880e0d4440c8acb172d3b364a88ecca31b02746f080a2a31719c4337888e9b371c446cd488f8b4a0e2427b888e94072544501513b81322eea6e4c95d1b91028e500913a811b028c0464f97972e13547cb8b96a3132cbc5ac8b1e8c072e5c26a860280e713bc0394dbd965e25746de5187894213942778a6b0e422e328c2c7211949460e18287e900f605ac3e0487b972e05c443d5155a2aa2e728c0cb69173a15dc5b4852ca2ff2e3427780612261126e468849aa2fb2e1c04c83f3028a03d2113cb8d0362089a1e5c675171a376c6f183caa2f70e240768bb2835b21e41c587e903590d9624f86751bc637dc1b2517997161cfc67d51778b8e2b2c3b3509f9f5a427a8bac7c90c1d45ce5c6821b1cbe2db28b8c53f16de2da4295516f973a14ec20b8524a2db2e245c190750bb2123a5eacb9b08562f5275cc92f1d7136767148d9ca2d7285431889a49f932e240538fc8a2d302446ef51679712354c6948974a2cb2e1c4fb8628975f2e6c20a84e709912e4676e886e94872e1c30e869092a72e4c4a98bae881322bc5c8423b801a146c04a8a42845f37b46f7823b1716190c5c68409045d458e5ce8b4b1e8d45864ae8b94a2bf094c53d511b846e1d7a699cb8b060a34ca23ac47522353dee7bd8db495f32bcc57c8728a2bb2e544f7865b1cf63d228adcb9d0ae6308a6adc2f9048e356a49fce13171e38a4196893ea047119c4ee860791b2385a24cc49f0cea378c6fb89590c0e3cec70989170932408c51051599b0e415a8abc5c51af13c6678c8b96a2ab155c293515390f245461af847a8d232e1c4fb85c70d2145365ce8b2d2299374e0b98dd2a1fb43f403d514f90ce228a6efc1711bbd45365ac86c29cf325145ca41078e8e1d140838e78a2970c941c64f4f9e9e115279ec9451e7939e65c38e790c79452665b8b948f0f0c643c35147831a2e3a8a2c04d043d450e39586c2a28313c457e513f83020e2a113c227043544f60da8b6d043d44ee02e8386a27344e479e8b94a27325145ca5137928a447289acce30f860e32899c8490e22)) (q (ReplayFast.packedGroup 6 0x20d40df82170cd219bc32d895d140a2e245c383f705fa05246c781ad16b21f5c50d809d20ae091c2d386eb0c06407c728856b0ae229e48d2848902e604440fa8daf1e3e140c0c7817a82932e1c5cc81bf172e135420a86e90c06008c1a9848302ce052433b85470a862eec08891a5099211ec2b881570ee636ba147cef11dfa2bac81f8e8c835b06b45ce42178cb619a40248dd9085e002c69e849f0cea378c1e58e2115862e1c47f900b173a0b647e08b99172a06cc5c6882d0cd620d45c48d5322ce0c5469490311e6a387471b85e51eda25741478423082a2e0450d8fe1172e3eb470987d71e762cb47148c65065a323c24e8f2f142e3d0c76e8a2109e6085a147cb9511fe2e7417e8b8900ba38244ae866f05ba15c42b5866b062a3cd416c8b9909ca06cc41688351c462d6475f8d8f14361f5c2a7901d010245445ef8e5f051e2f02711cb9909ca2e5c7de87c117c2153c67a4e0985b22e64272866b037e281c12f8261198a28042158bf091ff196c5c78b871fde19a45c444939fde2e221abcacd0f790b661ab8b9d05b219a45c48fef171d116672c8dea86b316948b1435786ae0b643348b891fde2e3a1abcb95105a458c51d8a3d1c2d0b6632d8b868367196c3358b8705fa33347c541ad96b22cbc50d416d8b461d220b3c6e917c105565658492811b316c47f4049971e091c024407989aa2eba024cec517320c4c416866b106a06fc8a68b9d0cd2196c5c48b87008a05b45cb84d5082a06cc41a882d1d8a01e416a865b170e05b45cb81ad173210540df83130cd22e240228049229a0634273866b1f2a0d640aa855d1c16388c85e812d011a02940798e9702cd06b60df8cf1035a3e545c941b397261ba40d9895d172906ce5c38b891732139c0aa838b0c06464c87d416d837e3b145cc83130cd22e2432d8b87008a19c43378049229a2e7441688351b362d640b68b93170e02745ce8b95196e286c3f4854f1c121be20b6cf47172901e63358f7e80933b145cc81b3172e10548a68b9d12ce0c4c273882d106a06fc334865b17122e1c02281550cd22e247628b9903662e5c20a84d5031a139c0df80490cb62e1c3348b89229a2e744b383130cd6008487d860900f23cf45ca407997260fdc301404996da21e41c590b908f605b422c867706ad01161128055025e01140248078835b2e6420a84d509ce3fb40b8820902aa2db40d641b3a29a2e744b38ec517320634273882d0cd620d4807855d22aa0b54334866f0ce2196c5c48b591b362e1c75f86c317261f5c2a791d51f4201ec0aa84bb02a606cc1c380a705b145563358f7ea29b19ac0df85730a9a40445c3505188462e7c6828b969d8b19a43358ec50ae606fc5c4831b19153d9649785aa9e53466426484a114d5059e1c3842102cd3b16416866f173a19c42d291631729366e5ce8951229932fe4978cbe998f279c7b24c5586a60ec41e84c05973a14e420b915497fb28543a443cf837a0f3a496cd47198d158e250878689972ff415244939b362e5a1d1cb4b1d8a31545094369874a0da20eacb8f173625741d18b871ed60d9c0ea43a393de19647a443698746047a0eacf6b11b622d45028b4b12ba06a40d281a717123ca407687151f02177c5b18b5d16d62e1c4f187f123da2e6c5c485df116a0e3c6028927125a23bc47388ed02ea07542d184cb06d22e6c45a8b4b22d647a4620841520a2188a1b4cb8b09260da45c6837f23d62e3a1b4c4c10ac60da28f7ce871ec741ec7b151ed97362b7c5c68b8f048e24128f5ccc5120941365c6818f209a10128f4cb9715462a6c1818a28a2d7108c5168c41172d1fc65c4916b0c620b0c2e644cb923613bc0a88b8d0e3e132c3f88326a3cf027413c901f0a7e27825d9c74717654796185882d05d90d9e6ad8bf71b2d0d5e073835706cd306e5ce8c1b0a51478e5cb841717c1470616d82d304f946d64e98e6713ba0c2c4f8860297c32e5c1c5887917c1283632d8b67141a36d28d5cb8b176e1d72645c2f71915466e2ae8637171d35de5cd83811aed46665cd84e70852132287bc40721ed46165cd842d0cf944ee5c685e315be17c285cc31f00c2087a81ac5571b1d3ef65cb84d50dd1180e5c3857522760e2a0aac023173206340aa8e5f0aae33d46c7854f0c0530a6614890099e30c14678462d8c2618b4307426784ca099c5004d0f836a343a6a6c49f20692c6612382f91a99037658c80dd17152d4685c8b9c8abb15745cc8b5117292a0e0f781ed1a521b745c4469d865a2e3a30ec64d0c3a27dc36485c710a21a723f7c53b04aa2a0a28fc70b158229c2284c423083a10a428f8509172e2e64596889f12a2461421b851f086a15cc7de841d172e10a45cc87ef172946165c58f19159620642d8817304f20be28bdc5a30b552fa61c485dd17d12fe6054919917291a8665986a0885f10bc6f682011b3e371c6e28bf91bdd11b65c3804708d908ce1198b8a8c4f189c5c550efa1de2e726c7cd8f173936961a0917a9417069c8c246bf972627dc35f405f80be2e324bfc97f17251fbe4a887ee89f7091c505410b849a3692082c10502150d9627d8364a29f13ec8cd403d807a2e3287fd0ff173543968728b88a26321448e05125883a2e6a88fd1b5172d41168228b8a84bb447c5c6407380e62e6a11dc25d0475102651784089bd728bc6f550bd89ce) (q (ReplayFast.packedGroup 6 0x1c1c21b84351d2a2e245c78877109619ac4bc8a09031e192c21182e105be0b6c16b89d9104a2d845b3823709422a1c53b8a3f1b122b340318a2906ba1af20bfc5b70942312c53b8a3f080a018c0178875171e01d4035806f0a0a15542a8817f104a0d044eb417f959a12845c48b971e8a123c5b08b670d96230449b8c49167228a468a840706f20f541e983e9033a05fc11345b7973610dc21a8877109619ac74a8b8912f210a45cc818f0846037c5cb82d70d82018c017887500de15742db88b514dd1b0621b843510ee212c3358e95171225e450484291732037c5cb82d70d8222d45cc46c18e462e0c82586c114451c8e21b84351d2a2e24504842908460b8416f82d705a629bc2ae806f10ea0e3c72c838911b2035a2dbcb8914122a8c5508b8311121af453288250b6e39644ec46c190ce0332111cb891156263a0cccb97173610a45cc8197171a1c1c0c78423094229dc51f8d8904362b340cc802f0446289c51488750a9e101c035806f07aa0f4c2aa855102fe06745d34237971a2e245cc88b522da141c53790b3000a15745a286c10e460a941568d1500c601f45fa8b6d018e2e2c5628236975b1a5c1968a20926f2b3449b499198a62e22460cb97167a40bc7c888c0927718cc62e464b9736192c2148b9d16d225745c0464b973600c42118b990c96036443a91628c972e645cd84b30062108c06f82df05ae19ac8b1887501a62e245048b9911ba2e5c4f78bad186638444eb8b83106620945b08b671276018c6c4864b1cb124ee5c48a09172e3e7c24787231cb226244c88ea90e0e1c7453486bd1672104c49d8d149b133aa40cb91ba98273c4c86940df81be304c5ce841d1735158e536856314dd357e4d98f5a98272e5460980d91a9e2e2224cccdf0931324e2f691cd0d75304e06f8c13172a25745b4911c98272e2406d8421173510ee21d843d04f12d460b88d90953305cc7514585825600c41c3445d9732161438f919f08b9182e4fb860a93f728ec4578a9881bf037c5ca444b8c36160a14cc4a1099106be5c58bb7020f2b2c3888d5e81bf2d44083803111ba0b8416f82db05ae19ac16980df05c20b6c33580cf170e324c5cd40df9712353c5048b9d1736037c419881719b22e4c41b8e7b0a36035c0d78fb70f7a2e3c5ce88371cf620e46098299159a0e9c2ae8b8902d22e145c6844b0bc906be63f88b5171a2e3c0d7815d02e636242c7892100c612844fd4d8991de23b43ae4cd993ce251406b40df9cfa037c41b8b9296a30b8416d866b17362d445c480cf170e2e54649c9ef1e7a28147a48b930fba3f3a5a8cb951a9e2e6408388dd05c20b7c16d82d705a62d4460acb9514122e7473d80d713ce2e4c41c8557171d259e71289ef17263f3c708481b9d02338c833822e85331a540b482988e8f259460a4147828e026407a472d97161d140ef43a38b4a0e8a083c2e11a0a0b7c5cd84c1235e041c5c982db05ae19ac3a3872d170e0354067896716d220cc4128b9d107220dc2ae881b1cf6146c5cc8b8f17122e545048b8b109212845cd88d1116a32cc8618bff17b6061c03185e3205233645fa49678e5a2e1c0678b8905c234145c5874710920b7c26084a1235e2e6c0838b9305b619ac3778c6719262e345ed90151b46362427b8967074e1d1438188770eba2dcc4778e049b1339fc41b4c939b1220dc6e18e7c8e5b1d1c16f82e11a0a46bc5cd810717260b6c33589ef1926033c5c4872d13de2da44178833106e077c73d8b951c220d04786c6151b09324e4f78b8b0b8e2124721863d1b1a185464988d5067a271463088332295324e4f78b8b0b8e21248d58bb70e121c0c3af83411e191d1e16f82e11a0a2e2c8d7810717260b6c33582d30a96444413c90130e8e2e1c06a80cf18422e246a78b948ddf2344377474782e634145c588510b8e27bc649875d0e8a1d1c72c8b94992734140b9875d1066119a083c2e105be0b6c33582d31e3e2e1c79d91af1a0a2e2c42891191926171c04f853b04f205cc08388330eb9041e5c38b8b10a2041c1e6894d8b8e1d7235cc949129a2d422fac5f50d713d1e04189ba9e772e7478f8a03170d3c7e0678b89202e25145ca4d9982d2366278ecacb142120066ed8b8d170e34ec368901a8fbf2e2c4248d088f571f7c3d546458712351c32b42c19bde37b471e8e3f058220043224ec5838219f26a0c3811a813aae62d88fa9d2f2114247825b07193a3638891aa9c6f15cc8cc4e23a2c62e62704cb811731313e627875a84bb27c481141cd971a073402d825c88ff2e6426e847f08f5363e076834113ad1ba61fa8eaa82cf1ba40b380230c0530ee33589d2977705a400b90710a76020a445c5731115277e56f9041173522fe5c485e3117d23fe0b981710d1d1e665c6838d19ee08ac3cc48c3972e105c240845a8fcb0cbc47b87e511851a465c38c0b10b2188461d86908ee72e2c2e38d088d372e342eb87a30af5179650a88b5196626642d186331a8e3f9a2c2cab3219d15be5cd8a0117b5150e5ce855d0a56098c5c745039736280433e4489973a15545ce856f04c614aa17fcce31e3a08ba16ec95d07450b6617f8584842f0e244568d2483eb1a6c5ca41b38056000c64741839f36060c1c5417b941e23444ef4157959a128426441498ce22e3c47f8b9d05b22e645ca81b300922e34416866b1062) (ReplayFast.packedGroup 6 0x384c55c848f1aa2044c33a82011c3e2b0c21a843710ee34ec5c48b870da20f141e58d8305ae0b7c2118377171e00bc7148ff1093a13cc5a5900d05b6157433f832d1eda1f547df8fad05c20b4c2508791046e2a1c2d98801142e288442f81790a7e1bcc2c28f43147e2b340338f2f01023f840b9870b010608cc00f8c8f15ed0206037873b057609fc8e082ab03c6026c056808102ed05e65c989111c4902be85d90b30bbe39640578d591c4a20bc7768ffc815f2e4c8ae86f2810305e4057406f84521eec5c54067878642aa032c48f171201942ec82df0cd6037c5cb842306ee123c5cd8583085210d421b8877170e2e64017817f05b60b5c2ae867f00ce2e245048c2500ca01bc03182e11c263f847b68d3b171e2ae46a881130cea080470f8ac30da20f141e58d831c523fc424e84f3065a200450b8a2110be06640f284a10b6608dc5a582d3071a001404089111c4902065c9853f010216141128a3f17162b3420c9111128507965cb8c2500de376c0318b990aba19fc0d98e2916964034631832d17121b446a890b30686345c0c785b7071a0ab410e8ef1000a0adc5b6861f1dfa08bc6e28aef1e26253c7738ef91e1e3d0c84f4199891e2e6c2c18435086e21dc5c380df172e10a45cc80671542141a037cb99019a1e443c48b830685019e2478b9b0b0610d421b8b8908522e3c5cc802f16961574170882512c62e4c3798e7b223901965cd858308522e6401782db05ae15745a78b450cd6037c5cb8423091e10d421b8877170e2e3c5c48a0900ca123c5cd8583086a10dc43b8b89170e19ac50488251b69019673b89910a0e231c4c98d7f15aa34545b089f313b100be0bf866b05ae0b7c06f8b970846123c2c18b9b085210d421b8877170e2e3c1968d51022619d469d8b890da20f141e58a0905c20b6c16985631c523fc4340802f00ca12840cc88251b6901965cc88b5171228245c386cd123a42345378e97111a2024436880313c900be2148b99116a384c55c8d51022619d41008e1f158634ec5c48b870da2360c24e84f31c523db45cb87d51f7e10dc2118fad075a2a8c3948dff14de063c38e83211bb620042508405043600e46f78a17005e01946478a2110ea019c42f83a100d601bc0bc8ffd0a2214147a18e25201a09e4797828f02ee253c0f28dc68d03123c5cd8583086a10dc43b8b89170e19ac16f80df172e108c1bb84291412158c5cc84ef116a1a9455187291bfe4134017887507421a044198db48d4b0ddc5cd84ef091e2e242c18435086e282443b8b870ac619ac16b82df01be2e5c211842905b606644128db483332e6473b81990a0e02a40028ea5031e00e415746818e3a3e7c22cc38906821162325cf5907c63d6a2b1c2df01be2e5c2118377091e160c5cd8429086a10dc43b8b890c96202443688630d621a940318b99116a17642b188b5170e200c5c18dab057a266a325c48f17122e6c2c18435086e282443b8b8708522e641bb842301be2e5c16f82d70cd6309445a85d9170629b453785bd831e08da2dbc063031e1e245114585806216145bb806b052209f22c1cb9d16d22e742478b890cd6394a247cb9b084619ac06d80d910ea3b045ce8b9916d20f548b187d31bcd0fa63808a2886f32e5c2c188e30d961b248e7437786ee2e641bc8b8901b603647608b9a86f30de45b4866b11a23b3a1bcc37717322e742148b9a86ef2e3421180df172e0b6c16b866b17360ddc1bc882507d22e7421a843710ee3a540cc8b8687d32da41bccb8d06f21d2c1d38b9b08460f5421a8e951712219c89d43d5973a1f448b1437997360ddc5c6842301be2e5c16d82d70cd60de4211866b07aa2e6c1bb8b8d0846063c6e843d587aa14448b187d31bcd0f565cd866b171a108c1ea80db01b221d48b187d31bcd0f565cd866b16960ddc21180df172e0b6c16b8b8910ce28241ea8435086e21dc5c380cd184a2e0c45a8dfe87ab2e245048ecf1696458c15280a919250de65ce8435086e21dc74a8b871712219c0ccc0cd171228246128b8303322e3a1bbc4230cd610a45ce8b6922c61f443e98de682ff05fc5cd423780c612843c88404844f28946248a28833b275c63789d482ff05fc3e58b9d0f921f1c415881d105e19ac21b84351d2a21dc5c48b87141206747fe89d31cb2177c34042238e221d9a0cecffd13ad06665cc8adf17ae22d4859417f82fe2e1c06a80d3173621d40cc417f8cd62e6c0cc8437086a3a545c48a0902fe20cc6da417f9736066421b84351d2a2e2478688770852192c21180df172e0b8416f866b033a27bc0bf419d9d5206741118b89141220946128b6716c22e644258b97138e39644e78227173212848b68342844f28fc5668c610b7a2e0c49b8a6511f60d0c59c83771a29088e5c48b99172e088c4f78d1e84470e244588dd4833b2e5c7548f0d141232d47fa8e588333108c5ce916316d22574704417f973610dc21a8e9517123c34504887708522e640c7864b1096108c06f82e105be0b5c335897902fe2e6c21b843510ee212c3358e95171225e450484291732063c325842301be2e5c17082df05b60b5c5c78707032e1c740ce8e7b128a25740cc8227171225e45cd84291732108c031802f10ea01bc2ae822314de30cc5c14227944622d48258b8314de1574294854f14d106765cd842917321c7406f8b97032e)))) (q (q (ReplayFast.packedGroup 6 0x401c77e47919b622e223c4c8b51fcd1dfe50788af1ffa246a391cb9b09de140a366c49f12b11b1e50a86c68d97196c5028db48d832e340c68dbe8a2f19b45778efd09e2145a113cb9711362a8411345618ac2397235eceb9125e170c75546539cb205fa2cbc6530b2d1ac66f18df6844f089c5cb46a58c9e34f2340c423085237fa33fc4a11d8916f65169162803f008c012801f172e14e48f145b7813e38ca2c7c4171d3d16165a58949163d160e5c38889100d158e1878317174d14d678b8b968a47354c38a8d3c8a0b178c50e8ae50c81091612287a71715126612382f905d1123e70b846088d72e4c4a2883e88d3358c6ec8916889727ac78d43cb9c6a392a1dbcab515762ea21adcc7d133d0d1e432887117510bfe5cc8b9d173615cc21482ff06062e3a193cef109d24212181cb9d04c6020217fcb93172a0b8618589451ee90b7e0178b9485b71f0c17f42d79c260cb44a742ab9dba19b415542d39bb62e345c58dc709310b1e444823285573eb477884e91dfa2bbc60942758a9e40741e9425792a23a2a11ec423094211a453741e58846063c2358a6c83072e5c516889b08323fec0b98df2829f2e245c190752181030e054866480b320e42918b9312aa09d2017c2e1005e08dc02c866b019e05fc5c340af8bb23d92047cb691d9d016616982d705b60b7c170802f171e060c5c481e514122e6c04780df172e23446a78cd9172620e42ae825700b2303c5ed405985c200bc5c488d1058e2e6c16f802f05c21324566866b05ae037c5cb808f03060b4c16d8b8f171207944688d4f141233645c988390aba095c5cc80d30a060e9c0c38b7102e601644128867223a288c10d8e5900c602ba02cc05900c63e14202821f1cb21dd43bf81e3223a205c3b140599712282442286bb0c662e3c5b88173030e0e9c5668b9d107215542a8855d171228245cb86bb132202a475380c300b22e5c74b8bbd06b634745088e7b0555016611e8173159a2e5c002889b083223f44808c29173e011c2df89f11716136426881e3029e087c07a8059212508f61c6823d11fa22545f48389015e086a163cb8713de08dc70840af976602ba155c54f0a49095e5cc8b89141222d404d8257046e32ca12bcb99116a282487085a304ae16f42c74257973222d42d1858f0bb2177c1c68b9f1d4907965048c0911ba353c66c80811725060e1558b87019e2e2406980d503062e6c5c7808f005e037c17082df05b60b5c33582d303ca16544688c1483cb2e245048b9d171a2e6c5c78b97173231fc3de835704ae2e240cb82c7032e2e244338b9d171e20e42ae85510aaa079488e834710660ddc181832711622d7a163cb9312a6441212bc237223a20cc12b83b7074e28c42818c2109422e4c79282c6876f2e2411b911d102e14d45c38b9d076e20e476b8c210aba15541a391c887872e245048b8d10ce43ac5eb85e311b6236431990e522760e221dbca09172644142c3894a86ef235c45243479712219c1a38b891412211431881f30e72396416185d2868f2e1c0238a09064e34fc2ee8d1f171627c426c84d11f4e027407a43279712282418188ab11620e341c486331a2d0c0e504809b21a90aae01782e10cd627bc11b8f48851f185c1a04237928a07945c94183830606645c34205973222ac1a483470825060e0678d4f171101f686d811880732e3c0c680391b16441c03e8182818f030c06382048467212c22541e592ba258461140bf817e2e3a0bfc9ef1e9105e64a68b8a82ef08ac492415d82e605943ae408f811e2e3a06bcb9d184214fc0b2827e815f078c5c5408f815e2e1c0678b891a9e037c5cb802f05c20b6c047815d0942035c79e8b9282bb023c01780df172e0b8416d815d011e02bc5c380cf1712282401780df05c20b7c16d82d70cd605dc0678b8905c20b7c16d82d705a62b7c5cd89df0ea62e6446e8c1482ef2e345ce8b970cfa055c46e8f3d1726020441c8b990aba2a8c45a8a6d031e0c0c8268237144e28a41cd854f1246149447383b682bb035c79e8b9281af020441c8b990aba2a8c45e408f805e0b8416d808f116a2e640408f3d1725023e16d82e1005e023c2ae88391e7a2e4a047c08f173a3cf429f8b92811f2e740578b87019e2e24504802f01be2e5c17082df05b60b5c169852b0a4a026c2ab8e7b173205dc5188a2f173e2e345cd8cb51ffa177c41980d717fe416433e811510ee23bc0ae808f0736248a057c0af0a9e066401782e105b645742924177973222d4551871f15be05dc1938542815f05fc01780df05c20b7c0bc80ae82ff05fc0ccca050fb905fe16d82e1005e02045c98b9d05be23448794179972e2e6455181ed03d22d2c5168d710a020c0c0ab8d6c82ef2e6438f919e815f2e7417082df015e00bc5cd915d22b502be5c988d121e502b64c68cbc8137257c8854081973a155c41c40678e3a4342032d027171900be06f8b9705b60b5c33584231736123c5c48583085210d421b8b9910ee2e1c5c7802f18c62d145a780651546019c04082e1173600bc2ae858308522e645a58435086e21dc5c38b8f22ba1bca040cb931ab238944128b611f5226448598ad51a29019e5cd858308522e6406f8b9700ca2a8c2478435086e21dc5c48b870cd60b5c2118b8f005e2d2c16d855d18c60b8405780631736160c2148b9901be2e5c0328aa302fe) (ReplayFast.packedGroup 6 0x25746248dcf0cd22e24019918b080e2da4502902313e225bc1bd810f17260d7470b80010c0e24f45cd88b513320064403809d017502f64b7840716c902ee4b78b930a72101c5c4841d18aa0d541e883e307da02ec7a784d3099e239c5e98b8d038e0c4405e806300c2248a05ecb8d1712104405e84ed1b5d02ee5c4838b0aea000c07e838d006a45e42088b8d063e2e3a00cc5210a26021c5ca895d1892373c019918b16d22814811896f172614e44f88407101202a43348b890cb62e6c20e88b5133219ac04e8d7318aa0d541f183ed0032007405d4019871615d40258bc50602006401a910d188e049c20881a319f10dee5c98539060e21246738f0118aa0f4c02585211bf90b2e1438388821f043c4ae8b94839f2e544ae8b8b021f021c5cd84d5006610745ca88b50ae626646248b690cd219bc3388a051c2e181c8c58b890b4a000420381c30532043c12787cb19e2224c5c9410f8b0a36ec52f8f970146249447386f8820b1c7c15140339736021c20e8b95116a2664624866b034e06ac0e287d1147a2da4334895d140a16146dd82cb172a257440480a90fa2069c0d58b691b76373c5028a3d074e107445a857311a218ac4f88971039e28041ce83a716d22e544ae8a051b9e2024054841d0ae623444f887d1034e06ac6dd897106e60e0c0e78a0117260dec5c48a3d127a22d43a28cb10546168c5118ad515b616ac429806319461c5c0828033038e146c1a88b64820b043c56d84a10532055c26a81050b7200143068ba507190e765c584d5036a0a64151871d1e510b2e5c68adf1792282c3908dd102e62984686848706560b2c22d89391c31073e5ca87d1034e06ac6dd841d116a15cc0e7839d172610742b986eb02120d445b2439d854643fc5c48061172604245b9839d19450a8e0bb82a2839f28f43e8841d0ae61c7428881cf0cfe203423145118e3a28f420e857319621bf45c5832b09aa343c57c408796d2021a1f4cb8d15be3dbc226838c810f2e5c5ca88b517362664624866b07d219a44ae8dcf101202a4043824d171d021e8868b89140a25747b58573038a0e9c8568f551726153c80e8a5b07ee15fc5c686ff0a3a144443a83d700b60ec404346ff940a2b3445a8b7911ba280431588ed100624940e3829887d32e5c5ca83e90dfe1f4c3e8885a87d32e4c1f4809d0a7e31245ca895d101202a43348b89127a19c43378b97145a22d420488d1233a44345db872b0dfa1064658857f171e063c1c685a3171a0c7c2e2870d11f91bae5708adf038e2e321f4cb8b17262e5c5168b950cd6318c0d381c5074e196c4ae8f55127a2814468854f203a0fdc3758043008e146c47e8275125e168c2038b8307d1318e5cb8b95116a25748864259813a14fc12c441188221824640425984b237822c2c54f1cd216145c94999972a28145ca8999172625245b48c49074219c446887c51b9e318c4b78dbb0fa2462a637cb8900c23f22631cdcf12e21f124cccb95140a2e5445a8b9512ba0034009851b189219ac4cc80a9221d317600a800d20e245a22c6c58d0b261f1262dc09d1bc1314e2d18cac86532e2c5cb887b1a660e1a188c311065233e247ec8fd11f6101c6e64c479c2e462c00084071bae0e1a4ddcc471375313e5538eda9897255c1c44c4996962e52623c16308a930d61268cce90fb215443e40978046006c17c87e9012e091c4d74c299712033c18a8f34982b2e7428d8c22982718c467b4c0f9b0e395a603c9ed16ba275a5ffcb89019e37d2247cb69091d2f6e50487c497a72e2c67b873f109233ec1c685c50bfa2ece3af8173159a11524a6c94d17392e962e2875e850705bc3f4828296e30cb47fc4b6b9e5e2a9c7b1482d905a315a351cb97165e28b4351838d18b630d20bbc17712352d7e4688cc08f672e1c2e38d8c8bff070439f85fe85b73f447e98abf092a37b46f791df05b641745c587b319be2e32204c8d112d210225a7c09d1d452d16185865b05c52bde5b48b6b20662e6a576cb9b0ae6472a575c53f0ae610a42974ad78ae64562542cf0f1e22401c5424a87971a018427a86c08f372e243cd8c07071929de5cc83611e450306060867694db313c3b04a2f972e1c1462388950711288e2d185ab15be176c5d2474395462b5a10eca0f0e85086e5c6821d21ea086a510c8ad17291a36030868c943b108461f49f3919a2e22441ccc511060e1a4c9c7d110ce3b824c7c09d0a8925e65c581a9034a2b2c2df91aa92c70c1c42482e88bcf03642f349618aba2d2c41c4959896e15e425343fb85762e3a028c31509ca0fec2ad80508b2b3f845cd8b9d049a40342ca909d083a43ba4aacb9d16de09340408429173525362148080911b1354446487f971e155c43f407380e62e5a363c5e30d8d252e0d886249287235c5e94937837e0b9a48bc1e3217124465c68dd90c861ac2471cd831cc1230617b908e8a4f25144b08b930a7e14a460e8526917b2e647b8888e914b13742718ba6911b107487b4889941e365210cc9ef043118b64b5862c82d7063c3908eee818f2e2c0b580c704fd21c66a68a1690db16dc14048639162349241fd073191d142e45a8adf0a15056e5c68b99016a17dc0ad8038903b357c7ac4809972a22d47034807945a37a2401c11501d63732400cb9906be120c23d47dd92ba2e523e4c53b082e14aa3ddcaeb15da)) (q (ReplayFast.packedGroup 6 0x3d641f58f5a9b7f338c37346b79dca1ada40dd06d103624b26c5d06d1b1523d683690548eaf1d5c47a4dbb87ce08ba442c0a9110936c65cc8cb321511ade4c986b69b570c942374c6397161c44631450f8e2245da14ec29d1fc2143a351c1e903da07c43514d999caa0b7a353cb89014a04b43534d9193e2277263ccb8f0fd24522467c8cf18f134ce4ae833a83872e2c1c381c31a6504a66ec8b8d1aa22e1c69d86d112ea04a2499cb8f1c520cb44994d499cf63d245ca4a179a92285a6c6c32d1ce1362e7188d89865a3e722c4c5891d0d35fe73d8c049af728141fb4d719ed232ca6b1cb8b15963b6467b915707190e0e5cc84e50705357e21184151c45355e7988fa29a27027468945818b022e3a6a6cb9b0026003c0dd88e4989f44ac5c94baf91ba27c44ea49819dca2602104c30502e213540da820896d706ac0d38b9f108d29e65c58cf7071a17141ce487f9e3a2e5a37bc64f1ca51aa65c5884922f116ee5668bae858f0b1c5c3446f8f6611ba19dc9ef0b750716773896c820b04145c7833b062615cc0e482631cae2e1c354830b038a06a427b817f17290cee0db81c500322da46f38b94820b06dc5c68adf020a2e242f1877e820b04145c68a3b0ae600045b5833b171e155c131831512ae22545c98b97103e0ed45ca8d8717f229e443f8b691d2a1bda151c2a317292dae0d481b7038a223a082c105171922be26a9024820b22bc51d81a9038a13dc46c8adf172a2d2c38b8a05020916266278b6a85372e540ec829b0b11275e46e89d69a6b24dc4f48e811cc50ba61768bf705d131e644a8de4855f2e3c82782ae825341b46f78ded171235440948c789a4b3f4455e8fd29a3f13942394d1da1f208544cc4d15893e24446e34d0f8c8643244f44ce7856a3eea66cc2b7236122ee6ec88ba8d6f420450b8215a00e3be201ac04d006a0852065cb89014e01842ba80cb0d6d023e334808e96a32e2c17b8b50998b12842394cbd837e0bdc1774cb1837e13ea651c5c71a7e182a649c30710920b92305c3410c160e22029c1d300a5320632789ef1ef931f64f78e1098f341b469b892c98c72e2c56581788d831cfc0e086c080e7108c5168072893f127c6fb8df917f61b32520cef31dea290262ac54f165e14a2151ca05054529be2ae855714dd0db65cb889b06d931267fc822f13d1311e82a8f9d12ee30fe1968a6c9297367c23186751b8a354469d8305129530ae5c48d510da225d25f7cdf71972044a5f4c42b06c234d25e4cb9909ca11ea4d5c27106811ec61a083008f5326ac3d487b08acf2e2c565856697770b7c1774bad8a362baa5d2d13317152d7e04d8b9e937f26fc67b4afb92de360a4dacb9d0ae60c0a1ddc3bb137226d41c64aeb8aae0934575477390b21dca57cc6cd13d1159e2df8566934b28144af89a495c328144af89d295b728145af4ad587f61cea536ce2713d12986054863317122e3c18a82630549296e2e389ef11f5249e56f88b5124d28be273913c943b2e3c714832d1c62391a089c1131bee37e45fd90c89177118c6f18df91222371c86447f78fee2e4a3ffcb8b1b8a190c73747f7913e2cf445d8c1e89db2ae4276440f927225bc5618d83081d1e6e3cd8b8c8eaf1fdc15f82c50ffe2ea43ab8a2a878b118c1e24a179e2a3832505cf151c1d266678a8afa90bf3c4c70747bb90be1eea4c9c85f1dfd19b633687ba930319b477f449d9c9212724bbce491cb910be2178e1e92e310bc710400b885e002a100c2011c3d25be1008e209273080400540dd81ba260249bc0dd142d24b606e8e1c893f127c4bb4675893e19d2089c11312ed17962f28b948bd72b2c2f5458583da16120adc15b171d00e601c8b8c86cb0d945d641278846049a441c1bd11050e8e1d18b9c91cb28745cd45278a4e2e72471ca2f14d11dfe0e2877e86b30d645ce48d398aa2e4a12ecb6f04b9085e7fe821690c30714496484190822e6a42dc66117d121361b290e8908f071450548078e7e21844238842821f28f4087474394621d0a346c68d17191f265f78b9a85530aa45ce462d8cc618b22dec5bd17391d3e3e48b9c8e9738dc5cd4275965a09d2119c233170d09261248d988e8b2cec42645439696150a0aac155172d1ba618486e88e2f37445cc470d849e479216ec2dd1739042e20b810a8dff3a645c346fd9f262e72033ca3100cd026e5ca8a0901351bae0078bba8caf234c32b467f8bae2642311cf0d08b1183617c857305be299a303ce59223917ae3888b83113e2cf453842238e7e33dc11145d191aa256c6f545bb91a2355a2c2ccf70e121d9a2bfc5eb1729159e5c588491d19148663c8b9489db2b0c276451385fa24da288ce531729103e730840e89db238c20744cd971e38a41968ad0890f35ec39f8a0f13261f4c2dd4463822619d21e9c1c905f215cc16f8bb887972e3c714832d07950f46100800b1c422b0a1ceca6d17150e0e5cc841510010dee5ca88b50acd0d564a48b9486232e343a58b8d10ce44ea180c9ef0cb6067211dcc2b1715073e5c389f901f5049e20a81270c45006600c865b170d068e009823a824f0c8c280410f8e42374207ec6b317522b5449240bd8e7e1d3c61f8b8a817713540e184cc810f1c842e8403391ca23cc3e24019972a3124043803316d225745028dcf2316408c4f880bd0cd62e5404381cf0cb6) (q (ReplayFast.packedGroup 6 0x2e3c01c8d4f173a039a01cc27300722e3c02e8b8f17120c7c01c806104e602d45cc818d09ce2e545ce87cb165e257450d882914fe28dc5178e17014a3934090405d9732139c0c681b5171242e4110831f00c201742148f23236629dc51780cb16ea029405181210eea0e447c440b59732139c0da8b9516d22dbc5ce8079101a0aac2a3842911ba2e4c05a8b3d113e25144f38be321c500e65cc84e7007209cc5ca8a0511a20734334866b188619c43378b89110e10a45c7818d0aae02d42fb831f1cbe22dc3a489310c2628cc0ad88d1172a28145cc842909ce17dc45b8749031a155c72f8b89063e02d479e8b93036a13643c5877715ca16bc5e785a3075228bc1c5805b018a10cc5d6415b9236018c0ad41cd91a22e5413981cd08c22e745c78b9501cd07365ca8f3d17262e645b48955171d056e3538a2e80732e6c5ca8039171209cc5c78d4f173a039e2b98d0080ff3b9403f403997362e540738273171e2e5401c8df9173a3fba073cf3d172501fe1938f36807309cc5ca8a41171e2e6479e88d1058e073418f80390ce2221c29b842902b500e64688a051732139c0c681b508c227d40ce8b9d1cf627c42ab84290bee00e48b980e7013201fc1ec432193ce0c82520c27316d22e745b78b95171e3402283ca0511a245ea139c273171621243888979172a2344163888704e62e543658b9b0a0e15ca443cb9d0f9606b22efcb8914123d5a2a3cb9d17362e64214894d1aee177a218cb8b0b8a2fb2139c833171621245b78c630a0d056e5c7855715d60ecc5c7824d0a36221c0c38273055901a632d86cb1e7a05fc5b78e07172500e65c78557031a2dd4883815b007210c40348a4089c3133c27084c885b3134c2a383f505b1115e2038456941b23742394413915224a420944cd801613324e5c9f10ddd18367428d25088a18324c3cedd1de213a4863449b93ce126a4adcee5064d1f0e5b79198892f3f447e98ce1092e04f2309c931125e28cc81044d996c2184a186c4d906191d1667187c30e8906be5c3864d03da06ba10ac85f042a282a495cd690dda359a48cce851a4a2ea248bd077097d1e7677890dd0f3910f621e8cea8a9b38c4496854d20d924367738ef91b7124062748a8891ef36745c843fb9c7e0fec71e45078a0e2e6c0e4482997322e743628b810aba397a3cec4e92101141e2838b9d165e1f2c5b48b9512ba286c3ce8a7f146e237424747c790c20e223d8cca91aa21a5a3abc67d1a4e130421182268e8b3d7c117470793d21c1a317cedd1eee25b4505461393da1d12115c62f0c2645d2107c22b041e23da383cff9172118367e88fd31d0a357455e86d28bc33abc8068c90828f051c5c345df94ee2dd22eacd51092115368ee813c8a2f34f436689e916e1141e5cd85068a1f279c2354507971e2e1c30644b389921dd428143ef8aa214ba19bcdaf08210c864a28bda8483272c4e18240858f19bc57042ab959a4662133cd2f174508f64a2909a804f009c79e8b948453226c5384225a0aa3622101c1c1036a318a0f9ca851e6d079e6f18bee835f07bc1634177958e1d7a0b5c321214102ae25084ef1249009e5ca8b9900c6196c4f78b9b004e2dbc180820311aa3f0c0178573173a0d646a7895d23b61edc0548f06804f2e544f7865b004e257c7a4402797322e546998b971bf240343ea8fad1fc22e6c32d8f6d1e863cbc7df884b00c62e3c01387c70f620d044148fcd18c6337c76e84e902fe256c72c85e103e6177c2ea8ddb1de22e246a9831f08c62fd46f18df70a2d009e5c78b99172a34cc5cb8df9173a2e6c32d8f2f17260724365817f11a245744ad81af0bc202ac1338027096614fc8c040279bb6002c5c78b99172a2e5c6fc900d173a3f844f78f6d00c608a4013850f044a08846e383ef191e0cda055cb951a662e3c5cc8b970cb605fc4ad85e11bb6002c0d786cb16c237e45ce8b9322ba281446888b5141a2e6c0e48e29201a3f847b68f2f02d6079c2508177124a0cb45688757084602ac1558f5b0056261c551823c866f367c4b78ac30555099e5cb865b02fe2e646fc8b9d22ba234445a86cb173627bc6ea8919121a07cc1338e59173e0e9c38390bb14020cdc62a8a6f149e2944480433794d22a8448b85370a0d02ae49588d1172e37e45ce8711015606bc4f7865b0a1e0cdc6808e4e815702ac3598b3914d10aae76e8ddb19be2e3c7a18b951b8e0fbc6cf8afb15d20aac131802f0a9a37ac6f44d0184c600bc2a647578a7e46020f3cb8f17322e546fc8b9d00c6009c51f81e71c1105ae5cb865b02fe256c0d786cb16c223445068dd510962e6c0e48b9913de018c48c890d09de07cc6938e59173e089c47d89010e0e42ec1078d010a0e0c7c0b58343153a29443ab491796c22d9c4f7865b0b2d1dd60c389171489143e4258ed1176e143a114c0630eea08a40134e0984c63812699cb9517262e3c5cd865b1a6605fc703ce7b1fb9362e7148d8b171d145e57d840f1cc2145a2f0c5e120b538161898dfd805e0bba6fcc7cb16d236f26f5cd3b0d9937a68368a1c83e724340f94bf5836a2e6445a8f5b107e00ac4c3822515462fd42dc90c49bcb3cbc8404de19e1e282a6ebc65b1a65313e5c98949189d34ce5b48d329bab2e54502865b1b6a20920f9c9ef03e63aac7dc4dd18cf615026e6d1010f81285e86e8a169b87) (ReplayFast.packedGroup 6 0x3a247488fb316563f147ed870883031adc2f0416d90ee09aa0b3cfd91e6e3e640524131819e1892096c06f0b6503ee222838c81f32a2424f40e79e5636f2052c7950149038600f8b9b171e098c7c640df8cce3682060c64f02fd02963d487c2808b3ffc3ea804481131e2c4ac404987be0f945d34045963628ca01ccfaf14dd00d67978b931d12465c7ac8f5b1d062a441f38c491721007e00f8f3d1729007e5ca801f006a23440474035806a2e2c5ca8b9b173a2e3c073401f91a2007c5ca8a0500722da44ae81d5009100e601a8b8900722e5c5c98b8b173606d45ce8b8f084e14dc194401f80722e5c5cc801f082a2e6a00fcb95003e28243348b99006a2e2c01c8b97008a25745cd84e7036a1354254404f851a11e2022cb9d172a007c5048669173200d45c58b9300722e5c5cd84e7036a13545c784a91cf63014131401f973200e45cb801f082a2e6a00fc01f006a00e45cb8b99171601145cd820917122da45ca895d140a139c01a8b8b036a00e45cb84d5009e2e4c1fb87cb0112196c25440899f7a2e5c26a84e702ce180c2a791470eed013e18584a8808b2e6401a8b8b00722e5c5cd81b509aa1d2a00fcb9d173200d45c58b9b036a00e45cb84d517263ef42738b95140a007c5c488d1098e2e3c0c68557008a476470583ed030235fa01acb9501c225745b4901501c21f2c5ca895d16d221245c98039172e2e6c01a804f171e037c0448b89172a25745b483a10a6e31bc1d186711c990226044857322c628f451d8e17140a27d2044c1c909de18b45c480a50e7e3104044856e814b2e2403084ef1f6215ba044cb85030e05cc89190b8809f2e2401a8b9b09de00e45cb8b9501c21f2c316895d17262e645c78313031a00bc0e482d900a242e40448df50462013c30483f90152120405240899e6a20045cc8b8900c2088443c838b0aba154c23d822d116e0cda01acb9501c225745b48a0511a200d40ea8048806b2e6c0e480e116d221245c78313172a28145c4895d11a230ec6eb8b9307ee00e45cb8b99006a006c0108023075202640968b4d0d4e180c37f82d500c6118402385bb10621d7419287030b46123c5108922806b00d45c78b99031a2e6c2738039172e2e4c16c81c901c21f2c5b4884906262e545028b8912ba234461d8dd707ee18b44e98831011215c416a816d1732139c5cb887908f62a9445b855d0aa632cc2a080c1099e36bc07c80fb008e0f0426b408997122e6c5c781c920ad012616389d300320e8a01acb8f17322e6c01c8b971726072407087cb16d221241898b95140a2e244ae88d11876375c1fb89d31062012401a83a9013204b45a6878f0dfe0b3c16a8089008e16ec65b83250a82168c47e403591a203845b48b9512ba281401c8b970f962e6c3168b9307ee375c5c48c3b171e0c4c4e98b99031a139c0e480350ae20b540b68b9909ce2e245c98b9710f211ec55288b70aba154c659854104e604cc0988cf9018100d65cd88d101c22da45ca895d140a00e45cb87cb0c5a2e4c1fb8dd7171230ec5c788490626274c02488310df22e640c684e705b207242dd83d3006a015410f87a7223608ec477826487a72e6427388d117122e4c43c847b154a22dc2ae85530ab615042708daf04e505b66668055228a03e2060cfa3075a05b406042658e061d24456848e8437011c3af418197120c7c1328b751be2016c35340e197362e745c783d28183060410d80e101812a2665c86b0934732842788eaf161e3ffc450895b14651c2640d87088f871e2c25b43ed89aa1f0c8da415b822632e40ad42739726268c659841104e60fb45444a6f9f6629ba1f6cb9301320fb43c748fd813204b48ca88fc9513018c49185a3075a0e2c1f38e148bc32bf46508e910bc128ce40d8fd90e132a2425b4117942a336c08b45f59716189c38485f5047524e67d984fd127233cc4308a32951314543c54a77905212da537cfaf172e24e467985150f1612dc0c9c1931656256c3be8fbe94a33ecc49c4a4f9de213a4577407f9dba01fa520ce911d5e2c6c7ff88611fb228ce25b8515105101067b08040945f2cfc7eb44fd89fa2c724eac4fd1f95256e5648b1c92732b247e5492d9ea63d9a48dcf51162122be7a88f66910f2ae4568486392722b0a005c00b158521868058b30908f402c54b4829a0162a5240dd00d16611ea68068a968f17403454a437193a60dc44ea460f813e183a3bfcb6917391dde8e3882884cf099c5cb429b90c60e22141c1ed0535007600e8282844721241114775934e1ea22c2c1f10b09166e73d859a80ef01dc5c74079836a01e23a1c113103519de4578b968c5b10746af46138caa476a2fbcd131725159e0d285668a4f257429345af836e1dfa2b4c1b710c1151e0d5884685b315ac16c430d8ad20c32094c1291711014e1c080528997132c5c744f597d22e6206ec39101b9043e0878b9888371d0c5cb43c58f9e18b2124c41b04910e4624f892c864f2b3433b42d1916e2f22052c0a508f100d601a812f1b820b445aa42ab8e8a453a139cb89025e08a602a841084432e6427a8dcc839b09548b74191916e06420adc3c51bed04d65c182290719032e2788b0e818b3b744ad40b5997e325a03bc0a700ee1592052c55d220611ea022c1b5063e011202ec135145500e65cd8273172a00e46fc8b9d171e039a01cc273172a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16be01a8f3d172911ae3ba846a8adf0bdc84c444b8cb6112a0c9c035170e280c0c9449d9c8e30fc24e455f971637143218af88ab722b42b44541a16e2902291c65b16d2228a240c90d1e6d04de09b84808327064c5cd44d7971a2b7c2f88c4a859b2e6456f8a2d204d064e01a8b8713d60b342bc8b8f048e2e540c983c90ca2234478d4193806a064c5c383ed171511be30b8d8488bb2e3456f86d4859b2e1c5ca88d11879095e0e8824883272e6c01a8b87059a06fc0c9857908de095c5c485ef171d064e26b8b8d0326117226bc2cd05ee06fc5c48e39048e2e3a166cb8d032600d45c389eb12a20b342bc84670caa2e540878ffd0c550b367b684d71e5a376469d8dc50d9a39545c68b8b0c86384c49982d51c36311c7738ef11df236e479b8e290cea08046c18e610f3a064c5cc8fbf1f5e13b452784f1006a2e547a1893d131a246c7a68ca11fc2437c26d8fff16560b320c9c035170e27ac4a881930c9e283c46889da8327064c17b81bf006a2e1c5c48b8f048e17bc71c857904ad145618c86108327135c7968dd91a7637143668e55171a2e2c3218e1312660b5470d8c471dce3bc477c8db91e6e3f8433a82011b0639843ce84ed149e13c401a8b91154e24b45cb877d1f5e2e547a1898d12362a4486f84db0082256c7d9819313aa33cc2b98cd51faa2d047b684fe89c3161c35f44d7818a2e6a12bc65104ae31a472044c79f5e2e5c5ca8f43131a2bf46508f4d1d223abc744893887532e5c5c580e310f60ea2237c579141e3b3222ac73d0c1503165c380c50e2a2e22062cb95018a2e645a58b8d15be00d44a48b87140a373c2858973117a19547ba40c5818a15cc01a8b9512922e1c7ba8b8f15d6404419bc3b3076a361a062cb95006a2e1c4fb86fb1e8600d45ca898d09d234ec33a8e1304020b5472a84ed1b0639845278ef11dba3f7c87c8afd170e27dc70d8dd9171a3db438a82e111a23f846a98b8f048e0c5422a82e905c62e2c18381c10c86171c1f69091018a3f0449e833707d103162748b971f5e117c3be8a41188e0314650445f972e10542a586cd12ea3714740909509aa355a062c0c510bd0fb644f8acb0e690d8e18c91c4806b2e6c5c383ed173a0d8c5c9915d171a195c29f8035172a196c4f788d1140a1af42378b8f049a1bcc57589df0a5a15745cc8423116a117c535446f96de36d222fcdb10abe39621f6c363170e375c5ca43c18c621b2436340c7837e0bdc2a584d5018e117a1b1cb9b171a11bc254803508de2e643ea8b8d15be3efc69d8b931e5e0fb45ce857304aa19d4709820105aa39542768d831cc2293c2788ef11c3637644458b8b1b8a190c3668c470f3a2e3c499890d172a3d0c79b88b512363d344968f6d1d5e143458d8fe10b2a206c1d983b512b2361c3c58c990a2a036c74a8fd916ee21d47ff855d1f5a0f041b144a99712178c5cc8821172911be5c983ed173a15cc12a894d171d117e0df82f702e22d44041845e88bb178c5ca8b99021e2b7c0ea85af022d115618a824708062e6a1f5d095125620fa112cf591eb60f8c1f588a483332e3c0cc82251a6e0372213cef1120110865c688c517110fb61f68b9a87f3256c59587d51f810fb65c383ed0e2a2e221f6cb8f048e23445c3831507da100c2bc8c3d17290fb65c78315048e23445c389ef006a2e341f2830705d219447bd8a0517290f965c38b8b1c8a171c56588d113de1a3c38586390caa11ba1efc77d1d1d0f4e5cc8b4b116a2b7c093845c87930bdc1e4403587a600d45c98b8717362e7412a8651172e152c20e8ebb172a39ec0bf43d3970e00d432888d113de3dec5028b94833336245c740e3972e152c5c584d502e221ec0df82f7067e2d440ff802908423eac661845501c6020c70041939f5e2e5c7d989d519e61454414819312b100d65cd8035173a15cc5cb8b9b006a2e4c5c38b8f173a3f748ae83b3076a39ec5ca88d118fa361c81d403597362e1c5c7803507be0f4c0cc8b9487bf2e6c5c9803510f62e5c5c78b87075206645ca43d38e5e2fdc84143a98a96091c19f88c0806b2e6c5c380350af2234461e8b94806b2e3c01a83a886572e645c5871f0f3e29cc19587648783063c34a43a9971a2e541238b9915be2e1c5c585c7116a31fc5c48315238a23444f78e45140a20843a48813117a18d4474877a806b2e1c01a8199172900d65cd8b87006a15e44688c3d172900d67978dd91a7637143668e1305aa386c5c68b8b0c8641545c7832d1caa3e741238b9b0cea08046c18e4709d23bc476e886315d22bbc2788b93170e00d41d483190fc6471419b8b9487532e545c68adf172e10545a588b518fe2e2418a87e303821134468823705450cde0e08adf172e10545c585c7169623444f78e45140a208440987830ede1da42d28765159e46fc68640359e5e031479b89871c5239547f08f6d00690b367df8b991f5e2e5c7098e891f6633cc7e28cd512fa3f5427f873707562a4466982cd0e0d00d65cb877d1e863f047d78b971c26246c7a68e91125a2c6c7578fff1fb233546768fb307f600d2194cf4312363d344968a4085ab19d468a42cf973a25a453f427382662e22135c1130a46127a132c6cd0a464322118c6750a46118a116c935195102d650a80b4844320a44ac42099e6e3abc7a688ae836b03b4767416d886a10dc0b64187961e) (ReplayFast.packedGroup 6 0xc5412391c5197a2e544ae8b4b172e152c0b1803517362e2418a81391b0e029c0dc803517120c545cd81391b0e029c5e08b8700d202cc2e38247238a32f45cc8b970a962e340b38057173604e46c38b8d172a1c5c5c68b87173601a40598b9507422e645a587210eda0d047cf829b068a24f467b41638fc62d143de8c570f662b3429181630ebd059e04a8247172e152c11d875f01c605cc88a8353238609ec27584df0fd20bec09d8f4082732e5c0348351171a2e1c01a8b9b0166091c5c48315197a47145ca895d17322d2c2a58167172e01a41a88001170e00d45cd80b317120c5412391c5197a2e645ca8b4b0a962e340e089ef0b8e038c02b81870e421db47cf83890caa1ecc3498cf704e204e20c3cb8d0e2e2e520b3c7e3168a1cfc4f785c718ae1ecc071852302c7015c1a5413991560d244cd4057970e171c4f78b9512ba2d2c5c48a3d024a1ecc532869319ee027c0028ce700ae18242fd89ab13b5049632c84fa81c72ecc11d40b3972e152c5c583a901c60cfc43d80b30cb62da42888b88817f2e1c4f78b8b0b8e2e6401a8b8d00020d441a68b951696282404d81a11966321c2d2838906921a848c38cf71c861a6488a8761060e027c54c4057824a015c1c540ad81360e22052c6310e7101d610a806b9236290419480ad194101a65cb806b00d2046c5c740699f5e01ac5cd8b971e862e4c5ca898d1e5a34ec33a8e1304020b546c18035173a01a45cc806d0a76107412a86b90a8601d472a8e6109da386c5c686431bb231046e286cd188e1eec2788edd0d6e32847728fe11f7e0cac7bb8f371e9a437c7ff8f6d030d01d65ca841d171a2e1c05e864d10ce214434d8c4113ee171c30e8629208e1e348824069972e01ac034811b171d01a65c78b89065a34ec33a8e1304020b546c188631dba2ba45c9806b17362e544c68b9d1e863efc5c680750c86354c7968faf1c3637647148a1d1c6219b42788afd014a2e1c5cb806b173601a45ca40a59caa222c7ce8dc51eda3b9435b8e9119423abc7ff8b2b1dba34ec3668e131c5224cc2748fbf1f5e25b405f8fbf17323ebc5cb8d3b170e25b47878f371e9a3a247d98fc519e602947ea8a2f1fa613fc5598ab103262a4205fcf0f1fa2059a03ac06b173a2e6c5c58b8911162e4c5c3865b172a25140bf406d972e10745c5867706de058c26a81710a7609540df82f71e8d01ae5c78b87017e193c035803517362e4c22a82970b8e27dc5c68255172e0d5429d841509ca042c2ab8109172a38446ac88dd160e2bd4585912915da3b142378ca300da01d47508ce7037a138415b800302721f0205fc29708aa2e340358b9b017e00d20dcc39b072e047a05fcb93170e2e5c5c483550a7610545c7824d0216155c08480bf0372014418a82571d2a0ae446e8381140201dc05382b31782377417482fb04da116c25891bc85732e1c2e38b8f17120c54126810b0212095c74a91c500a2155c05f84151e662e4c5ca835509ca2bb488a8ec5147201dc0539043064a1d7c26984cf05660ae45e084e10f4a1e848308ba715e62c8c5948a430276164c76987c088b72e5c461845b027621e214bcb87171a00d45cb8b9300d611545cd85411dba2e3c1968e131a760b5470d8e291c621054620855f21623b9433a82011b06287479686b710c613cc33684f11bb2371436685c71fc23db43be86431f5e2e544c68b0f1e86131c6508f3714823ddc7e08933147a3954428865b22ca2da414b4541971e00d45cb8b9308aa3db469d86751c26080416a8d8310c6386c50e84f31c5238c41968b9b082a1df47968faf1dba19b42788fe11882157c85886b7172a263458785411a763764709803517363cb45c6806b0c86115416a8e1b0cea08046c18a1d171e0cb47b68b87172e2e4c43184f31dba19b427884151fc231046e28e290abe38c48588b951dca1adc36689eb12a21df42638f371eee24cc72a882d22c515067e0854086c7043c08b432b971e0cb471480351c26376469d89331ff20cac2d7855e82732e1c2e083630d3504965c48139024911565c6806b173211545c98b9512922e1c7228f7509f719542d2445597262e544a48b8d00d62e1c7ba865512922e640878e45116a1f1a0ffc5c70e8211520bbc78102ee2ea2035cb9b172e00d45c5806b082a3102035cb9909f62e1c5c48b9b172e2e2c26a8171172600d45c68b8f13d6193c2d981bf05ee091c5a882e703fe100c01485cb063235845ca80cd1882239403590011c4a001446e838d107a049a2d9cb8709f62e243278b9312a22e645c58b9b172e00d45c68b6910ce2f9c5ca8a09169630940df916b1f6e20f47f4916310561e6a27dcb8b170e2e545cd8b8f1bae13ea2d7cd4d1882107c65844fb848e0c5420141bd84f626bc18388fe8237046c5ce41b98216105c12382f7037213ec668806d0379157e6ec855f171915be5c78315048e008401180bf17d60aba195cd3b18562e1a0c9c6e7095d02ce123856e806b064c5ce80350ae62e6a01ac035170e2e540598b8911a23892059c035016616bc0c98b9d170e2e6c44583ed171501165cc8fbf008902ce01a8b950b5e064c5ce8b970a7609545c68b87171e16cc5c585c705c228144a288d1018244948798b890a5602cc0e083150aba13145cc91c5135a2b7c45a832b198116ce5ce82550fde2e6c201828d0c6d)) (q (ReplayFast.packedGroup 6 0x34740629131171a37643218c3712da36e4317891b0bc23a444c681a10b29031676e8d3b0cea384c03b82011b8a360c5748e551cc219b45c386d11aa204e477289931a3a3eb42ae8051173625345cc87d51e862e547df864f13de3f8486680c5171a35940de82150bc23d647ad8e830c9620fc1d88ead046a44fa0d0cf2f041103165c389ef1716193c3d990cd17322e0c56585c71fd60312058cb8713de14fc5cd80bf00a22e2c56585c7171202c45c68b8f025a0ecc1da8d872022326413d80db086e2ddc0d0828f239106867ae8291148904b629f85250bce10d421b8296817f02fc2b98b9a818b0a0c5c540bf80a22e2c56580bf170e2e2c2e3865b13de2da419e885111a202ec10c8bb6817f2e1c0288b8b017e04b45cd80c503421c545c341a1971e2e1c0288b8b017e04b45cd8acb0b8e2e240588b8d04e22bac08483b51b0e210414791c91e1103160628715171206845ca42979b0e09ea141c5830e161a3a13dce95193109c65ca8b99169628b410289ef11a21af449e82cd071904b65c98ec304f502c65c389ef00a22e2c56585c7039213bc030831b051e2d143d988d114b627144f2838d0e160ffc32e80b10e761a3c09640bf973602fc38a8b86817f02fc5c48b8713de15cc0e4831b11a22d147bd8a05172909be4f788d111f1042e1f68f2e817f2e3c01a8b8d00a22e2c5658b870b8e27bc5cd82970382042c5c48b950dee28244ae8b0b15ea2c0464088dd04de01445c58b8d1736107413881d103a62e544ae8b870c9e34fc28d8bad017e2e646c38d0707421162137cb9304f60a0c1374297971a2e3c0288035052e2e1c38a8b8884df3b543828be482172e2c56585c7038240f44f78b9512ba09bc5ca895d03a2074c20e8b8b038209c44f7853b1596171c085851b1732179c51685431b0e28041a8834d1bfe2a7c52b8a550d1e1d8442e8d710fc909be5c9827b113e2cb4270870504dd0a5e1388b8713de2e2c56585c720220a3c3478e430f6629345318a570e160efc47c838d11ba1f642608b9b178e2e52147c30710a238e213dcb9310d60a3c74942718ae62e6a0e6c6b7134506f65c7832d1c52384c69d8d51126e417c2748f0e832734ec0c941a193de234437c8a051d923dec3288d0a832704e47408e131a76371424f8e1b1716311c0c981ef0e89064e7098d3b1b8a127c70d8b8b170e04e46df8c46830f176415341678dea17920a0ce8101b902ee5c38b8b0b8e36aa028cb9b170e27bc46880510de21c545ce8577172e14ec81c8e7b083a14b45c74051830e23445c3805106022e52028c141171201440b380bb1735059e0a08b9d04aa01445c4831b172e2e1c5c98b9b173a15cc0b3418782822e244688051172e2e1c0c3819308962e520c9cb9700a205045c48187173602ee5ce80bb05c22e520c3cb93173a15dc12a831b170e2e6c0b3c9ef039220dc5a28d4882832e1c4f781410df22e520a0c051173607245c4831b170e3b245b48c730fc619440bf8b94827f3b246a680c682772e1c3278857175104e67098dc501ba04e2086c64f1ca63b2408641398d3a3e72086cb9b09de07242608c7311ba31f2063cb9b09de072409c40bb8ae6342a02bc057173502ce5c78e29065a157c85840778402218a03accf701c5015e2728f8680a3014402b8b9d0ae62e6a02bc057173501a60d381a50cb2262a02bcb95170e01444f785790df1014602b8b9b170e00d403480bb0b8e27bc0288b970a962e740e68255076a0ecc3a78d87018d01460288715170d014601a8b97173601a45c48057171e3d0c7098d3b0cea080416a8d831bb2354c22f8e1b171a02ec3219055093a218c279832d01661eec76e8ee5132634742d78dc502162e5402884150a963db403a8b87006a2e5c5cd8057171201a44f78b8f0236091c12b81670fba0c54028813f11ba0dfc2588a011bba3a545e189350bce029c17882fb00ee2f0413687e90276043209fc035172e2e6c0348b8900ae2e3c12b8b8713de046c12381670b5e1f745ca80bb0b8e10542728b8d222a11cc26984cf030e00040bf88d11c8a24f432a8a5b071220442d140759f820e0c03a81931ad2359c7409095028204fc6ab838b19f2154c6d34193865a2e343218e131bb234ec714894e830f2e2418a8051172e095c12380bb082a152c6c38e95012a029c8e28ce7037a2f0447f82b71e8204ec6c941678fba0c5420a84e50a062d14339800d002a03644c28b692379042e12b810b175a0ed40e98840818f2e5c20a86730f7a406446e8acd02d21a5447c846508ad02ee5cb841509ca152c5c580c7067e21ec05d8251140101d65cb877d1f5e3f847bb807480af015c5ce8b97173610745c78b8700d2308c1d983b51b0e40445ca823713de3d220b1cd8702732804260405780ae2e3a059c64320aa42c471489e880af2e1c38a8b87172a257402b865102fd015e5c4831517362e5c02b841f170e01a45ca81630fc6361c123854b07422e645c680b3182e108c09c8cbd238a25740b38b99172a1e7c0878717140a24f46a385a30eda249a0b3c23b02e6043c5028e45127a351c0b389fb0711059e5c68b9915be1c5c5a58b9708a60f4c2d188cb07d21e0c493416393de257432d8c570c59015e5c68b9b170e01a40598b89062a015c09cc73f03821f8a02bcb87006a2e6c03480b30b8e2e645c689ef1712) (q (ReplayFast.packedGroup 6 0x371424f896f10c61c9c5c5802910b206842bb8b931e5a04a43108fe318161a447d78fe10ca240446a98c9d03823db45c68dd919f6190c3668b951e8641b44c68dad200a1b9c730914f0cda3b9435b84f1161e32847488eaf00723a247a68f371e4e38a4248406f80522e1c4f780451716171c42c8b8f1caa3b7469d86751b8a127c4b788630e4e2e6c0d08577172e3eb405d809515961c445c68ddb03823cfc3ad8fe106261b348088c0b1c9e1ecc5c98f2f086225346ae8b991f7e2e0c5ca8f430276036c06c8f6d10ea09bc41c889b226a0e34836865d00de40143468e61130e19b445a84f10b2217842dc8055107d04ee5cc8b970ba22e1c4f78b8b0b8e216405885771712282409d8423146208dc7c0413b970e1b3c5cb8b8b10b21c44565843117322e0c2e3875b13de2fcc1138b391676160c32e87b906860e1409d40459736222c022419389de12ca094cb931fc6307a022cb87173606842bb8b89008a23444b38b94808b00a45c48b870c9e30cc3688d51173639540d085771dba34ec33a8b971f5a2e543fb8f43171e25345cc8207171a376416a812912de4014714840f1cc238c43368fe11eda158477281ff132634740228f2f128a3c6479289831352371c0c94207973606842bb8b8f05ee35920ffcb990faa3efc76e8ee51326347435b85e1037a00aa0d0cb87034227bc468862b172906865c381a10d962e520decadf116a409c38f842312c2467a0d0cb8703422e544688a051cce251473d8b930a722e6c20e8eba834300a45c38b9713de23443788b89034202ec04a81c1171a0c6c5cd8573168a06745ca41a1970e23444f786f11712222c5cd41938f5a12420c0cb8b0b8e182c0ff81de820f1f545cb408d811a2e1a06bc0651d5d01d64588891080e32cc03a40c58ba2396422c8fc3127502fe29983ee811b170c63089e5011902ee3b98b8a81632e1c30a8712812b041c5c540838e760eea014c029173615ca03bc3df1f59019e55391ee80cb42bc49640539b323dfa01ac2df14cd00a6014803517263cf45ca4035806a00a45c389ef0cb6014c29f915d1835014e5b4846712ba2e5201acb9501622e6c0df82f717322e1c014865b13de01440178c8b06322e3c0418e09171204e45c68943019a02540588b9b037e0bdc0148b8f1c1200d43e48b9900a22e1c0178c8b0632196c0418139171a03345c18b89128628242e8807713de14fc03281bf19160bdc00288ab214e014c5bb855d051a1a0406b4065871a1c7c032865b173220cc41780670ca50196180911d13ae181c293895f20a21c041468065194a2f7c693880f013e0de45c34095972625146ac8833105e11bc8828b9f00ce151c622902d02e63f1a041c2f7005e281a03bc029172a2e1c4f78b690df100a6058802917262e6c7d282e1172900a60588b9b05ee02545ca802907f6395469d8e1301620bdc5cd888b1aa22e1c5c486d10176371c25680831ff203140288fb71f5a064c7b6867500ee3b7439382011b06398433681991dca264c68e8fe11e86011204ac03520662e3a041c1ed211234d465d84691c4d00a65ca80b11f6e3eb40d0842303263db402880c517321f547df8d3b0cea384c03b8edd1caa1c9c10080bb1b8e360c730866d1736222c6a88b8717121b4425681991dca264c68e8fa50ca2100c18c8fe105ee04e401480bf02e600ac1c68419037a3d0c0c04029970e02c45cd888b08060c647d28651027206840c989ef1eda031429f8d3b0cea384c03b8edd1caa1c9c10080bb1b8e360c730866d17121b446a88391095a06fc7f082f700a209e4041809f012a313443a838d00520014103822f16da311c6ec8ee5186e264c68e8f430089060679781808333371c1c88e1303320b4a0dece2511be227205fc0cd017d06860c98b8713de02c45cd8fa50ca235248ad4193970e02c45cd888b0e2a2e2209ccb891412309205dc0b1017603165cd8b871f4a19445ca8b9b085208dc0bf40bb80a2064c5c389ef173202c45cd8fa50ca20bdc028853f01761d440628b8701622e6c4458715171103160628aa3025a35242928529084604e2062cb8700a202c45cd8fa50ca2100c18c888b05ee2e545cc8acb171228240628c25071a226c48a4193970e0fb45c941398aba1ca2096c71f017f02fc5c640c597121a6c05fd033171d02ee29f8b8713de171c0588b9b11162e247d2865108061a4c04f8bdf01761c545c340bb9a9214a41468b8e80cb1284277806481632e6c2b98b87016202fc02880c5172602ec29f915d183502ee5ca8b99171602c40288acb0ba202ea062cb8707da2e2a05dcb8b0c7a2e1c32d89ef10a223440bf80bb050a2eda058c05117162e1c05883ed172502c65c38b8b00a202c476e8d3b0cea384c1008dc51b0639547308ef11fbe01dc574866d09d243e401a853f1fc22e6c05f8acb0b8e3db44f788d1138a031429f8d0b0ca2036406d8d491d7903165c48d51095a1b4432781931a923b9460d883709523eb46ed8b95018a2e3c6ce913119c6160a062cf43008b2e643ea8fbf1dba25b46dc862f12361784748898d03420112058cb8713de02c43278d4900a202fc5cd8b8f129a2e643ea8f43172a3efc5c380b10da23db429f8edd1a7619d47098077040237146c18ae91caa39843368fe1171614942948837025a108c2a885551f5a354409c8ee51326) (ReplayFast.packedGroup 6 0x1465ce8a2d0cbd00fe66f8af8804f009c1238b8e806f2e7401f8a12804f2e1c01b8027173a375c5ca4045907e328201bc037172900fe63b86c4806f2e6c4688027173a25745c389ef007e2e2c01b80511c2218ac0bf8b891d9219446858b8d07ca3b1c8e2403f972a2e1c0138b9d12ba2e6c0df82f7007e2c5c328817e807f009c5ce8b95170e27bc37c403980920df201bcb87004e2e745ca895d02fe2e1c4f78039171621642e380b1006e23443928027173a0ef45ca8a05171e2574327865917120c540228ec9168a2e6c0e081c9171a00fc30d8c270dca1b8c161829f0cf6267a022cb8713de23440138b9d0c562e5201fcb8b10b233ec50288d10b462b6c3a48c31115a18141c48703110100e60138b9d172a25745c3817f171e23440138b9d172a2e1c4f780451d9218aa01bc037170e009c5ce8b9512ba05fa01bc069171e009c5ce8b9512ba2e1c4f786510c9e196432a8b89062a00dc5c588590b8e00fc76489d1139a0b8c0e08cfb00722d2c092880505360e241ae85ed116202a46598bc119ee0e3411d86ed184e1fb403740399caa34ec03480370ffe2e1c3278d53171637145c48651004e2e6c01f8ec9193e37643668b8f062a0b8c0e081d11eda27445ca86590caa190c01c8b991f821df420a84e51e8638a46c58053222a280405381b880a734ec33a87ff12de2e2c6e28b870d9a1d0c8028e611dba3b944c988630e4e19b468e8fe101763ebc2e3885913de060482189c51e5e1ff435b805280df1f8450f403f804e2e545c38b9d13de1be201bcb8f170e193c5c483150caa19643288027173a2e544ae8039008a02341d18b9920fa2e6c26a82e90ad615c420a84e511a20bcc01f84731402029c73a811f006e0e4c5e4813710f101a65c78027173a2e544ae8b8713de00e45c68069018a2e341898b9d12ba27bc086809517122e6403782dd130a01ca034cb8b10b2171c0588b9b021a07245c48a8722fe2e640348ec9193e036406340c5971a2e744ae86510c9e196432a8b8900c22e6c6fd8c9f17323b241d14095973610544688c411d920672034cb9d00d20e8a046cec9188235345cd841f1fed01d6274908080df3b24547813e80d70e447184053923634ec5c3806b14823ddc6508ff91eb23d6c74183eb1a061a5a01cc027173a2e1c5cb8b2f13de2e544ae8053146a2e6c01c8ec900d22d6479586550c2601bc7654039970e2e5c01c80bb004e2e745c78b9512ba01140bf406f932e35aa029cb8f004e2e745ca895d170e2e5c01c80bb00a601140bf4053973a25745978ec91b5201a437e87cd0f9e3cac1a085b5132a399a022c6510c9e322201ccb87004e2e745cb8b8d00722e544ae80451d922e3c1898b4502fd01165ce88cf12ba0cec32c86551e5606b201cc1cb03620252014ce89179a019a013c1a10aee00e40138b6917362e545c38f3d1726457441b4027808a2e1c0148039034215dc5cb8b950fee2da45cd8027171e25340de8b98804f068401c8c4316d22e1c4f78b9700522e543fb8577004e352429f8524804f2e340148b87172e00e40d08b9b188627bc5ca80450e1e108c2148b99004e2a8c5348d490a7a1574394871d0ca63e7c4194045807206842bb8029170e2da46218b9b008a2e54029915d106d014e5c389ef10962e4c3108c0b128a40dc5c5888d12fd01165cb8b9500ea01145c38029034200e46218b99032e014c0d2865280a72e640cb85d10c8901160148039170e27bc5cb81a118862d9c5b08075173201145ca8b8d004e038c0148b87172e00e442581a117362e341018577172a01d45c78b99188627bc277806f1a7619d45c68ddb01f225bc4318029034215dc01c8f6d172a01d45c78b9717321f547df8b871f5a3f846218b6913de212c76e81d903de06bc3d9802b047a1b9c6a98b8b1b8e3cbc4ba8cdf072240146f4805315d219b47a1914f039901be06288d1007206845cd8437171a2e1c0148075004e2e5c42582030aee2e545c789ef18862d9c5b08b99008a1fdc5b4808d071a01bc1c0851b01fa157437940fd972e108c5cc88ab171a2e6c2778ea503ca3d241cd84130f0e10144c4831f1ced03161ab867d11ba02341c6889b044e084c60c8a31173e2e2c06283a103262e22071c50711a2281445a823305860afc37286e31b6e03f203acb8700724574014803903422da42bb8b97170e2e543fb853f183501be5cb820309de1d5a022c597170d00e60d0857700522e1c01c8b09171e01145cd806f170e27bc0df90111e922e52037cb8b0b8e01bc5c39011027501165c781a100722c045838b0915ea15dc0148b871736038c5c588590b8e04a420e89ef16ba2d8c058871517120c5409d8651202232742d081c103a62e3404a80450a72146c5ca8cfd1732043c03a413b970e27bc7a48b9480eb0d045ca8b8b0b8e273432c838900ea3722022cb87012a27bc5c58b930c8e011431088990f4a1e844df8c58825300a45c380e3171621645cd8b8f034200e45838577172e055405d8acb0e22226c5c68c9d0ca227bc72787b308620e32071cb8f034215dc5cd81bf00722c245c38b9513de40447a440db88662102037c1c1039241145c64045970e2e2c2e38859083a2c5429d80e2807306842bb8b8717362e3c4f7806f007220dc1da83b31b0e40446a4403997362e1c4f78b8f1caa3b7469d8675008a)))) (q (q (ReplayFast.packedGroup 6 0x2e5c5c48315019e395c130825f14022fe41b484c0817b2e747ee8539083a098c7db8e7b07660ed41818489107214c45c58dc51b0e2e647df855d0c86367c3de8911099e033416f8c4316c220944178b6703e62e5c5ce8fb7003e2e34354841d017a098c29884890f7a133c7c18dc51b3e2e2c48883d112de2b343218f431dba3db46ec8a090d3600ac7148d8315d210c45048b8b13de171c3968f0d10463e02218cd3d0d9a37a4336914120ae2e2c3218dc5172e2e7420e8faf1dba35441b286b71942084c7e88fd3155210dc55786310da61ce20f9cb89062a36bc5e080a9101103365cb8b9d083a098c2988b9305b214e42448f831b3e0f444b783031f7e2e647ee83b3076a361c7a18f2f1f5e3db472a8e570e4e0c6418a8167171235447148d83141243247308d8b0cda1adc4c084312282328424882131a7a193c0f980cd1821059e3258dc30ac501a65cc8b4b15be22d40b3809b0e3e01a20efcb690af22e3c63981df171e2da421f801f171a2e5c2bc8b8f16d2112c5c58805169631cc22981c108a9114e5cb8579171e2da42258b8b003e2e344028b4b18e60ec418c8b8d08a6179221fc3671711077e2328b9707063f045c98f4309ca1df420a8edd1caa112c6e28d9f003e2e2c48883d10e4e25bc6c18e610cda2e343218f2f1f5e3db46ec84670382074c0e8843f08be0e146c586cd1a7a31f422b88dd222a077a233cb970ce60ec41bf8c03049111961b38b8888bf3b7472a8d9f07a21c9c4b78d831cc219b47148f2f17263db400f8dd9200e099438a8d8b053634f435b898107de0d2475781c519423d647ad89b708b741dc1b385d488af31f423e834088ab2e3456f82850bc9092612489b088a7178c22e444b85fa06fc6208d4d05ce107c43b443f8a72146c2c743b18ce60ec472b4337866e0b9221ccd3d18fa354a21bcb971fa23f4c558843f17a510c67d78f431e5e064c7488b95172e06841a180651e9a3f447e98eaf094a2acc7ff81b316563a2411a4417917637645c68b8b1b8a190c864906288273284202ceaf07df2e6c748822087d73d34195cb9b115e0caa1f2cb9312a23b0c1a08e5a873707542d24299940a2b4c45a82990b461ef449240e1819e0c2c7018b88803f2e541cd8b8901c22e7400f8b8f1736072418982f915022bdc1858e5287bb07140b143d391120e2464388968777254483743b184be098450043a98b463f921d1cd51022615345c4439b97362e3c00f836686fb261c1be4397872e2e7210cd0a50432262a1cbcb2f00a10e4e5ce895d140a07542bf89f5050e0e8a1c8c5c50c010e165cd8fdf142e3394274834884d71adc1358f9c86fb33947ef834886f323444448d3f071109ae1358c8486df03b410e435d93ce1be21a5c2f7037e2eec201432ba1be0caa1a4c2331d2241a406b822085f73bc4148906b00ca08cc17d4345973a1f3c4b28a1e85c7450435b82e2868706840e280650466084a17dce9105f5022627e8088846b06f411a8958867b0bdc0df8e388677361c173432b89b608867ff895b04410a7e77890dd053d0c06757906906550bee58d82fa820f294408342fb83723abc1808958844307940ff8220820f0ca417d8fbf0efa041a192cf05165606e419284a686573d34744850d065100265a3800885f713f417d43299e0a2cac0dc84b7064b20a40f2820300ee2dfa180c2dd10510bee0dc81e514ed0bce2118a2d18450bc6189840305be3dfa171cca104250b767ff81e480ef01dc7d7400b81f2002a169c2c300150b3e217800a859b25c400540f981f225c2161c1e712e10b063aa875917410afe47a8d8914da25da15ccf43027d08f66508065131a08f209fc13f00ca3d3421c42ab9966474a153ca050a150a7e274818084e33bc4835827081cf1744073429d882e020208ec11d17190a6e0c991410d6e3d647ad8e831b76362a0b3cb4b021e059a0f9cb890d9202920d0c1c503e505fe0bf8c8303410a5e85a856c85233bc4240428f8ff62ab439d42838d5e0a0a142c90f185a1132141c6ad0ba5073661c8bac8363019c78281e50362256414e8fd5039a41ec27f427b8cea01cc4b78d831c5212fc0358de90582391a138c4e91bc109be274813e847b3cbc83442139d5e143458d81bd04262562044c1e503f6022211ac78b16fe080a119cf430341085647a849c82ef19d4039896f10c605dc5748e610cda45040c98f591eb63a0c35b89bd0555084e7ff820983ca1e2a103c84d1b3a3b9c1ee40f98cea03e416a41e79176118c0f342039fb6444a0ffcfd9108d07ee7ec87a883cb3f6488941cd9f6a3f120e5cee7132506f67f0881a83733f8443041b19fc22a4a0d7d0f9123506864cc891a832713c448d4181a1f22bf20bfc999161d05de1c8900482db41b48024163950a282a0adca851e7104fe7878f388277475c5c340539882014a09bc177171504a60de8b98824b058c5cd403f9a6a00fa034c0691731047e60e816c822f045c5ca401d804a0072086cb4b2335037e46b80de81fb097c83e40e38352159a06cc4ed149d031e5908b43163d01160228eae818b37b46f7823f117102c65ce8b211686278204ac1fb03ee3fca046c01b0add01e67958ea080e7056c16a406f973a2da4167406983aa18d2029ca0511a2168c5cd84d5037e13242508adb124a2e3445a8079173100fe5c68ddb007d) (ReplayFast.packedGroup 6 0x8860038acb052a08847648007171e2e5400f8b9d04c62e6c5658711171a25345cc8223113622ac20c8535084646b44b083b3076a361c14390571711088e1108b8f1d922e6c5ce8263129a2e6478c8f2f000e2e542e887d51f7e3eb400f8dd9099a38a45658edd1eda2e341c68cf70b8a088c0fa8e55019e0c2c3938b891aa2282436e82c31b0639843368231037e395c18c8d1704ca1a6a14ac49b17250a1e69f8b5e84cb18cc643423197362e343218edd1bb2371405d84171a7a362424889810d6e0d0a110cec9000e2e545ce8b9b15961c4400f8b8d083a014c1108ec9171e2e6c5ce8263106e0ecc1da8d8704ca2e745c782631d922e6c41b83b50766361c4a68b99000e2e5420e85390a86122473d82d9003e014c6e28d9f12222e3405d8d3d0a620f7c7a18acb0e22190c76e8f6d1bb234fc63f87bd099e3e0c1188b951412174456587111d92007c5c689e7113e411c0f585c50f4631441df8a7903ea1d844e880cf13e6321a118cf2f030e065c53c823108b1099682b8b8884432e4c59e89e7128a088414a873d04c3171489642418bf609044cd42319156026a0c3cb9b173a098c4a68fbf099a03e46c18ae90d9a37a43368e291caa395c6c5829b062a059c35b8d511942124475781a10a1a061a110cb9312a631c44f3889f222d082646885a31446270c47d41f595961c444898d090ec20704649418796363d340de8e89096e3c1410440cd967a279c44f9120800f3b240038b8f172a08c40038b951d92033400f8b8d171e2e6c09286a904c23b245cb8faf000e2e3c0668b95173604940fa82211f823b7400f8b8d0d5239546ec8dc51b3e2444166872712e226344a281e903da304465d81f11eda09945ca8b9b1d92001c5c780cd024a07d400f8b8d0d52061a132c4e90182099469e816d1cc219b47148d8b1e8626040c083ef1d5e32846f08ce5038a3bc41c1845a84c30d9c5c44231971604945cd4221803e2e344f3880511a2281478d81d512ae0e2414385ce83eb3b240668b97000e2e3c5ca8b9b024a2e740f98b8903ea2e740038b95128a3b2406689e7003e2e3446886d70bc62b7c22e890f0382167a0fac11b173107ce00f8b8d0d52033c0efc31504c632644b181c119f5061e639800713ce234436b801f171a3b24066879f171e2c1c58582631d420dbc4498569195a241c17c82e705d2070435540cd800e2e545c78187019a2e6a0c3cb8b1736049679e82e10a2503360038b951e7a007c0038b95128a2e3c4f380cd16ba2d8c4688f1b04c22e3c14b800713ce2e544a28b8f019a2ccc46881df12e622645cb801f171a3c6c0928b990efa3f0476e8e5500d208c41e887270c8637644b886d70a263714132816d1cc219b450284e9131a3ebc7b686dd03e63bc47ef8f430302362c7488ce51bc2328475782211602335c0fa8f7319ee1a7c0c3429786ce2e22130cc4f0b8a1c941308b8d0bb61e8c2e2892f0c021b6436d869f0cf6102c0fa426186ce2e220c3c5c5030d07ce38a8d3d17321df47e08edd1caa007c4a288d100d208c41e88727171a190c6ec897113ce1b5c2898dc504ca05b4730866d09d226347b680e91e8638a46c5898103020fbc7578ca11bc2071424883671aa1077e6368c5281af035c1f74125940a234445a8adf12ae20145a581d521460e242c38287134903a65cc84e5082a098c29c85570a5e04241da8d87024a10cc3de84411c59033600f8b8d128a279c5cb8b9d083a098c4688a05019a28144688b9d04c610744a28fdd10720a741da83b3098a2e646c389ad0532161a066c0cd0bb624bc493811b1731033614b82948193051406440bf93ce235444990e2817b0d9c5c4406985aa10e445d40459bb237146cf8b8d1716190c3589063082e1b346a980c11a7900e633682e2800f2e6c5c98b97003e2e342bc8b8f008a23440038c4316d22e747ee841d04c639ec1818839172a2e642ae88b507862b7c1518fef0d51001e5c780bf003e2e5c5c98b8f008a15e45c680cd003e2e3c022857916ba2d8c0348b99017a2e545c688d10bc625ec5cb8b99082a3f0438a8d3d05aa283c5c982d91bb23d0c01c8f43171a23442f1897b172e1df42748ef11dba39546ec87151a7a002c3938aef01f20b547978faf1eda190c00381bf1b8a1b340b68e611b160e1201ccb8b05fa06fc07e84d5133a0b9c00384c9123e190443b823f09ba138c4948931116e0d4471d8483007103365ce841d0606148205fc367171102f65cb8b930a72098c2c783b3076a361c1244007972e1df420a84e91de23b7472a800b0e4e2bbc07c8b9305b23cbc7d78f6d1b0639844c383850326362c1f786cd1d5e371465084d50c96370c40e84c9000e2292034c01f171a178c4108b94808b2e545c78b93172e0b642bc8f2f1dba007c6ec8b8d017a2e3c2bc8b93172e3b7400f8dd9171a2da46398e5508962e2c6e286431b3e24444b783d10e4e360c730866d03be2e647df8b4b008a007c5c68b970af22e3c5b4844b1716077c69f8068808b2e246a980cf062a432406681d303a2011429c841d04c6146c29b8b5705ea14bc05f8d87140215541a88b73069a0f6c0748bc1082202a41cf899b14720f8c67c40459e5e3b745c98f430536362c35b8b89062a033c6148faf172e3db400f8b8d11a2281449e8adf116a2fe485183ab17820fbc0978044819b)) (q (ReplayFast.packedGroup 6 0x2ea20bbca1f068a3cac3ed8c870b7e16120b1c8eb14e902065ca8b8f000e02fc6708b9b1d923db45ce826301023eb40b18b8f173a020478c8b931d92098c5ca8007003e2e3405f8b9b129a04a20b1cb99129a2e4c79e8b9b173a098c5cc894d172626347968fc1003e395417f85131e86099209acfef03e502065c78b95000e02fc764808102362e62040c1ed03d22b2c09a8b9b173a1074131801f171a020409441359726254c4f3889f0bd610045cf410b821634f205fcec9171e061c5b48d5b17362e3c0c380bf172a2da4764801f171a2e2431881350a260c2c123840306322f5a09acedd030e2da472a801f1aa222ec2318b8d000e058c05f840f1bb20b0c6c18e610cda38a45ca8fad171e04d47e080cd1e5e076401581ef0ffa2a0c3218ec91eda371405d84171a7a3e7424886b70342032c0328e911d5e05dc00381631f5a3db405f81d9172a00ac0668f2f1dba061c5b48e55003e354445d8463171a1c445978b89081e37641618d831cc219b40f787fd1c52105c7ce86b701963a446398dc51506190c5c780bb1a7a12440d080651d5e2e6c09a8fc11ffe0fe45658d3f078a348439e8b590f9a18c45048b9916c62d747648b010852155c0d891031e9506c65c885e30362183425a85cd06320c2c24c417786523a247a18f4c82c72e3c0c38b691d92356c5cd8007171e061c05f8b95026a2e6420a80cd1e5e07640158c73165e30045418b691caa007c5c686431d923db45c48d51141218c40b18b9b173210547648b010a72267c74f88bf02120ed417c83191b0e09a20b1ce2902c6144c07e8d0511a20c2c43b811501d634645b241639dba37641698727058622ec7e08b8d1b8a02ec8648d3d02da453c73087bb0d6e032c24881a100ca3abc28683291d123d0c7a6413596d23b2400f8b8d0ba204d46ad8b88826b0f148d140bf830e2da472a8b6316ba2e3c5cd801f171a190c0038ec91dba3db46ec861f017e3eb45ca813517323f040bb81eb099a1c9c0b182fd037e144c06780d3061603545c48d511d82282469f86dd11760b0c6c18e610cda07d400f8b8d1d922e6c28980cf1712175c5cc80d301aa3b040df8b2f15961c4458382630aae055472b88950632264468b86331a42321c1d385f9042221dc0c784a123b22fc20fac1f51e5e088423e863313e634f468b860d12ea0c646c582eb13021adc12f834919ca08247784221803e2e340678b890bae34fc3d185c5165e2b2c3888d2116b20e9c3e6873d0bf221dc2d48767031e15745a1885509ea103456d860115b211120b1cedd030e2da472a801f1bb23b240038b9b171e02fc5ca8b5d16c604d40bb84cd0e4e38a45c687a30b8a07ac7e08fad0c3e2cbc56587110c863db46e280bb1a121d846cf8d3d060e07043a0873d122203e436682e71a42360c6f48d8b019e0c2c3e7866d13022e246a88a090dba18cc6c087391a2e1244797860d063207140b182eb04c60d22104c4e50a0507d656587110c763b0c5558619160a1d1a0bbcec9000e2e3c0c38b69017e2e545978c7315961c441c6889b2372242c5088aff146e0fc42df8d21048218cc6ad8b88826b2cbc5658711003e2e345168b4b0ba235b488f91530b8a1e8c0fa80cf06162e2450491a320ea2332074c95307c902fe0038187165e2d8c5ae8c73171e2e6c5658ec9003e2e345ca81351732105402980bf030e2da472a801f171a190c7648b951736001c5c78135173210540298dc51b3e24446ec80bb1a7a03e4366816d1cc23f0430f8b6316ba2b2c3888edd1eda0b647a182091e5e03a411081eb0b8a1e8c6848761060e21540e082e7019e2e246a886dd229e05dc71486b7092207140d0823d1e9a3abc28683291d1200a440e8b910772059c1d84221803e2e347648007171e061c5ca813501d208247978f431dba2da472a8dd917362e6420a8053017634f400587270c8637146cf891101f21b340b68e610cda3f047b6838d005600148a08e291b161adc6508eaf0a1a0ca47448f4d03420cb47fc82f906ce091c00e87b0817f2e4c4a98b37017e31c44f3889f190e269c2c3820f077e17d42d687810b8a250430040e997362e6420a853901d2163c56d8109076a234450285a30942361c3a484c9116e110c23d42099596126a09acb2f16d22e6c56587111d92007c5c68a2d1696174409a91530b8a1e8c0fa8209019e0c2c2258b890ec228248d181c10c66395c18c8d16830f2e3c5cd80071d92007c5c68b9d04c608840ec828704422e3c5ce82631736007c5c680071d9210745ca80cd1726253429c8b990a86061c5258a53116a37fa0c3c0071d922e741318b9b172a03345c98837076a0ecc6c38295000e3b245ce8263173610745ca80cd172620dc1da83b31b0e39ec4a68b9905b23cbc7a183df15061c4400f8b8d0c863b747b68dd90c6231fc08c8c410f7a0b1415e8dc50176133c6cf8d3d1222061c40b882f0fe50a5682b8b88850f3eb45ca80cd00562e4c4a68b99050e310c0cb822301c634fc2494287803e37642668f6d000e03345c98f2f1d922e6c5ce8263129a2e647a187d51f7e2a0c5c686431dba39543938265037e3fbc2898e571aa20c2c18c88bb058604e46c18d3d1cc225d411542239cb2088a132cedd1bb213343938b9b171a190c6e280bb1b3e34f448880f90d9a360c6f4822b9b1600e2111c22b08b1) (q (ReplayFast.packedGroup 6 0x7345cc407580ea2e6c28980cf1712007c5c686a3089631fa03acb991f823b0403a8b9b1d922da428980d501a62e6476081bf187202fa03acef109d223441708fdf1a323cbc6c5807519ca0d247d688831a0a0d4408a8b6481332e4c79e82e10a2501f600f8b8d00a6001c5ca8b9b171e3b245ce80e904c604a2029cb9517362e3c0228b8b1d92014c0928b9280a72e545cd8b8f008a371c5c580071d923b747b6801f1bb22e3404c8b6918e62d745b18e550a26033c069830b01aa2e246a88a0911760b0c86482cd0e4e01f45cc8fc11d82030c0298b8f17363b240228b8b01322da428980d501a601f45cc8ec1037e30e405f40539de213a417080c115de3cbc7148d831a7a0e8c73085611fbe261c672824708060c64041879100a618347d6834881872e3c5cd8ec9008a2e2c04c8b690a26035403e81cd173101f604c8b95000e17440618ec9008a2e2c5cd81bf01322da40038b2f171e28b45ca8b4b22a6395c18c851301aa007c067830b16c62d7463981cd171228245c6807d171228b45a58a09171a053c45a8dfe81870e5c0ea8f2a80fb18c403e4099972a2e6c5c780451716001c764801f171a2e7407482631fde2e645c48c7f141203246218825105e0b7c0cb80cd02ee030c43a809902fa088a04cc01f171a001c5ca8ec9171e2e6c0748b99008a2e2c5ce8fef1712032441780cd1a7a0bf413181bf18fe0b7c177830f062e20946218f430f923eb46ec8d5111760b3416187d51f7e0c346e38edd1eda20e44b083570f7a1544150828d026a13444398e291b063cbc7c1816701322ba413d8e6302c505f6318866481872e2450483a107fa030c22c417794120bf41c78043070211645aa8d310c66018c775416386ca00e2066c1971286188a064cec9000e01145c58b8f17362e547a18b9d037e007c5c680e917323fbc5c48c7f0f923eb46ec8d5111760b346e390c905861f547df830d04c63b747b68e550a26478472b87270616035418c8317023e20e44b083570f7a1544150828d09a221cc7148d8302ce398404c80c9019a04e47978d3d00720e8c2b040c99e861f545cd8edd1eda04d47318f2f0455026604c83e1019104d65c48a0913ce227c4a290d71da503a65ce8263129902fe1048b9a81072e2450790e681032e7429f8255183501e65cd8b991f7e1f541094045800e2b2c388801f171a190c7648edd1eda37645cd80bf03d207b46708b8f172a02045b48c7316ba2d8c59780831f5a1a8c0748fc111a201a403c808116d22e3c7648135000e020451b8b0702c613a47788edd16d2395400f8dd918e62e544688069059a1c9c5778971119e02fc04186a31f823eb45c78ce107f62e6c7648f6d171a34fc1b780ed16b2279c3198f2f1c52360c73089871fbe0d246728f9d008a0d9c12390ed17ad04d66ad8b8880f30cc488f863b1e5e04d455a8abb119e2814468801f171a1e7c69f80c10bc63cac03c8ea10c66198c1b78d1913c60edc1a381b0826b2e2469480cf026a144c6e280bb1a7a05da0b1c08116d22e3c7648187017e020404186a31f822e640038fad165e2d8c5ae8b69172a2e3c67081ed03d22e6c565801f171a190c7648edd1eda376469f81d9003e2e3469f80bf0102020c3518fc11732001c0748fad16d239546398b95171e33845cd86431d923b747b68dd908462c1c5828aff146e2d6422b83a11b0234f479782d501f2002c3938f43013622dc5e48d831cc219b40b18dc50d9a0a6c6c583ef070a1adc757845f194205f47ac41d984ce447c31d8d2300f22aec55a8f2f074211f43708d3d05aa07643518b99160210a4168809a83b305dc6e2851302c6035476041879ab62e220bbce5500161c9c07c8d831cc219b471486cd1b16260435b80d70922356c6a840d7838a068411980d682c72e6c27281bf0f7a140c0fc9096810702045b48b8f1d9207645ca80070102061c4678a0511a202fc5c7816302ee2cbc5ae8c73003e2e343cf8d3f0182178c795897b03e602045ca8007030e233c00f8b8d1a7e3cac5b48c7311a2281405f8b8f02c62e645b18b5d1d922bfc51b8a4716b203b41b789530c66360404e8d191ab6278c00f8b8d11a2178c4bd8a0517361054597879f03d22b2c388873917ae0ccc1a387fb08ea020c4d987790f0a1e3c48f88ef207a144c68280fd022a21da0f9c0790b523a844a986330cc62d0c1b78d1913c619ec1a387f5036107666ad8b88836321f436f8e650d75061e00380bf171e2e540408163173231cc5b4801f171a0eb45cd8acb1d92112c1c180bb0362007c0408b6917363b245c7844b000e2e3405f8b9502c62e6420a8b2f159634fc0c38b991736139420a8ec915fe2d641d0809b116e2f2422187bd08e60dfc6c34187830e3cac03c83a11b0a2e6c272841504ae1fac5008ec51db106c65c480cf062a15d41d881c1207a0be402388c8830f2b2c2da8895116e147c5e4407980f20e220bbcb9916d22e6c764801f171a2c1c5858263026a155c7508b891a7e233c2f180ed07120e844a98633103e39dc0848319181d058e5978c73003e2e343cf81ed03d22b2c3888a2d0e3e2d2c2e88b830e7605dc00f8b8d0f3e1c440f681e917061c7c39d87f5165e2b2c5168a71051e17444028b6316ba31cc5b48b9b1d922c2c09a8b89141231fc8d180ed089618cc6c289f302321f9c1ba8d0902c6) (ReplayFast.packedGroup 6 0xe0c6a78b89005e257450283f7003902a677884e91e7a2bbc7978de9130e032c1f78eaf1e863282049cb9717161cfc01581b30b8a1e8c0b7875f090a0c9a00ec2f9048e169c00e857480df2e2c1de88490e7e1f2c4ae806f1d7e00dc3888a37168608ec70b8f6913e901ae5ca807d00162574003806b003228144fa406b80d62e5403e800b12ba001c5cd8149140a27d2035cb9b172a01f40058d4f17122e3c0358b990aae14dc1318573103e042456b406b80fa2e2c0058849003e2e3439f87cb172a25740038b970e222b2c07187df0ec601ac1de895d16862c0c7b4803302a901ae8c4866f140a27d2005c00b00d6001c1c98b9480d72e6c03e8b95000e15cc5c780e7172a01f40058b4b12ba001c00f8b8d1716201407c8b8f04c6002c2b9806b003e2e34005807d1716201404987cf0682001c5ca8573171e02a45cb853904c625741b3858f171204241da8e531a7e29f46c3830b1b9223c44798c930182036a035c06b1ab62e2207cc2a7020a234423082cb1011039e2898fef01930c2c7298b88818305cc34740a9803e2e3406080e68127002c5c782630ae6024c005807d172a001c6de8b97083a25745bd801f171a2e2c4028b8f04c615cc1b3858f171204241da8e53141234fc2518d8701b60c2c3318dc911aa1ef4649817313ba2b34479868e812701ac6ad8b8880d7007c5c6807d171620142b98b95169625740038e53141234fc251830b0cc617b46e4800111aa28ec4588891015218c434f86ad14fa37fc67b83fd11e223cc4738d870c02324c1ff82aa8017002c5cd40579b4e1f02005cfc1173239545ca807d12ba001c76e8f6d003e37645c68b8f01f20bf40df81251ca61bdc18586671a7a144c33a82d5001615cc2b8856b0e4e04a43be841509aa03f44688a7d077627b479784e900ae3bc4577806b1e561c347148afb119e22b418a8e611f5e3ef45fe85051aa2261c7ef89290ff20d246728f9d045a0322035c01f171a001c5ca807d024a2e6407c81bf1caa2e3c729830b0a2604a420a88d105fa15cc2b8856b01fa257453e8d2b00ae3b746ec86f71a7a002c39384e91de22bbc2f1897b07763cbc4f689e30efa0b5433a86630cce3f047b681ad1f5e3ef40358d691d0244bc5ec8dd117c101ae0358367171d01ae6a889751c522bec0358e610ac20df202bcb99082a394c18586f700ae28041ca80931792050c0e7412980fa001c5ca85731ca6198c3338b97035a233c7954125971e0d9c5c440f99f822e6472a8b9500fa001c76e8f6d003e37645c68b8b1b8a190c6cf86b112e20b3439380f90dee34fc69e86cd02da3984336812502522e5c7d7877d09d20d747978135172a001c03e835d1e5e007c5c68edd1caa2e3c6ec8dc51b3e2e2c32186b101f21bdc69e86cd12e205b473082cd0e4e19b40928b991a7e04a45cb877d1f5e3f047b683831e86362c22f8384826b3bc44c38fdf0692362c67241299ca6198c0d68f2b067216d2092c07d000e2e5407c801f171a2e3c5cc857304c6155c09285390b1e04241da8d87049104967298663171634fc50483bd12ba2e5c597871115962d644718d21174220643e6873d1d42462406380bb16920e3409288d10df2178c4f188f312f616b468441258c622d243e6873d0d161c445cc84291e96400c45b8ab713421ccc42a87a110ca2ed207ccb8f06ce2e2205dc261171501f65cd8b9d171e098c5ca80bb000e15cc03e88371cf60ecc1da911d1b0e415c5c4407d971e01f45ce8125172a02ec0178007003e2e345cb85d1032e385c07c82fd1fde2e2488e8a090c0e17744af8d8f11ae1d345ad817481f317440cb8e1709b22e2c071873f10922b2c72c8fc304462e9407c89f517ba358c7b4876b0b1504965c78b9900fa2e6a07ccb8b01c62e944248fc30ee2210a05dcb9d172a001c05d8539171e098c5cd8573083a3aec73d83b3076a361c72b8315171228244fa830b0185032616a8dd9171a25d403540bb973a001c5cd8573172a2e3c05d8513037e3fbc18580d5023e2e24504823713e902ee00f8b8d000e2e545cb80c9173a2e6c2b98b8f04c601f47df87d51f5a395476e8f6d1bb22e2c6e280bb0c862b2c78c80c11b3e34f43588f2f01f2002c366872702da39843368125141204a406780d3061603546a889f510ea257c73d8e590b3646b420d82270dba38a411841299b8a007c6ec8b8d017634f43668d9f1716190c3588e551b16007c6ec8edd1b8a2e345c58643017634f40928e5500161c9c6cf86b101f21b340b68e610cda1c4403e8fbf13021adc1a18135171601f47df8b9d04c615cc76e801f171a0c540ef8c9912c607042fe802b025104d66a88f4300723d647ad89b707ce41dc714849082533d0c01c4125973a15cc6ad8b88819b281446889e7128a2772064c2ff17322e745cd842901872e742b982f922b6095419b40c19a7e2e2417c8b5681332a0c731407d973a10a44da407596b6216a035c06b1a6e418a029cdd9219221c4541803e808b361c1724007971e01145c58ec917362e5404c801f1bb201146e38d9f171a014c65d86b1059a25c40038ce1172a2e2c5cd8b8f1d923b747b6807d16d231cc72a85130e4e033c069830b01aa2e246a88a09219205b4730866d00ea007c0228b8d00a601f45b48b8f17363b245c58513019e2e545c480d501821a8c7db8c7e8183))))) (q (q (q (ReplayFast.packedGroup 6 0x94400b800f00260e9c82b8b8900a601d41728e5723d60c2c18c8b8d17ae02641d38b9d171e074482b8b8900a609441308075002e003c8f58b8d1cae0c642f1801315be02a4760825f0e821ad427b8a8b151a026c5c68adf1712178c35a8a8d074e4352054cb9d03a2415c5c48a0f05f2094400b800f0152074482b8b89173a0e9c46c88db022d02a65ca808f05ca395c8f5830b0632019c5c6409997323b0412f8741172a18cc467838880eb074412883a705f20b7c5b4882b05de2ee45c6873f0e9a2e2c12f84f7116604ca033cadf1712178c5168789177a1402029c0071c262e3c0e890571aa2118c10083cb1712283c7b682651e5e0cb4714888704c2027417c82031f5a2e7412883a700a6001c5c781d120ae2e2450782f904c202740b08203173a094403391d502ca30e41788bcb16322e645c68a2d15be041c2f182df0616395c18c828d0d561aec42282c10239019e5c781d120ae2e241308b9d04a20e9c17c80b700ce237403a80b700ce23740038e13171e074482b8d5108c608041e5832d1c52221c6e28113190a391c2798b89141e3db41328f2f04c2027417c82031f5a2e741288017001e0b7c1858e551cae47ac7ce8319171a02a43dd81df0f22178c0418ff9039602645728adf1f823b74603860d01ad02665c688dd17123eb45ce80990f2e10846ae8cf70f7a3b7456681831f82035a03ac2e5162e2ee413486690412084c5c640539716371c61c82f102263b745cc8fbf171a3764642871511a2102457487d501a234f4336805321621adc4c080d71ff2395416f873100ea089a05bc007171e074482b8b8905f2098404e816104062e741288017001e108c21680b7173237cc58c810705be0c2c72b91eb06322e342f1808315be0db44e04107a0ae2e24507809d05f20b9458b8bb91dee19a44e58b8d0f22020c2438adf0f56012c4844067800e2e3c0e890571712283c17c8261013a05845ce825104ce2e741308b8f00ce001c0e890571712283c17c809d02c239441288017001e011c13482df0616395c8f58319062e0c3c5c687910bc61d4c341867d0986065469680f5028e05341c587930bd1019e0e891af000e384c82b8d5108c608041e5832d1c52221c6e28113190a391c2798b89141e3db41328f2f05f202740b082031f5a094400b800f05be0c2c72a8e5723d63e7418c8b8d1bb202a43dd87910bc6020c3218753207a3fe41088d5d0d6a04f430f81cb031e4204522815d0d0a34f4103906904660d240328e911f7e3f04757826300ce041a133c2e5162e2ee477b866913962e343c880830ea6121c13387aa80cf109c0334269a0ae2e2404e82f905ca2c5c5dc8669171a272c243813a84cf012c5a9890884cb2e3c13281d1173a0944111426597120d9c79e8b9484c713948c2426183a22e4c5ce825105f2088458b835d1729097e0e8800704a20be45c5816520560a2443640a195961a6c05040e39ffa038a120cec1017d08d60038026803f044c5c68dd90c86007a118cacb1d660d5a116c027173210b425e89b08457399c6c880f68267001c1288c5a820304cc1f98100844f2da433486ee84470be446883bb162e0886468895113ce1b5a10ec56b0dd106265cc84e7085a062210ac24713f9084e4b483d28413283c5b487311969080e128901283eb1a7472341f39c26118c10088bb1b0637645c68b8b1b8a190c864821482ab3b74577815483bf3b7435b40939b8e024c5c541d9972e2e2c43d81c2839f14ec62e41b1813a0c242a4827c830f42048348186830b2e5c7d68ce1030902262f185a301123dca0c3c23300ca061a0d6c8cf091d065e50b9007210106464688a050b46249a054cdd901522e320c3ce911d5e061658d8fff037a0612014c029172906160f2878b02fb12dc76484a682ef458c163839a82eb3b740d0416f971a178c7c741678b0e1b6420541639c562e7206ec02b01b9055667284e92282261c650830080ef2e6c782807681131e8c1c8407781122cac03b8234811302245cd411d971a33dc824811d0632231a07dc6d301f505465cc8c0d1792061489341439fbe339409b4141971218340528d5c826f3d0c5ca8de1047a08cc202413597162b143d287608253229c5e840e3941e2e342f1908b1aea22a4071412583220542071c0ed01c503f64f3821c81f33cb45c98aa7125a3abc4508edf0651039e5c68cf7071a0c8c22840e38b56117474b40dd9aba104a005c9e711a2002a06dcb9d0a6e21d4131857315ae005c61040a9971637146874079a2823ba403c40939f3a05040498f9c81332e343d18ae281270afc04c80dc80fb079410187d51f822dfa037c7210f3101ae69e855e80172b2c30285a30b8a240a003cb9500162e4c00380cc803f432415f400b800e2e5403e895d00161f2c035801f22c628f451d8e17140a27d202bcb9709aa05c44dd8cca803f2e6c00f8b9500fa002c4ae8007029228144fa401f97362e6400f8b8d000e2e5403e800b00d601bc5cb877d1f5e3b746ec8d4f1aa622ec1668dc521920b0c5c5864302da2ba442486a91f821f2c7b6862d012602a400f8b8d000e2e5403e800b00d601bc5cb87cb0c5a2e3c5c583bd10921cfc5cc8d4f12ba139461480db13de196c29185c716261edc403886917fe27fc09b8057164a33d206dcb8f0016007c5c68007172a01f4035806f172e) (ReplayFast.packedGroup 6 0x2e3c7648b69037e2e5c17e90572066091c5c48b8d02c22e540828067971228245cc88d100cd03760df8b89019e17bc5c740af9d92005c00a88d101b22e5c01380fd141e02bc764802705fa06fc1738b8e81b3107c68240af80560c2c0c14093800e027417c820300a62e5a028c00d002a317a015c87701a6076476480cf171203546338b9d13f20be45ca802b1d8203c40a98b9904ea43ac0288b8f171a093c0a6402b972a13a404e8b8b1d922e7443b80931f5a034c0ec8b691caa2d8c4e181bf1eda033c5c489ef1a7a279c7978c6713c627b40578b9509d22e745b48e5516c6270c4e38ec91eda033c5c489ef1a7a279c7978c6713c627b404e854f15e2200c33e84a1193600ac7df8fc1181243ac5c640af815e23b40ab8921192a22d47e0802a815f3d0c5ca84e9019e001c70986750402360c16f8e5501b23bc443b800101a607645ce8b631d9239847b68b891f5a02bc7e08edd130e3f7c0d7802b03e207ac0f780dc8127107c4f38b930a96200c682402b800e384c33a82011aa2371c0898d831cc23bc476e8fdf01b23d0c4c381af17162e240498fd11fa6350c77880071c26354423182011b8e360c73084ed17122e547a1802b03d21b740d9815480573d0c5ca8ef11dba001c7098d5108c608046e38d831cc213b40c781ed150600ac0aa418f9aa2118c10081131b063984276866d17120e346ae83b7065e050c8978def097e0afa049c3ef02863abc0498ca119be3d647ad82bf07ce245a057cb95173a02bc49e81d500a235b4164811682ab12fc0cc815483073b2406980d513b631cc5ce8875046e2e520b2c30b0cd20b920b0c30b106a0b920aec0e901521454076410f81fa009a03ccb931e5a263403c40fd81fa01145c98f3d172903f65cd800b06ce2e3a022cb9b0016043c0038ed700b201140fb804702e62e6c0058d4b171a03f45b488d115961a3c40a84611729043e1b38b8e81fb2e6c00580fd1736002c0088ad7171d03f606d8b8e808b2e6c00580fd008a043c2b98011002e10d460a91611af62e52087cad7171d03f65cd800b06ce2e3a022c0591596027417c82550016033c5cd857301ee0fb448a84070bee0ecc8ae804480b32e6c0058b8b1fde2e3a005cb9b1712002c013825500b2043c5c68b8f01fa0e3c69f8b8b037e07340b240fd82ba2e3c5c4810f171a178c5cd8059004e09540058a0f0ae6058407e8aeb172a0ecc6c381050d7618cc467838881fb2e24005816109ee057407e8b9282cb088c5c94161971e2e245cd8059004e09540058573074e058400583a71712009c12a8059171e2e6c2b98165074e06ac2ab82550ae6074c6c38bad021210941f2416582ca0954111416597262eb45ca80111a9e26c20b0cb8b037e23441118b93175a2e54008808f136105760138b8f00b2155c5c48b9b05f209540058573061619a4331891305ca2e2c0e881d31b0e2eb4084842507c9043e0138255173615cc01a8b8e80b32e6c005802700b22e52082c31910ce395a074c30b0cd229ea01ac2f9006a241202ccb99020a0be412a857300b203a45c6814d171d03a65c485d9173222d45078adf1aea043c48e80ed1ffa096c4f9405997322d2c45a895d145a2e24507805905f209542b9814d171d01665c685e31bfe043c5c180ed0fe1002e0748b9300b2002c5cd80e91726009c12a857314f60b845ca40599e7a2e52005c0e917262e245cd8573004e09547f1816102ca05845cd857304aa2e3c0ae85570852046c0748b89141e002c0b08b9b0ae6009c12a8b8f02ba155c214852b0a9e03a45c98fe3171a2e2402c814505fd01665c485e3141e33ba005c059004e0be472a81831aa237641618027000e384c6c18e6101b23f047d68b89171a178c7968b93141e3db40df8dc5003e2e547a1879d131a0a7c6508e911d5e0614005418385fe0b920b2cb8b202e0bfc4894161971a2e2446890eb172905765cc8b89171a31fc5ca40e9973605745c78b8d171215cc0748b9918fe2e520aecb8f02ba09545cd8573120a009a0aecb9b0ae60b7c5c78a6705f2009a0a6c1c91c0a3592049cdd91b8e432445d8b8d1c262e3c1968092828f2e345cc8adf06aa178c7b986d5234104365c685e3172a043422e9046828b0c6443385f2827b0aec5c7411d970633dc1c6871f15a9041e18c88250be503965c687a3041e15ea06bc8f503e90346072819b033e2e9a05bcb9d23aa0aa204ccd3f08b1014e04c8053074e03b45ca88cf1739014e04c8a0f00a63b245ce80b712d627d205bc0531d922e741d38de71729026604c80531d920be4130809d171e07445ce83a71712033c1b38315016e2e3c5c4831506ce074417c80d10cde19c43868359172903465ce8a2d171e2e241b380d100a63b245c78b8906ce2e741d387d31bce2e52068d163172902de5cc8f09172a28144ae8f6b04ba27d45ce895d074e196c33788150e1a04ec5ac82170d8629640ae409980a63b245c78b9d016e014c7648b8f05f22e741288099171a0c4c0548e53172902de5c4836710622e54502895d13e902a6185866905d102665ce8099015207545ca40a9874e02645ce80a9173a0e9c0d281b7022d02a644788950711026e1ee80d68133014c7648b8f173a0e9c5cc8c3917161d0404c81b706f102665ce83a70712233c5ca407598ca05142464053971e098417c81d1173a)) (q (ReplayFast.packedGroup 6 0x3e940428b890016035417f88751d7a1ef42958e7b03c62e542ae8ed7141233745c9401781922e4c06880270222024c01e80c9172603445cd8c73002e00ac0634111822221dc063402b91a202bc5c68643004e00f401586d6822302bc5c686431736009c029805a812702bc5c6803d01922e4c068864317162e6c0df8085004e031c0498877140202d2068c0af171a190c5cd802700b62e2c0df8085000e00f47648ded234e016486c8ed68193009c11080c7807a2e6c0578b8d0c862e2c0138ec90a262e3a057cb9b015e2e740a58026815f00f45b4803d1d92009c17c9033171d0216013803d1d92004c0284049962e2e7201ec03d019a2e52022c98f1a5900f601380f1008a2e4c0038049007a2e343218b8b047e37bc6f687af048a1ed46788b97172a2e6c5ce895d018a02ba040cf0b02be09d2004cadd001101160408b93000e012401e8b8d0c862e2c17b8def1bda1ebc12287b504aa3b5c04281d707ea0fcc4f88b9b172a15cc003825519e22e5c17b90790a7e031c2b9800704aa33c45cb82f720f214fc12c800d0022035402290871916463406880b6818f031c06980c51d79031e2e8857305e614fc12a8fa519160524068819d0a4e14a446b882d13b23d540638b270b2502de5c48527223902060038b93007a2e343218b8b1bda2e6c0df805b0102096476b83b3076a15cc022851b10ee07840f18a0100760e9451f4081972601245ca8ded007a2e346f787b5048a1ebc3218b8b047e0bdc04e8b9b00b639ec0788081016e21dc057cb9d01e20bdc154901f164e28b4058821d037e0274003859313ea05241e48b8f025a365c1f98b890dee0442040cb9d145a2e6c10e81bf1cf6001c0a98115172a0aa45a580b1164e407c735859303c627d42618cc50e1a04b418c83af14322ea202dc09d000e2e2c17b8b9710f6152c101833f038501265ca80af009227c437c4049807a2e345c98027013a001c3218b8b05ee032401e8b8d172602bc0788b9b171e190c5c58027043a06fc00382f7131e055404e80c502ae009c05780c5007a2e3402d8b93009202040788b9b171e190c5c5821d037e001c17b898f02aa0cb46788fad013a3cbc6f681e11dba37cc7a18e29031e2fec01380071c260b3c16d91df23ba323c2178fc1171a190c6e388d11eda01a46c18ae9190a391c336914107de3abc650826b1caa1f440d6418f8d8628d451b88d1043206d413985a682af03dc08086f7171103265cb90090406094c0ec8b9a818b033c0644081804e001c5cc8643171637b412a82591dae0ed4678851b03c6075c5cb804501022e6a057c049004e001c5c98b99007a2e343218b8b1bda2e7412a82591dae0ed4678851b03c6075c5cb8045173602062b984291a8101265cc8b9301022e4c0138007173200f45c6864317160bdc6f680f1171e263c024802319b2023458c8549171207840eb80af1735012601380f1000e00f45c6864317160bdc5c98b8f131e08fc6f78ded048a2e6c0df80491a5a15c40984049807a2e346f78ded048a190c5c58b93004e016c0788b8f000e0bdc4c78b9b173230e410e81bf045e027411f81310ae2031402483d9069e21dc0ab802710ee027400382f7223a1bdc1768d3902220e1c5e5828b0f7d055e5c4824b20fe0402040cb9d010215cc5cd4085972614fc04e85f707ae057c042822e815f027401e8b8d0c862e2c17b91dd02aa1bdc05741558c862e2c17b8def1bda091406285630ae237f42014131a0ae2e240b28e5281e3091c5c7405b972639ec5cc8b9b12ba2e742b98080807b2e6c0138b9511a2337c5c5864301e228146f6803d17122e3c17c8247029a016c2b980a992ba2e7202dc2f9062602a44e9403d8392352c18d8b9d12ba04c42ae8b4b007a2e3c5cc820b00b6091c2c08ec08263108c0988a1281e32e545028ded19be2e2c013814b173a2e540e4864323ba477c0aa831b01e215745a5803d171e082c10682471cbe0aba078c235004e0be40e481550636055c3868b9501e22e4c0a58b9d12ba23446c8809d047200dc5cb82d9171e091c2a2814d1cce15c46d78e6482af009c0a58b9d172a25744fa4155804e052c5ce82f9171205541858669042a2e3a0aacb9512ba27d20a5cb9505f215cc12a814d171d04c617c81c90e1a274a096c571174e39445c7411392ba0aa2078c02701e2091c5c740f1839244e45ca894501e20be41858215171d03c60788b89141227d207ec0d3021d03c617c813081bb070439f82e4816b004400a8067173a21d400b8ec9037e305417b82551726009c00380d917e246bc26189e7172e043c120872306962e6405a8833172a0c645c98b9709422e744a28e6d1726251444f81f901ca11342c390cb0a1d02d60088015173a21d400b8c1517263e941708b9480cf009c7648b6900ce2e4c0df8b8f05fa088417340af87e645f40a580f480cf037476480f117e22da40df84c309a2087406c8b9700ce02bc507871503fa03f476480f117e212845b480dd01b22e5c0338a0f11a232fc17e8a2d172a24f45a588b5016a2e0c0968a9a81fb2e645ea84e3171a178c5c78007013a0bf47648e51048e30bc6968161020a3e9c07a40679d92005c00a81bf002209043918b8d172a2da407e82fd037e3b245c7824702c2041403340fd837e033c2f78b8e81bb2da406e40f19d92036400880151d82) (q (ReplayFast.packedGroup 6 0x1e0038026835720a400c878a80f3006403c4185803206120cfc1ad1739061e00c818682ef05dc5ce4077803201da06dc01901b500260048b9c833b00640de419b803207ea0ccc4d71739046e00c811a822f045c5ce41959bae2e720c7cc791739062e4678b9c830732045ce4087810e2e720bcc48f173905a61bd8b9c82cf00644aa41618b6e2e720afc7dd1739055e0ea8b9c82ab223c5ce41539d862e720a7d01d1739052e80f8b9c828f3dac5ce41459a9e2e7209ec0190c6d04e600c8c2082673b3c5ce41319dc62e72096ce4d1739047e7298b9c822b00645bb41139b2a2e72088c6491739043600c852a82132d0c5ce410788c22e7207dcb23173903a65a48b9c81c71f4c5ce40d3964e2e72068cb63173902b65ae8b9c814b28f45ce40a18fa22e72047cb950aba0d6a044c0891729006600c8b9a81133d0c4c69064803300645c74057972e14ec20e86eb171606ec02b406793e236446e589d880af009c5c5830500ad00665ca895d140a019c5c480891732009c1b38b69003227d2033c067004d022e5ca8b9903aa0d8a033c08f0142023c03380a51b0e0424000808b037e2e2c0e48b8d1a7e031c0448b991dae2e540b98b4b18fe03141bf8af5160e2c2c8c785c9069a02b2050c2211725023e03380a51b0e042404582f9018e09542b980a10a7e41e45ca852f051a023a050c0891732019c0e081bf171607242b98b8d028a1a6c5c980a106aa3c9408640a58116019c0e481bf17162e340448b9903820be412a8573002a034c0a28b950d362d2c6a78c7f0146029412a853f076a068c150852e814b2e4c0a380a08117019c0e881d305f2031c12a8573086a142428e887510ee2e4c0459079172a0a2c047cd4f0931019e5ca82f904aa15cc0b29057018e02245cc895d141205346a78131171a395c1728b5d16c62bd45838b0b020a31fc06a80d310ea1ef4566806705f2031c12a83a7011e3b5c5228b9305124414052828080cf0e1c5008503000204240338b8b1a7e03440b985c9071227cc3198d851a2e183c1588d6d186a0a344d740d1821231fc5048b4b12ba0be406382551dae2e4c4f380d1013e16c46c28407220a0d348c340d184f214ec5cb8947029e3de2052c6330c1d023e504817302d22e845138b9715462a7454f814f01f60292044c5730852155c04780c7049a02245c98aeb0a7e0ed45ca8109004e361c8ac82f91dae2e240a68173141205945c681051a9e26c412483a70266062c5cb8b8b1596394c69f8af5160e2c2c5138d211b0a29844f982b11a2e38ba02fcb8d22fe0c7c02f40c7800e009a05ec6611eae0e22047c027017a023c5ca40bd811202f417c8b93175a2bac0e980d50a31023e468808f1e7a2e4c57583b5021d023e013808f171209342ab84290ae62e5c66781091e7a2e4c1da9158817b004c12b810f172d02264688088814b2e2450480a481132e540448b89004e3cf41b38b8e8113031c05e82f904aa0d542b989e707761f1458689db16ba2d8c5858b01061605840748913020e07045c58b8d0bc62efc5ca8cd70ab603b475080890d3e059c4cf40c9800e025c43c40c794122e5205ecb871c4a2e52057cb890c22038a050cb9712a2279c4a380a081470ba472b81d110ed024e18f8b99031a139c01382351402018427a8093038e0e1c051821f00762e2c3d380470d822b2c6bc8dd30739024e5cc84f500bd01ee5c5885102f101ce8e88b8c80db1cac5ce405985f20cea01ec65b0c9e02f2015cb8b171a190c6e28d9f1222376400f82bf1aa61a943664021972a3d0c4c683ea8037044c5ce401780360084011807a801f2e246a98d2900e5002e0578b8d0c862e2c0138007007a002c412883516d22e6c5ce81bf00da00ac006800f0022035402c80a314022e2468d8063002e21145048b94802f02bc5c68643171600f40058b9b004e2da45ce800700da09545b38b611bde37b43d782f923be1eb4731800511362e3c8538f211726153c4f38017172902162a7853f17560af4638402b807a002c5b48b9d015e2e343218027000e2e2c0428093172a37b40578b8d0c862e2c01e800b16d22e7401382f90056001c04290bf03c209540488bdf01a62e6c5b38b61106a20946f787af0f6a1ccc09e8b8f1fde2e2409c8a090c6203fc33c84f88127398c7908b8e810b009c01e800b16d22e740578b8d0c86001c5cd806d16ce2d846f78ded0f5e153c29f8b9313ce227c00b8b94805700f40058b69173a09540578b8d0c86009c0038b9b00da2e2c0df8b6716c237bc6f687af05f23b2402c88750f7a0d2c0f18ed71726279c44f802b0a9e005c5ca402b84fe14ac1468b8e802f11ac5c9400b815e2e343218027000e005c5ce800b00da2e6a005c017173a002c063809304aa02bc5c68643171632ec669802705f2001c01e8ec9173600ac0df8fa50a7e14ec0b082ff172631d451889e7113e284424587190afa021401380c90079021641d8c7121c60c7446b868908d9002e0578b8d0c862e2c013803d1d922e6c0df888b1f4a021400580d5023e08c2063c017173a00ac29f8b93113e279c29d80c704aa02bc5c686431716334c01382f9007a3b245128b9b037e3e940b082ff17063324064c9c9139e060a063c54f0055024e2a7802b802e2e7412a80af171a190c5c58cbb19a6009c003803d1d9237b45cd81bf1116) (ReplayFast.packedGroup 6 0x213c4d683e880bb07b40f8403b8022009c01d8b8e80af00442b9802701aa015c1708b9480af2e4c01d8b8e802700440138255172a031c5cd857300ae0cf40df8fa51712004c18580d5141221d411b89f500fa0e1c12c8b9313ce23440704043827a3eb412a80171eda153c08684291e8601e2018c017018e09f44d780308077031c17c825520f22e6c08a828d1cae028c0e88435027100465ca80ab171e009c0da8173018e095417c907900f609645ca802f173606fc0088ec9191601745c48a09104a20bc00b828b051a059c0d181151732043c500838f008600ec2e88b6b00c602f2055cf3d172501ee5c78b95002e00445c5802700f60be402e8ec9173605340b38b990ba2058a03dc0170022205c4198b8b15963b645ca805d17122824412802705f200bc12a8b6716c2310c0638b93166e25144f38627064231c4427854f013e19e413c8db31ac605cc002823b00f61a3c3c0804711c203fc6538a2a80bb00444198817004e0be45ca802f04aa2d9c5b08ec91736005c0638b8f1fde415c5c581d31596036c76c8b93166e25144f3862718e2213c2a7809f04f205cc11d807b0d1e1e943d08f690f02011c2c680ff11c20172008cb95002202ac5c9853f004e02740ea8b8f005e2e6c0df8573191609540138fef051a02da055cf3d172900465c780ab018e005c5c58acb0e7e009c5cd8b95049a02ec5cd8027016614dc00840bb9712219c3349137223a34fc30382f9172639ec293870520f22bac2ae80bb17322e7c1028083023902fe27481e281672e4c79e8b9481572e544af866f140a27d2008cad70022036a014c15b0051023e7b6808900ed01f61bf80b480af005c07e8fa480733bc476e84e919ca06ba018c54f1ade14d2016c589003329441fc807d0071005e063801717162e5c5cd841d0cee009c0e7820900ae070c07580b503b203345ca4017971e02ac12a8b9717361074063853b0ae604342ae802d17262e544c6808f1e8639540188edd1e5a08240138faf1c263db400b83671f1a39e408d8b891aa2376450481f317323efc21784ed19ae0eac00c40ab805a2e4c79e8b94806300c40558d3d0c9e00b45c989e7172e14ec5cd841d039a2e5473d8f48815700c40168b93171e02cc0558b94816737140598e79202d02ce24f80c7049a009c7098e5500160afc3668dd91f1a2e6a055cb97005a2e4c5cd841d0ae63cf4047c02d172625144f38027172e031c07788d101c100c65cd8d531712009c0638e13006200b45c98f3d172900c672a888b1a96007a016c02d00623cf45ca403197362e5c013809d029614ec20e81cd01860ecc43b402d804e02745cb8b9b083a00b4061857304aa052c06a8138805b2e5c5cd853b005a10740e6402d805a009c3348b8917360ecc1da8b8f15ad00b65cb853b173610740e68e7f102e2e5c5cd841d004e031c04e82090a76082c13c8cf1202636cc0b98edd011e02cc5cb8027018e0274104820b202614ec13c817319e22e6c20e8e7b07660ed428d8b95038e00c456688d122ba39fc6a48a051af63b248b88d770aba00b45ca880d0cfa128475a80ab054623bc0b5875a81672e5c5cd853b083a0732047cb8d0e7e17f411d879f0f4a1e8405f8e7b076a146c5ca81d30366023c7648e7e811f04342ae8e7f16c22d9c05988d11a9228144f1812917520e344dc808e817f2e5c29d8b9b083a0732059cf431b8a367c0638e130402218c4888d8315d22e3439f86431bb205cc5cb8b9b083a3cbc7d78f6d14021ef405f83cd08823efc03d8fd11a7a1b3406b866d22823a4458d803903ca3ffc7578ca101661ada018c51b172e10745ca8e7b004e0274104915d1cfe35ec7648b79005b00c401680f6841709345c74209804e0be2103c4e91bc107760ee8b9484070e641ca847083e307c4385811c80d73b745c581c51ff21cd4035401f803e2e2a0ffc2471d9235945cd41eb83d62e2c05d8d63060e35ba00bc24d002d07764c690b683272e547a1818082e305c418282771bbd058e5c488670bc60c4450a8da30179032e0c98c83019503be17c825505ca058c0e783cf03ba03bc81241d9972607645cd40358ae600d20feceaf1142066a014cf4d005102f605e8b88835f37840f14181830206bc4c68de483f73ebc13881fd035e07ea0fecef104e241ac0f141fb9d223abc0cdcfaf172e2e647e0877d033507867978f430325076e5c78e291b1906e664281b882970be40f440c1848e2054060814a837342c400589e881672e2c6e28d9f12222e343218dd90d9a23d4059419d846a0c7c781818d03b6078410f419b96360b7401c4187973609c417d412ba102061c1a4401d803a2e1a028c12b097608b2009c01300a105f60be819b03fd00e60be819d037100665cd8019007107e637e91e717390326064802680eb01d4013412982522e52061c0190185053e5d88b8681b303645cd4081829e02045ce40c5818a2e720a6c247029900d6123803483b3076401341f587762e720f7c2851719049e20e81271739016e02d802683d3001c10141638032058a0f1c23d1729029605283d483af001c74d41d5800e3a720e6c25500323aea0dec0071ca106ee24b8026812f001c04b41b7800e1f5a0dac0071dad06b60038e13040210bc4a58dd881af384c06b40c99732032423d41ab8e162b0443f401f9b8a007a0bec1ab02f9)))) (q (q (ReplayFast.packedGroup 6 0x34a47978d3d06ca1eec00382d70396065c0f08033004e2e54006808d002e2e245c9854b013a35ec6e788d30aea3992019c033004e34a416b836502e900ce0328132804b009c5c9854b013a2e3c0b880c6803b2e3c0138b931716152c04e8171018d005e05d8b94801f2e5405d8b95003a2e5c00780e10ba20354036400f803a2e5c012801d172e003c2a78016804b2e4c03c8017972a023402b88d101ee02f416380ab01a5003e0138b8f173206345cd84e7172a00745cb824701ca2e2418f808d009a015c01988d101fa28146bd80f71876003c0a780eb006a009c02b8b9b206a397c2118ec10996010c0388080801f009c5ca805501fa02346bd8b89140a015c4688c3b046a00745cb80e5173203dc030800f004e05cc5c7818d172a00745cb824717120c7c0468057060e0c141368979055a01b481a400f827601345c78247006613a47a18e291c260cb44438edd1aa6118c10083cb15d23bc45778d3d001e32147238fdf0302008c6328025191e3f047d68b8b1b8a2b2c6358cc7002e3cbc672803920d2136c7a68b1b21be017a030c027003a2e5c11a80e5171e091c13c82f880bf3ffc0f2817c80ab009c00e8b97046a03945c782470126009c5c48061171e2e640c68b9b09ce2e5400e8b97048e039418f808d00ae05cc033802717322e6c02b804d172a02345c4801d172e03945c7824700660d7c0c680a700be0a4c27a818900a9017e0138b8900c22e3c0c68b9b09ce2e5400e8b97048e08d4072831f011a015c5ef82ad04fa2e2c81a83070bfe021401a897904760e2400081c700be1e9c85c406782420a942b28609016640d4136866b0cb619bc413803510160d04033822b0276067463d875c812709e417c40559be2024a019c027171e0c7c11a87e9230603ec13e83c7006e0c1c4bc80f700d900765ca8f3d004e2e4c5c78b9501fa2e240468d7b11a2015c5028c3b1736007401388d1172a015c094809f046a2e3c5c9854b013a05c40468d7b140a013405280e90236030c469824f1016209c47880330fd2351200ecb9909ce063420a801d004e2e645c98353090635cc0ac8476809b01345cc8b9501aa22d450280a5001a02344688b8f00ae02ec04f80b71712333418f8228809b2e5405d8027171e2e6c5c4812f00aa048c3048b95011a0c7c0c684e700ae234407e8c3b191a2f14026821f039104ce7b681fc82472e540468b8f00ae048c3358a0513e9030e338866f018504c60138ec900ae356a095cce5025500ae6f0802a825b0354061400d801a1672045c00d01162e72094c00d0c7d047e006819e81830034060401b801a006a040c00d0101031600680c480a700340294021801a008208ec00d04422e7208dc00d02ed03e600680f88137003404d4117801a04da08ac00d028500260068008822700341f74111801a0caa087c00d030d04360068324821300341944107801a07d2058c00d016100de0068036820700340cc40ff801a045a07ec00d032903ee006818e81ef00340c540ef801a060a043c00d010d03ae006817881d300340b440e5801a0582071c00d02bd038600685bc814b003405240db801a366a06bc00d03f10356006815681a700348a140d1801a286a066c00d127a2e72061c00d02a902fe0068152817b00340a340bb801a051205cc00d026502de00681308093003402440b3801a04b2057c00d023d02b60068112815700348db40a9801a0442036c00d00d902860068108813f0034083408f801a03ea046c00d0151022600680e8810b0034071407b801a034a03cc00d1d6d01de00680b9173901ae00680d080c70034056405d801a31cc5ce4057801a1dfa021c00d0d8500d6050800d801a2e3c5cd8b8d004e00d201dc66d1302064a018cf43017d00ae0bf81e0802f384c5c78e29065a06e2009c7d517323f447e98abf19c20f04688808d0ab100465c481410c1a19fa006cb9b0022395476e80c71c26004c6e28d9f0402218c39380171716009c17c8255172a3db42b9800d002215cc0098b8b004e0be412a8b95002e015c17482e503a600ec5c98945113e00c45cc842909ca010c5c7811b0aae0a2408684791cbe153c0d587e916fa31c2006cef1021e03f4274800d22be0ba457783191b0600ec7308b931e5a261c4a28f75019600ac672906900ca3abc2868b8f002e03f4087915f07423db46ad80af01123f0403b4043972a00442b9802705f2004c5c5825500ae0b940e9803b172626347968e551dba031c7098dc51b3e0804431872714f624446c18e610cda00c47a191411f82005c44f8acb1eda38f40218b95002215cc01382f900262e2c12a805701ba0b940e9803b172626347968e551dba031c7098dc51b3e0804431872714f6360c730866d00622e642148f4322823f0400b889f13ce25145658f6d1ab6046c2ab8d511f5a043400f8e910a9e021435b8c711aaa07ac0ee85871d5e0612021ce27190a3e7435b806b03ba3abc28684e920d2023a018c017002215cc01382f900262e2c12a805701ba0ba418c82e503a600ec5c9889f13ce2e544a28a7b159600c476e80111caa031c70980131b8a367c1008b8b004e15cc12a805714f6360c7308b8f1ab6354400f898105f20ba418c80dd002e2b2c17281d300762e4c4f3889f01ca2e544a288630e4e19b402e82b5051a161c081804318e100c6018809f1b5a) (q (ReplayFast.packedGroup 6 0x376421781311aa2360c73081cb038a378479784ed0f763eb45cb8b9b17120cb4005803d1eda34f404d802d037612ba011c02700522e3c013800f000a2e5c02e86d713e20c2c0098b8b001a0be40ff8b8d02622e24507809d004621943d087910d0e1b7c19a8acb043603d2011cb8f004e00340098b8b001e00145cd8b9700a621dc000801b1f82001c09882f903fe39547098dd91aa2007c6e290c9001624cc7d680231d0a0062011cb8f004e00340098b8b001e00145cd8b9700a621dc000801b1f822e5418580071c2639540988d5105f207fc6ec8dc52192002c499801f1f5a2e245078b8d00c601ac40e84e9004500a608e8b92804700a40118319002100a60138b8f001a004c5c5800f000a2e6c5cb805310ee000400d8fc1172a017436b830b000e384c72a81311aa20be40ff8dd91b8a43240058933003e3eb45c48a0f171a018c0358247103a008c7e88fd3123218340a0849506e61ce400187e91109008e5c78027001e39540038e1305f200140ff8dd9085e360c73081cb09da1eec0c98f431eda044c7578ca1023a3cbc0cb401b804e2e3c5ca800f000a04c45c48a0f05f207fc5c6805d15be07bc07480cd01aa1e2407f836b00dd00665c78027001e3db472a80071c260be400281ff1bb210bc6c18e61039613b43dd8edd023a3cbc04d4013971e009c002806300d62e5c007800702622e2417c81ff171a3b241238b9b037e041450781650f22183404189131eda00347d68e551c2637642178d5103ce360c73084ed00ba076c02987bb10ee01f405a8ef102de3ac486e8adf1dba3cbc7e084e9025500365c78027000a01740078ec905f2091c0e082e50dae2e545c78027001e0be400281ff171a3b24123800702622e245cd81c1020a283c0b287910d0e34f4031806b172e18340418f6d05ca3eb42f18e551c2637642178d5103ce360c73084ed0bbe38a40ed80530f7621dc0008c871716371c03e801b05c220840e58f2f1f82043a002cb9b171e009c0078367171200145c988d1020d00160138b8f11a2003c17c8005171a2e6c1b3821517120c2c05c8b94800b2e3c01388d1172a02340028a051b223bc40078007065a384c7148887013a091c17c8e55018a13a40d683cb1cc213cc5278b9b06ce0ba410a8b891aa20c3c18b88bb18fe178c0bd81db17323f0402585a700122e5c7d68013004e2e3c5ca8b971f5a13a4778800f17360d9c5c48c7f1f820adc632800c802706c403a800d9eda3b7408a4009804e2e3c5cc824705f2001c04b89af10f21054144828d024a11e2002c027171e3db40078e55000e091c5ca80c5035a0f2c730832d1c2638a44438edd0e4e02347a1809d11a20be40058b9b06ce08545c484e91bb201a46958a09015e31f40838a7d03b602b4115804b1e5e27b44f1803b0d6e001400c8027171e2e54046800f018a2e6c4688367171234ac0028667015602c476e8e55000e091c0d683cb1cc23cbc35b832d1c2638a4443872705f20ba4274803b1302027409d804b141208546ec83190cda002c0148fad00262e3c0138acb172a0234058824705f2003400485d10132035c3c08c870e0a07dc3b0401397323f040098b8f1e862e541238007036e02546478023006d004e6e28517038a004a00ccb8b1b8e39cc0db85171f5a323c0d08e911942006201bcca1006d00a60138b8f000a003c003809d05f2012c12382e906320d9c5c48215172a023404b854b169e26bc21d844721fa234c146815101520a0c0048c8720a500160138b8f001e091c17c82e906320d9c5c48007042a2e54046809d172e016c2a590fd11a600141c180a9050604646438c130af5004e5c7802700563a440078b9b06ce35445c48007065a384c0058e55172a3d0c01881171d5e06ec0868029095e34f401e8012805b3cbc83482b9005900de7e081fd1d5e3194089403597263cb40659069004100ce5cd84e500ee10ac239402f804e0be4003844f089209e2012c02705f209440e882e4803b105468f40199d5e3d3400c401b8d9a384c01f83fb1ff1005e01381a9034a069c2ee8da506ee011c6be400f971e003c05e8b94801f003c02b8b95011a28144fa400f8036005c5cb80570cde036c055802717260274007865b173619ac00d8017172e2e3402b8b9501c635ec06882f9029204ec5c58acb0181006674480188037005c5cb8085006a0d0408f8b94802f005c79e8b94802f2e3c5ca801d001e2e3402b8033002e021c070801b010a297c0964017802e00d40428033172a3ff408f4017848e00cc01c844f02e62e540468057006e02240508b99005e009c00e8b95011a003c5c68033018e2e4c2a5809d060e09f4159898f17361054012873f002e2e2402b82d9102a010c023813510a60ebc1b888a51419010e0138815019e015c8c89108805f009c0198039089e2e540468057006e02845cd8b99082a00940078b8d003a005c5c48b930a96027401782f905b206f40eb82b30086009c02b808d013a003c5c6865b0ce219bc05580d114ba23fc6bd813a8087010c0b9808d001e2e3439f805700f629743b18f6913e9010e0688a4911fe011c08088a508e62ebc6744039804e031c5c982f901e22d3a019c007004e2e4c2a5809d0066339c1234033972a03f4013800f1bb2005c6a981e7059a0b0c5c6801d0c8600946e290c902da37a42798e291712) (ReplayFast.packedGroup 5 0x371486484e9135e2d3c764800b1dba260400c84b90036009c5c780051736004400c84b9001e091c003801300a2237400682f9013a26bc159854b02622e24507805d01e6200c077847f01921b5c02582e9062e011200dc0a305120a347a18933040610f47b681fa80332e3c013801111ba003400782f9013a07a42a5800500ba3b24123801880272e3c013801111ba003400782f9013a07a42a5800500ba3b241238019171e009c00782f9000a07fc5c68adf000e04c45c4809d048e00348048b8b038207bc009401985ca26c440186d680232e3c013800f05f2001c04e8247001a40245c5800503fe2e340988b890bc63b2400c8adf0022004a00cc027171e003c0038e131caa00140988d5105f207fc6ec809d048e00348048dc52192002c4998b4f003611047e8802f1f5e2e6c60b801f135e3f0400c804905d212ac144804e80372e3c013800f001a001c12384e9000a04c46a882f903fe384c72a809d2012007c6ec842f1b06398476e8981003a3bc46728de109da1eec0158b89141e2e342f18ec915ce190445b8dc5219226bc1598b8b17360b644c7800b172a3d0c00d803112662e647e0886f082a09bc09f847308fe3d34286810909c608947c1804103362a44085893e803b2e3c01382f9000e0274123800d20122e2c5cd801b003a2e6200dc027171e2e54006800f05f200140ff8b8d1d922b9c5cd81311712004c09391a903dd004e0138b8f001e0be400281ff171a04c45c485e3172a03340c8401188ba07bc0e08104801b23440138b8f001e008c0028b9b000e3b24016805907422e5412382f905d20c6472a8e1303fe376421781311aa2360c7308013003e3714864800b1266072c71484ed0f762e2c0068fad172e2e345c485e3141e3b7427480f701be2b2c6d281c50326022c00d801101563bec382820700623f042cc89291452136c0738029108900b60138b8f172a00145cd800f048e0be401182e9063239540038e1303fe376421781311aa2360c7308013003e3714864800b1266072c71484ed0f762e2c0068fad172e2e345c485e3141e0004045801b1f8200b476e84e9159607140c98efb040e00c449484db0052020c2ef8e9700e61c6c6d24029971e00140988b8901da02fc014402d800200460138b8f001a004c5c5801b1f82003c003800502622e2417c81ff171a022c7a18b950bc62e6c123802305d20c645df8e551c2637642178d511b06398400f8dc52192002c49981cb1c523eb45cb8a0f09da018c0358edd09d2227c44d81c500763cbc6f0803102ea136c7a680290f22020c0088d6302220cd440e4029971e009c0078e55000e384c17c800503fe))) (q (ReplayFast.packedGroup 4 0x140ff8b8d02622e242f188d1075100560138b8f000a2e6c00782f9000e04c46a881ff1bb23b24009800d01b237148648e131caa007c20f801500223cb45c9842f1b063984276800b17323f043be8017166a00cc1b08edd007624cc5e486b70342110c7d78020802f009c5c78f6d00222e4c0078e55000e384c17c800503fe376421781311aa2360c73084ed1d92004c00680d9003e1eec796879d01963f0400b8027171e001400782f91d9207fc009800d01b2001c0988d511bb237148648e1300163954499401785222e4407c4013971e009c0088f2d172600340078007000a04c45c48a0f1caa384c17c81ff1bb210bc6a88d831cc213b45cd805d1d92091c00588dd1dba04743368049004a144c25e84b91716371400f81df019600640138b8f00222e4c0078e55000e384c17c800503fe376421781311aa2360c73084ed1dba19b47968b9b1d920474289801f03be032c6e290c917122e3400682470092070400b82e9063212f42f1800b0742024408189af1f820a241468933040621bc0d080128033361c5008eb1000203cc7b690f100fe057423d8d3d17323f04242848301f232a447b40139eda03e2008c027171e003c1238007000a2e6c008801300a2395470982f903fe376421781311aa2360c73084ed013a0034804801f0f76) (q (ReplayFast.packedGroup 3 0x39842768b9b17122e3476482470016178c006801117263cb400080a306323b74274811d0cda01242898cab00b207046e2801f1a7e0e8404890c90d6e040c5cc8fc10efa24cc0e28003005e3ebc01a4003804e2e3c00788d105f200140ff8b8d02622e242f18a0f17363b241238001014600445c9811d00b202440068319009207041d08cab1a7e040c0048003173210544f3801300c601ac02e8ae708e6090c3c98cff195e1acc0478cee8003009c0088b93023a2e3c0138005001e3b24009800d01b22e2c5cd800105f207fc5c681311712178c12382e901ba0c6400a8adf08ba057404190491152009c5c7800f05f2) (ReplayFast.packedGroup 0 0x27171e003c72a80071c260be400281ff1bb210bc0988d511b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000004000000000000000000000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000004000000000000000000000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000004000000000000000000000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 182, 205, 207, 219, 234] 0x4000800a000004000000000000000000000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
