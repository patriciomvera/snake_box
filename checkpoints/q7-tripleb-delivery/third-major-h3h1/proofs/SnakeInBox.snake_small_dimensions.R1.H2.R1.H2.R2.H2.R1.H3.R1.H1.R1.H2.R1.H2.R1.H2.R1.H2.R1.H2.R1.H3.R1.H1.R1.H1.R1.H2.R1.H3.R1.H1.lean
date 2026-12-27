import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce19c31847) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xc4581300)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdfdb836e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1be35c4f897)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x110e1a268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x10213d) (leaf 0x123816)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x14227c1081f)) (.fork (leaf 0x16228448889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x105e04262)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfe1ec3985b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11a804)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11c63126e)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xcbd9031e)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xffdf83ee)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xee1cc33857) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x128820)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3946a8c5)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xf61d439833) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12589a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2744a815) (leaf 0x1578fe))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x133836)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x87)) (.fork (leaf 0x1021f43685d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf25dd256)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a8c4)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a433849) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc7d8830e)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1322240c809)) (.fork (leaf 0x13a2444688b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x12f82e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ea1d439855) (leaf 0x146685286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe2dbe24e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee39c5b8a7)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x11361f26a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e23a473869)) (.fork (leaf 0x1021c436831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x124818)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xba15426845)) (.fork (leaf 0x16a2644a893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10960b264)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1f61ec3983b) (leaf 0x149862))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xee5d53a8)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb7d68236)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x139842)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 25 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1b43584d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x122814)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x11718f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x102dfe3fa)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x112a23)) (.fork (leaf 0x1021e434839) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe75c738c)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11862926c)) (leaf 0x1ee35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1e61ec39863) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023e440879)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10de14426)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x6704e)) (.fork (leaf 0x18624c41803) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12d82a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc0d7a2f2)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13b846)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 23 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1181df)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc658523e)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12620c09803)) (.fork (leaf 0x15623c45883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf03de)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe0dba372)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c4f89b)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x111e1c268)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xde19c2782f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd55a3246)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a625449883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x107607262)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10ea1b)) (.fork (leaf 0xf61cc3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xecdd2254)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xb5d64234)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e635270)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x11018f) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x101dfc260)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xee19c2b837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5388)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be36c6b8d3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11762726c)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61d439833) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdc5b124a)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0xde1ac33863)) (.fork (leaf 0x1ae27c4c897) (leaf 0x2b3))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10ce12422)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x5702e)) (.fork (leaf 0x12622c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf45e1258)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x11d88a)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 4 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61bc35863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba1340e80d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfedf63ea)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe3dc024e)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x114621440)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239454869)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xda1ac2684b)) (.fork (leaf 0x16a2744c895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x10a60d264)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2023e478881)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf05d9256)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb9d6c236)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12263d272)) (leaf 0x1f636c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 14 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 25 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1da1b42682d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xd1d9c244)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1a224447889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x103e003fe)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11a62d26e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1e61cc31853) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdedb624c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1348b8)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf8dea25a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc2d7e23c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x101163) (leaf 0x12964b276)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11f80e)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15623445883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe05b9370)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c4e89b)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11161b268)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1ac2782f) (leaf 0x140850))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd45a1246)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x7e0dc17827)) (.fork (leaf 0x340580a012223846010) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x106605262)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12a824)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb4d62234)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1388c0)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121892)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xba1540e815)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x130830)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xee1cc2b837) (leaf 0x14585a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe5dc4250)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1368bc)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1161ef)) (.fork (leaf 0xea1cc31833) (leaf 0x13e675282))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdbdb024a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ae2644b893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10c611266)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x4f01e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbdd742e6)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce39471863)) (.fork (leaf 0xf61bc3686b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120810)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x19222424809)) (.fork (leaf 0x15a2744888d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10c175) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf24e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x113e2043e)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d239c64869)) (.fork (leaf 0x1021c434831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd7da8248)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee19c2b847)) (.fork (leaf 0x1aa2744a893) (leaf 0x185703604))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x109e0c264)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023fc70881)) (.fork (leaf 0x1f61ec3585b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb8d6a236)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12163b272)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee39c71867)) (.fork (leaf 0xda1ac2682d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd0d9a244)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14224447889) (leaf 0x152874))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1035ff3fc)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb0d5a2b2)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13783e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0x1e61ec39833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12681c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023fc4087f)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bf))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x10e615428)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x6d05a)) (.fork (leaf 0x13224444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf7de825a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11e80c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 23 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a433829) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc758723e)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x18620c21803)) (.fork (leaf 0x1962ac45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfcdf225c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf21d439855) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12789e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da394568a5)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13583a)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x108a0f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4346)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1722dc1c837)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1328b4)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeddd4254)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb6d66234)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f637270)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xced96242)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xee15c1b817)) (.fork (leaf 0x11318f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1025fd3f8)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe6dc638a)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc6d8d3)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x117e2826c)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc69873)) (.fork (leaf 0xee1cc31833) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xdcdb224a)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf61cc35863)) (.fork (leaf 0x16e27c4b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10d613424)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x5b036)) (.fork (leaf 0x18622c41803) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xf55e3258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbfd782ee)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x126645274)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61ac3184b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcad8e240)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xda1341680d)) (.fork (leaf 0x10f18d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xff5f73ec)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1dc39857) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe45c124e)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xee1d439863) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd9dac248)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb215c2a853)) (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x10ae0e264)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x85)) (.fork (leaf 0x1021f43d86d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf15db256)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xbbd702de)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12363f272)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 3 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xde1ac3384f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd259d338)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf616c1d81b)) (.fork (leaf 0x16224446889) (leaf 0x153876))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1318b2)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb2d5e2ba)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11b62f26e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61cc29833) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdf5b736c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3545a895)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110619268)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12e82c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12a64d276)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc4d82302)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13623445883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfb5ef25c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe05b924c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14227c4e89b)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x110e1a432)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10813d) (leaf 0x123896)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15a29416825)) (.fork (leaf 0x1a22c448889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xea15422815) (leaf 0x105e04406)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3983b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x138840)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(pinD h 10 1 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121812)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde13c1780f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1005f93f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1288a0)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8c7)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13683c)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x114a27)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdb5af24a)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1aa2d44a815) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1338b6)) (leaf 0x3a03c0688ce19832048050)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4e01c)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c828)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xbd5732e4)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x124e42274)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1b435863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc8589310)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15222414809)) (.fork (leaf 0x15a2744688b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12f8ae)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe2dbe37a)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x17a2ec568ab)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x113e2026a)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23a473869)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124898)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xbe15c27847)) (.fork (leaf 0x16a2744a893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10960b414)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc78881)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xeedd63aa)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb8569236)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1398c2)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1b43582d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x122894)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xba16c0e81b)) (.fork (leaf 0x12223c46889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1035ff260)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1021e42c839) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc8250)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3cc738e3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x118e2a26c)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1e61ec39853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9611421803) (leaf 0xdd5b3364)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10e615266)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x18628c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf75e725a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc157b2f4)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b8c6)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 23 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d1)) (.fork (leaf 0xe21a433849) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc6d8623e)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14620c11803)) (.fork (leaf 0x19623c45883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0x10c145) (leaf 0x12781e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f636c5d89b)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x111e1c436)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd5da4246)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf61cc1d833)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x132834)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x110a1f)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xed5d3254)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb6565234)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11ee36270)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xce595242)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x11218f) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1025fd260)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe6dc6250)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11762744c)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f63d479873)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdc5b1360)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b5))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5a034)) (.fork (leaf 0x14622c41803) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf4de2258)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbf57723a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x125e44486)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61bc3584b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xca58d240)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13a2340e80d)) (.fork (leaf 0x10e18d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xff5f725e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc037e)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x114e2226a)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61dc3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd95ab248)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1aa2744c895) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10a60d418)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x5)) (.fork (leaf 0x102a03) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xf0dda256)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0xba56d236)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x122e3e272)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 18 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(inc h 2 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc3582f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd1d9c336)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14224446889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x131832)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0xfa1ec3585b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb255d2b8)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11ae2e26e)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1e634c59873)) (.fork (leaf 0x1e61cc31833) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdf5b724c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x10fe18268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf95eb25a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc357f23c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x129e4c276)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x116a2b)) (.fork (leaf 0x1ce19c23827) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11f88e)) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x11620c05803)) (.fork (leaf 0x19623445883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfbdf025c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe0dba24c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11161b434)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1408d0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd4da2246)) (leaf 0x1161ab))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1622b41882d)) (.fork (leaf 0x12e25449883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x106e06262)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f636c5d87b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x148860))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a8a4)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xb5563234)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11de34270)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 10 4 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xcd593242)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x10d18f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1308b0)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1458da))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe65c5250)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x116e2626c)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e61d439863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xdbdb035e)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238440861)) (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x5602c)) (.fork (leaf 0x20220438841) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf3de0258)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x11d80a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125643484)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf61b435863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120890)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744680d) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfedf625e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xf21dc39857) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe35bf37c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11462126a)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d239c54869)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xba16c2684b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15687c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x109e0c416)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023fc60881)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12b8a6)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb956b236)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x121e3c272)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1da1b43584d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd159b244)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16224447889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x103e00260)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb155b2b4)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1378be)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc59873)) (.fork (leaf 0xe618c29833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12689c)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422644b889) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x134838)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x72064)) (.fork (leaf 0x15224444809) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf85e925a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e88c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x128e4a276)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 23 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21a433849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xc758730c)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x12222408809)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1d439855) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe25bd24e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3945a8a5)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1358ba)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c72869)) (.fork (leaf 0x1021c436869) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd65a5348)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x20230440841)) (.fork (leaf 0x13a2644a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x108e0a264)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1f61ec3985b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xee5d5254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11b806)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11fe38270)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0xe21b43582d) (leaf 0x13f84e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcf597242)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x4207c0e81b)) (.fork (leaf 0x11518f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x102dfe260)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021e43a839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c7250)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728e3)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x117e2844e)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1e61dc39863) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdcdb2362)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c440871)) (.fork (leaf 0x1ae27c4b893) (leaf 0x2b9))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10de14266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x5d03a)) (.fork (leaf 0x14624c41803) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xf5de4258)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xc05792f0)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x126e46274)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcb58f240)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11518d) (leaf 0x150870))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xffdf825e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3945a875)) (.fork (leaf 0xfe1dc39837) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe45c1380)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc5d8b3)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12581a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xba16c2a853)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15787e))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x10ae0e41a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x7)) (.fork (leaf 0x1021f43a83d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf1ddc256)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xbc5712e0)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13a844)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1422741081d)) (.fork (leaf 0x1a224446889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x105603262)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1478de))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11be3026e)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdfdb824c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x17e2dc4f897)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110619430)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e8ac)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc3d802fe)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13c848)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282c7798edd13f93cd677989f89e6723843ab4f3191c21492797c8e10a453cb647085209e57237428c4f2991b60a22793c8db02a53c9646d807e9e47236c03e4f21876e1fd447a4f1f8e9a23da78ec8970abe1a9278dc8e5012a3c661ec81149e2f1dbc3bc88f507a20e7278ac3ad073d3c4e2d188c30e093c461958eae9e1f23c421e829f05dd3c362f785f112093c2e08c88e49e132fc45f98f07854223c2782cbd11d7a2f4a781c19911d13c0646f8edf02d1366647281151b32046a77fc07300d9368616f8da105cd3bf6473865f12ee197277dc31706ea0a3c1b64e3f946228cc76cc56111d53b4e2ba809911d93b5655b8ebb15713b8e56a8ad71dbf23a40b3862711d93b6e5628943158d3b5e5718ec315c93b962cb80d311dd3bde5518aa114ea24fc53b4ef1951604245464ef99df22a745458a8d1dd63be47778ee1153a3bc45258a5b14da3be47708eed153a3bc454f8a83150a29d453b8a6914b23bdc5244eeb94be24ec5304ef1951a2a2c520892b14853be677c8ef11dc229747778a4f1dd628fc7738a2f1dca3b5c76d8edf1dc63b547698d751ae626fa769ced313993b5676a89da9dc73b8c4f24edf9dbe27ca76dcedb14053b5e76b8a129dcb3b945104ef19dc23bbc7768ee71dd229c45398a5f14c2296c5258a4d1482290c51d8a2914363bc476e8ed913f627f44fb89eb1c7e27a2778ca0b140a281c0858ef09df33b847778eed150e2a2453a8a771dea29b452d8a4d1def28e4518892714653bd653b8a7514be24d45304ef39de6279c75b89e89de73b644f54ef18b922392770ca511d82294a777ceed1dd628f2776ceed1dde3b8476e8ed9141a283c50389fb13fa27dc4f58e3d13d13bbe7748a1c9ddb3b9c5154eeb9dd63ba47728a1e9dd73b9c5164ee9942a3afc50b4ee794463ae45124ee59dae3b845084ed79db63b5c5004edb9dbe3b6c4f84edf9dc63b7c4f14ee39dc63b946b98d7113793b9676989ca9dc73b544ec4ee19dae3b744ff4ed79db63b5c4f74edb9dbe3b6c4f04edf9dbe3b846b88d6f13753b8676989c89dbf3b544eb4edd9dae3b644f64ed79db63b5c4ef4edb9db63b746b78d6d13713b7676989c69db73b544ea4ed99dae277476c8edb1ad635a44da4edb9da6270a76cced513a13b5e76b8ed91ada35ac4db4ed99da6271276bc9d31dab237c4e74ed391b62702768c00912ea002a767c00912e6002a766c00912e2002a765c00912de002a764c00912ce002a763c009129e002a762c005122a001a761c0051226001a760c0051222001a75fc005121e001a75ec001121a000a75dc0011216000a75cc0011212000a75bc001120e000a75ac8e111ba2402759c8df11b623fa758c8dd11c223f2757c8db11be23ea756c00b11b20022755c00b11ae0022754c00b11aa0022753c00b11a60022752c00b11a20022751c8cf00153a8645a800a9d3f22cc0054e9d90ce002a74dc80b00153a663b080069d2f1d7c0034e958eba001a749c75b000d3a463a180029d1f1d040014e8d8e7e000a745c73d00053a2639d80029d0f1ce40014e858e6e002a741c73500153a0631d80069cff18e40034e7d8c6e001a73dc635000d39e631980069cef18c40034e758c5e001a739c62d000d39c630580029cdf18240014e6d8b02001a735c57f000d39a62be80069ccf15ec0034e658af2001a731c577000d39862a580029cbf15240014e5d8a8e000a72dc543000d39662a080069caf14fc0034e558a7a001a729c53b000d394629c80069c9f14dc0034e4d8a6a001a725c533000d392628680029c8f142c0014e458a12000a721c5070005390628280029c7f140c0014e3d8a02000a71dc00709fe001271cc00709fa001271bc00709f6001271ac00709f20012719c00709ee0012718c00709ea0012717c00309e60002716c00309e20002715c00309de0002714c00309da0002713c00309d60002712c00309d20002711c00909ce002a710c4e10011387e26f80089c3b13740044e1b8966002270cc4b10011385e25780089c2b115c0044e1388aa0022708c4530011383e22880089c1b113c0044e0b87ca0022704c3e30011381e15980049c0b0ac40024e03855e0012700c2ad000937fe15580049bfb0aa40024dfb854e00126fcc2a5000937de15180049beb09ec0004df384f200026f8c277000137be13a80009bdb09cc0004deb84de00226f4c26d0011379e13580089bcb09a40044de384ce00226f0c17d0009377e0bd80049bbb05e40024ddb82ee00126ecc1750009375e0b980049bab05c40024dd382de00126e8c16d0009373e0a580009b9b05240004dcb828e00026e4c1450001371e0a180009b8b05040004dc3815a00126e0c0ab000936fe05480049b7b029c0024dbb814a00126dcc0a3000936de05080049b6b027c0024db3813a00126d8c09b000936be03580009b5b01a40004dab80ce00026d4c0650001369e03180049b4b01840024da380be00126d0c05d0009367e02d80049b3b01640024d9b80ae00126ccc0550009365e02980049b2b00a40004d93804e00026c8c0250001363e0028023000d36360028021000d362e002801f000d3626002801d000d361e002801b000d36160028019000d360e0008017000536060008015000535fe0008013000535f60008011000535ee000800f000535e6000800d0005) (ReplayFast.packedGroup 6 0x23ac351898f0d3d3cfe47588951e83184c34d4ed58ee21db47584ee391ca3c2c494811e9daf0ddc1b989029db723d43f189a50fbd43168628edb1dae3b8c7a58ad31daa3d0479f8ef91dda3bbc7708ab315422ad452f8ef51de2298452f8aa3154228c451980df0b5e238a778ca39149a3bc45308a5f15462a845208a43020e17044724ef194b6292452c8a6f15063bc454c4f3f9e7e29a47a18ef714fd3d067a18ef71e822a0c54d8ef915693b6e5788afaa18b2c3c58690c515fa3b6c57f50c59e962b3c7a98f5b1dd32bc457c4f4b9e963ba47738a9b218a3d045424ee995623b9c54a8a8b151a2abc551894115413b9e8628a8114fe3bd4863cf3d14c9431679e8f3f14d53cf679e90c5218e3b9c77490c31de5431e71f8a36a18b42a452350c391e223a45038051140943065e18ec7178942fe5ff8ec5180142f66069057181d42ee65e8ff1197d42e685c88f71a16217c68650b991ce342c21c8d0ca16f23dc69b906f1a693ce66ab8ecf1ab142d66af8ed11ac13d0679f8a6f1e8242a47778a4a9e7f3cfc85a8e3f1e7142d68548a489c7f28c44758a331c7e3e8c47150b383e223b2858c8eb112a42be30d869aa15b23a40d590ab80863e527e9c8f91fa63ecc43e50a994823b4c52150a795422a8c30185fd1d694296479831705060d3a851c5130b69428647481991ba6067284fc8f9112a19d4442509d85320b2413e509b8a2a198284cc5590d49425e35088eaa12b186c350502d91c60edc1d6902d1f19424e3bb85550a99424676f8ed30d6a07c2847c5830b0a3ac2846c8eb112e1a72845c8f7104e268441450898d3223aa843c31306123aca842c8ed03f207c40468eb3040a07fc4815083811a3aca840cc95192e40443e188f2a0ff23e443e89a711093c461938f10a0fb07ec476507ba0de23da83cc48511f141de1b28df906d541d64738435030941ce32d88e6a0e31dcc19c88f4a0df227c4754e6391ca1764731906d8bca3ad2835c8f501a20f541d050699126203c443506791ea034426983a0a0cb10b42188902a0c716ec471506182c607c282fc0bb017e3aba82ec3f307e23aba82dc42f0866240a82cc8f11fe20be282bc2cf11e138667628e1b1c320ad282ac8f30f3a26843cf4e6391ca176473185d4a0a73d9c17050518f3623ca827c82311ed41363f288f4a09717fc3008904a0932134424884710963ad42fc85fb1209411e679884f19e9411647a87e713161fa2821cb77041a2de2820c6690cda241281fc8e911e23fdc2228fdd05de06646fb903d9ba63aca7d9c7871f6540ee477863f0d1e1bea81cc4cf11e940de69e84ad1a7d409e21e9026a06b23bc39186890dfd40ce38886faa0631ef43dc8eb4a05f25140cf502d8ab623ca815c2f311e140a65958b40a04f0a7c17d5025823a2392811c3e9087a107a810c7a111e5407e1f4843f083d407611188eea037112417a50198c7e405e308860ca02b347c7658d20a02723bc1268fcea02332541bd8c96a01f33cc67a885510ae3ad2806c8e504ba047a805c11f11c9402618c8484a00f22044cf8886a00b23d41d0895f07393b4e04b8ed311c9400e6348c7ea003331c7648cc89feb35047fa4fff91ea0ca41ce4ffd92c2121a7fdc6c111d93fe6477859511861bfa7fbc8f1088a0bca766cecd1a953fd67668d489fe7212442389049fe30f6c4784fef914622844824fed8f0a3f627f5c8e30e22161c2db4fe9907a26cc4204fe78b0615327f2c6171d693f8e478844505e93f861cf88f49fbf23d42ca88c30fc93f7647484451f293f6e3dd89049d9b35147668d469fb31a443478eb09faf3e4443e4fcd8f063f327eac6fd133e1c0a7e9c68d0d163ac27e2cfc511c53f464b1839e9f9f23bc0e78fb89f9b1e047584fcb834623a27e4ce691cf23ad27e3c39d11e93f162da89830b653f0e1d088f49f831c544754fbf96ee080c5bc4fbd862a0e927ddc22511dd3e0e7c188f29f7308844774fb79d1e3ac27dac8ed0d12229c35b4fb38f0a3ac27d8c2f711e13ebe76684b49f5b23bc12a82289f5708a44774fa9890623e27d3cecd071a12d27d2c2bd056e3aba7d1c0790ac623ca7d0c8e902ca10fc7814f7f858e3dfa7cfcebb0d02183c3064f9d912e21fa7cdc229129608927ccc37906ea3aca7cbc37709360da27cac19d11d13e4e47c8885135a22027c8c81b103a3ac27c7c8ef0996075c1104f8d8b72238a7c5c3e9094611fa7c4c7fb0ffe24127c3c7f10fda24127c2c335066e3aba7c1ce970f3a1ecc75a4f818b7a238a7bfc2c11d5d3df603a869a9ef723b4251808f03e13dce1fa88f7113a3dca7bcc123024a3aca7bbc8ed094a024c0f84f75894a11fa7b9c74b109620927b8c47f1edf0cc41978eae9edb0ed44714e9791e61e6c74b879c9ed7124434d4f1591ea0b0c78a4f69864a0c8c7574f6785fa0c0c7594f659ace35da782cf0517b93d8e7828bda9ec33c145ec4f5f9e0a2f5a7aecf0517a93b5e76b8aee9eb73b5c5764f599dae2baa7abced715d13d5676b8ae69dc73b8c5704f539dc62b7a7a8cee315b93d3e7718ada9e9b3b8c56c4ed59daa2b0a7a5ced515813d2676a8abe9e8f3b5455e4f459daa2aea7a1cef915653d067708a5a9e7f3b8452c4f3d9dc2295a79dcee114a93ce67768a389dcf3b9c5144f379dce289a774cee914353b767748a189de7)) (q (ReplayFast.packedGroup 6 0x3c265f48f50a17f2f947ac50bd9eba42f485f8be31e122fd285fd0bf180542f685e8c109e0b2ecc7824f6397623d8a7b0cbaf1ec143de5d68f60a1832ea47af4f5da42a3d748608ba721ee2ee2860d0c1178d48565c8921396f648465b2920f969e483659f920b96523d1658a8f4da1862c027aacaa72151430e85c90c31eaa3d345648aa51e89430e5788af2a1732a3c79cca6314f13cee4fb8f3aa16b27d479d4f659eca42d479c8d5ca16b42d46b24f659eca42e479c8d5aa17342d46b15015a02a347485c8d12a02b40546934f359e6a346c85c8d109e6b40546924edd9dba346485c8d0e9dbb40546914f379e6e42ec6624f37a002333a71fce3f2176330a71fd00119993d1e7a38e3f1e122ff271fd0bf18153d1e85e8c189e9f3d3c7a38f0917f53d1e85f8c089e9f42f460b4f519ea23d3c7848bf89e9f42fc6034f51a17a30527accf591ea23c245fb4f51a17e30127acd0bd18253c167828f5921ee2f027acd0c1179d3d8e7b18f5921ee2efa7acd0c117993d867b08f5921ee2ef27acd0c117953d7e7af8f5921ee2eea7acd0c117913d5e7ab8f591e922b347a84f5795e22bda854d0a91eae3d3c7a38acaa1532bc457a4f3b9e7642a471f8f371dba3cd486152098c3e23aa903c5170076238a902c81511ed480e68a90e71a2d480640c86130d0245ea8ffccb5196647fc65983c3196947fe79088f29ee323e42528f70a1e73aec0af814ca103325464b908121e547f647a832d07a2434a84ecebd213947ee75c80b1011e01b28fcc89511ed424e75c9092a02f3aec80b50499d72024c0365069a0d223e2825c8471092412c82451f79d723f9a8fac2bb11e147ce779872ca3e323e41998f74a3df23e444a881710fd3e2e7c588f8a3db0dac4aa836ca3d70dbc4948368a3d3238c2db897b1f01479e47a87e113121fa28f2c8eb0d4625f435051e391f212244a584829fab3f5447751e19d8202ba8efc48711f1477623f88f8a3b7122447c51d98d7e23b28ebc6bb11d9475634f88eaa3a71a8c47551d18d7a23b28e7c6b911d9473633088e6a3970d1c47951c99d7a1d128e3c82511ed3b3e76784e2a38b0e9c47a51c3874a23d28e0c3a311e946fe2da88e2a37b16dc47151bb8dfe23ba8dcc6fb11dd46de76f88e10c5146d675e827ca3671e7447951b19d7e15128d7cec9101946b63f488f4a3571f8447a51a98fc623d28d3cebb029946961a288f2a3470d2447951a1869623ca8cfc34f11e5467676483e6a3370d3447951999d8618f28cbceb900d9465607c88e2a32703ec471519181fa238a8c7c10111c5463675b802aa317067c47451898fce23d28c3cec505693b2e7658458a30b066c47451838316239a8c0c18511cd45fe0c388e6a2fb0624473517b9d7618328bcc1f511d945de0fb88eca2eb07cc47651739d8e09c28b8c1f911d945be3ef88f4a2db0bc4478516b904e23da8b4c82911ed459e32e88e6a2cb195c47351638cbe239a8b0c65911cd457e41588f6a2bb3b3c466515b85f223c28acc2ef11e1455e44088f8a2ab221447c515390fa23e28a8c70111dd453e34d88eaa29b208447b514b910e23e28a4c88311f1451e43f88f8a28b045c4725143822a23928a0c48111f144fe11388ee9f373e6c477513d8bb6239289dceb90a9944e62ef88e4a26f175447251358bba2392899c5d711c944c638188eea25b176447250c78dfa23ba897c6f911dd3b4676884e4a21b102c20789029e933d248868aab155a2a8c5508ef7225e44345558ef715422a8c55685eb11ca2a345488a7b218e297c7728a60a25f238c09588e515162a4453d90c71dd7297c5308ee78b4e031c47a510da21a3b9c5468a8b1dd63b9c545912f221a44b48638a7d14c63cec8548e3f1e6e3b748618f3513ea246c4fb512f9dce2a2c88688e314ee29ec89690c69dd729d453d8eeb218d44b652f80b914c140c664a9031192d44ae4778711207544a61b58f9906ee0dcc0db81bb1205449e0c188e6a24b0b241668eaea24723e4453868920fd448606780cb1d5d447e471870d0abe3e32874c8e902be3c0a88ed11d084e1094463895b21d1447688888f4a23723a40ad81a71f954466472825d0092045288bced1098e139288ac11b11c9444e47882ef05e60a4c6d28eb2a223109c4ad8424a187430c5044ee79dce2a5285bd0b71a75443e85b8d38a21b3b9c54b4e3f9c7e28d2854d0a91489442e01b8da705c14426476809504ba42ca883c8eb0d8e1a7a882cc45060a311a881cb770d922de2880cc950f6a325a87fcef307be174c08b50fd91ea1f847439050a1f736647594dfd85be37f417050f99d8a3aca87bcbb71de62ed287acb85170e2ddc5bc8b6b129a2d8a879c7bf120943c635b88eca1df23d41ce8933074d43b647180fb125e03e2875c7f505760b7a874d0570fbd439e22388f0a1cb0b9c48c82e2a1c7371478150e1887e434286fc8f31f3223cc18a83ad069d43760d088e8a1b73bcc39188e911ca11240278f02a1b3058447450d79122223448250d5862a0e8a869c3a312ae0e72868c42712b2107a867c8e30206246407f50cd895242ca865c44508554326464851a9de73bcc864826311d1432639488e49de723bc129825b11da1cac4724f4391de08c480e4ef183b2075c7574ef58ae61752770c38b0f6a23ca777c2f511e13bb675b850e9df3) (ReplayFast.packedGroup 6 0x224c479536184aa239298dcc6518fa323498d535f901e455a994c08526514d76477824d1f714d6e59281bd164d4d66589921ea6af31dc854cc8919313bde2b690f09e973d2c77b90a8a6ab2254475535380ee4a3299ac231266a23aa9a8cc4f269f308c61c534d964a19945934f1d8e2a3c729a5ccf310b233d29a4cb25035e2c9a9a3cc95070e325a9a2c8e70c2a19948b1534399ba33a29a0c8e5012a450a846c8eb11e639b42ae908ca67f2d345aa533d9e0e0dba733c12511c939b67368e6723654cee0e581cd1d5d4ce63078eb0a66f2ddc3668b78a637491c86092491956492c71f931aa5c323b436292e0a66b186c473533395462a8409b813b1d654cc68bd8eb09cf739ec84b532f91ca09548a1532d98f64cae6468c9ca65301bc8cb5327993a32aa992c2cb25f54c8e5ef92eb17c14c8647782551f714c7e21e8428a63b394c72591329f9f093c7e74e55a2c239548b1531ba49e335c98a931999be4c5e6758cf89dc33b847595315a4ae3cd476692211eb63fd47a453138c364592988c6c71d694c3e5aa8b6aa61b19ac8b2530b8c364532984c615229d4c1e363856b23a14c162a9913aa60744e44c0912ca60323942f1856922794bfe2b7913aa5fb238c2af8715237d4bee222841ea5f32394068824f22854bde8a78e67212d4bd647185e30ab23e32979c8f7086a239c30d885f22d14af695e88eca05b079c0f58f02a5ab4b541b24f6d9eda0ed42f1902ca5e3477425288eca5df02f40608eaea5db1c2c9668704a5d73c7c14388f2a5d31fbc3fb8ff2a5cf111447852e591ee45a49598e531cb24592971c43500720b7a8bcd179128a45da970c62323b14aee0e792baa5bf439c21152dd91ce37f49469180a5b704fc09e8902a5b344bc4c991baa5af238c82592b30a2a47a296aced3012a44da969c8f7120a3fcc42d916aa5a30f4405b83a8a59f407c47452cd8c8218fc75852cb90be239a944d12125114b2631f9016a58f238c2ad85e31f194b162d188e30fe6156c2f187111f194b0e30c8eb49d3345a474c904ea58320444098eb0a57f23cc2ae91d51cda46ca95ec5670d8e3fee7fd899123a14aee0619286a573367c6d1918ea56f12942569152a56b06c40db8f98a52b4aac4c99294a567212c958c84d1d694abe90283e911ee22548a352a788ce4a9a956ced911c54aae779824d23754aa64769171125a41f2817c8e9205e3e52953d06f228d4a9616180c124fd4a8e45388eca543091c12f8902a53f0a0c8da529d805e03048c6529b853a46d294cd1b90e0a073c39188eca52f07540e98eaea52b3bcc126912ea5271c8438391baa523069c0d58f98a51f08c411e91baa51b069c0d58eb2a5170344944c3d107514a1e1268231045541be83788f6a50b23b40ad820722f14a0e4738037035645fa940c80f11ed49fe018918ca4fb166c89d527b85a20b4c7575279902e206475852778fea0f0c47950c1993a327c8088c8918da31da7b0d213245e2e0c7af8f05172e3d8485f923516de4304612921524762e147a88c51241a400c5cd8c6518f23d8c7a78c27187a314c6338c7b2486323c9248c9d249632ac9278e3f24ae335c7668cdf1ea633ac7b28cf91fea3cd4910527598e6322a939cc73190948366258c60a42b307c61a4f51983e30ea860d0c11ea142fe86090be9ebf2df45c94f5d96fa2e627acd20b16cd484e5a88b66a42f2d445b64f459e8a2d02861d0c3163948665818b1ca43b430c58b521f96062c5a90dd21b243e321a90dd21b243a31d290dd0bd2436318a85ed0bd2432313285ed0bd242e30da85ed0bd24263d647ae8be6a17b42f46105213a4263d7c90a8baaa42748449098b94a423483c9088b7ea41f482c9078b68a417482c9068b52a4173d149058b429e8b3d347a28b2c9e9b430c7a68b189dff3ae46bf8f691dfd430e7aa90c3160949c66bd8d791d6e012c7d2802aa4df3fc4402526d9d7202ec03981cd00d93f9e3c185531d721a0c2b78fe6a0333aec40c868f203149ae3998530a4d3201c28f5267900e14ba932c8630a59498e458862aa4c3232c3ac525f919614a292ec8c90ec9496e1328082a4b311340e450b7889a055a79cc4db048142e626d81549e7b136c0404f4b9e963cf2854cf4b152242a485c8aa89eab3d2c7aa8f391525405680a90b6a17742ec85b5223a02a488a92bd0bb244549566788cfea4a733bc67f525199e233f2927ccef19f9493666c8ce4a49733646715249995e3cda923cc93194549166488ca2a487324c65052419922328291fcc69190148f66358c7ea477310462b52399886315a91bcc4318b148d67a38c2a9e0b2e7c782523397423c12918cb75171148be5b98b88a45b2dd45c5522b96922d72862d0c5167148a68628b369e7b2a447aa4f4b9e963cf45334f4b94c629f27b2cd4f1ec93d266a68f649ea7353c6a94f5b9a9a354a913d22716413ba69138b1ea18b489c8628b229eaf3d5c5835227a44e3ba47ad8f531e923d2c56852279eae2c2a912cf5716113d966a88f649d9b350c76650b79a6642da911cd31216d443e697910ea44334b488750159a12405285dcd0720293cd66828f349dbb340c76e4f3799763cda71fccb91c7d400665b900121763302800d0011995487e638921d98be486e62492199866485e85e8c1c9e8f2fbc7a34f4f97da3d3a7a8cbeb1ea1))) (q (q (ReplayFast.packedGroup 6 0x1dbc47788c728ae23aaa2dc70b259a46e270ace151205516682c904ca8af19f444b8888a8ab471c4c6915ea8a74b2c8af54518d12229c444544f8f8a4acc75f83811d65513601c9126a0a70aec829544b899223d4a1788f3099623bc463846b08ea168c2d585a91f2223ac472876f11de19f444b8889114e23b4a25910911d1512e0af88e8a893225c8a754479bfe380c8725445829e00e47598dff1c060b8aa17d42f11d2111447854438eaa4722a20c89511113796477870b287150fe22288f0a85f50bc2388425057623c2733c5950b5a399c711518b91d2462c48f90dca86723bc33e9433234e3764a1a92d90b4623a48c590dd123e2392a1dc04f207d50de1e092e29c47238c01a83c1231d50f618783c1006a0b82a17c4c911ea132c47788c7096e12fc2388475082a10d4473942f234e0ddca1e8e23286e50ec96c85950b5a168c47188e527fa50fc6ec8de51f32366c771543fa1ba092c474543d86e60ddc832543ba86a4ad447454359de64372a1bc67d11d550be4758dc5086a239c47a88ef0cfa1c2ca198f99085a23dca179437286950e6477887b1f6619048dc54378b2a238aa1ac89511de19f43858ebb237223a4320880f25463ecc444543382b223a2951cdc521e64a8aa0ed41d11d542ae12e8f02a85f3b5c09c942f215650c647488e521e640d4476542f91de16b42d1942ea15723bc96c8ef311d206dc855542f91ca3b5ca17804311d150be771824b11d150b62d188e4a857203c4528888a85346ec7798fca9ccf16542d18e6711c5509e4758151229e509644a88f6a84750648bf54218e161c3c8c0541f812a4512a0ec67d2161506e477941b0cfa23aaa0dc8ef2836239c38890b0a837053c8d3815911d13c2e7858db32285506690488f6a82f1e3c7d191a0a82b16ac7d9540da81a3664a09d0771d653b9e05c8ee711c950464528fcd11113f067e090b0a5ff167497f539fa73e0744476540f914e454aa06c8e50246022c88a5191a32636e48c8540b91f2073c7ba5409862a030c1e69384a80f0f6404a8364a0db178c8365405912a23daa01d1271bb24602965c43525955006472912d12fe44d29ffc28505cd4ff6093812912054fee18b829d253d4fe647388f70c36217c8b053f790be0aec21153f580a223c27abc8e30b163e3298dc4d70996451a7ebc8f9114e3f5a85acf4b1eaa4e1c545531585ba256417251a591e646944ae91ca9bc737a46f18f94a1ab3b0c75a5039a2a244c44c590389f7b23d47de895b21a9480e47b920319da49548109314a3ff480c8ff90b518aa319c627931a9e773cec58988e911ce2bfc9a48f5716362cba908d203262942ee90190baa49347fc9244edda4063b72800d1ff2001489679d9224a17f4c8c85f4f09a6463c229cccf3b273248445cc4f4fa6463d3a91ad32324693ba679d8ee8a7e73cec7ab50c3a7323cec86152279e76489a7accf3b27323d62907cf3b2732483a90dd39926463cec90d50bda7323cec99190bd18c148769cc8f3b24394fc69cc8f3b24222e4a7a2cf3b27323d127a6cf3b27323d327aacf3b27323d527a5cf3b27323d2a7b0d0b52646480c8ff8f60a4173cec9cc920b16d948ae914922aa4af480c92b5015a4064052911d20324453cd69018f34a49b42d4926524ba16a492a71fd1ff1c7d3cde8ff8cb11e6d4fbe85a8cd4a7db42d466b53eb8b1a164475853e9a24e367c8be53e782ca45c29f2d0f527c72d2c5aa53e18d9e1b3475a53df9fe22004478829f06c94f761e68fc6a7b723ac33793d98d8e3be29ebc7750eee3ac29eac43f02c23c0a9e9c8a726bf224c9af53cfa79e41ce6ff8eb2a39b239c8e6898d20e54f46222841ea6f31fcc9bc53cf86fa0e0c48153cd860600d41724fa39f4623aa9e5c2bf058a3aba86ac8f507624352869d0d311e94f2655185eb15413bae52f8a611dd6162c471535791e631bc8089356a78f23b4254816522e94f1647a84d31e294f0e477868911de40d439189930df14f0640792b322d14efe26984d720994ef693c939d1d614eee477824d227d40868238cf8a11b224c846902127731d2c75a53b791ce144c38a9160a76b4e6479d8b131e894ece21a842112d2108a9d8d277076a46229d7c2ff0602240a9d6c43508494eae0b290dca75319d433e88ed03a23eae1268faaa74f23c48828c529f7b23d41d88fbca74b441462753a39d9a48847fa9394a743473c4ca90f09def1c8c3438ef6a73f19dc47550c591ea0b0c1da8fd19fa23f0a9c9c70b11d54e7647b88930e92413a914cf3b24524e74588939b272643129cecee921894e6e9a48afca16b33449028cd29e772b1447b9209158d4e669cc8f3b240e42d29ccc8e7216a00f479d5397a6da238a9cacd551ec94e4e7ab9226a72316742b6913aa71f10f42155335846e4cd48a7538d808200b48c6501b91e20a7c80d538b9fe220041b75389852e0dd48f55387954604ac550538587620ea29c1c59d0b423ac2983d30711d944ce7278e5922654e0689e8e4d226d3b6676c855f23354dfe4bc91bca6fb179c2f48904a6f723942f1856722714de62af9050a6ef23942f18567227947de2b691f6a6eb23ac3628619212d4dce38d8fbaa6e3453c73c91d4a61323ac38a9308a6df0a6c8da536d87861fe4479536b806646329b4c8ef04623eea9b3c8f505964d961e690eea6c7) (ReplayFast.packedGroup 6 0x23a2875c8f511de238c2ca8e9f1d7643ac47188ef0e1a23aa875d1b921d63ecc3b78e4111e646fc7d191a112a2468a70dc7111c3650e44445093912a23aa875c8f511de165447891ab20ae3f7c7f891bb11d23bcc87990eb207e23b4027903511c93a7e74f889511d53a7e47a88ef11c6165474f91bb1de6514c75d90931c1623bc75f920911c63a7c97b92b29c173acc0a788eb11ce379470550eb91ea16547ef91ab1fe243aaa08c8f324ee0a148cf509391ea23bc2ca8e9f23763bcc8dc8dc51d763b144269093052623c2849d0931c8a3ecca08888906de47ac7518ff111ca3c7c82650938b2a424c3be836f23d6513c1b450939112514445290b306de47aca274f1f8e424ba2a27ced31fe22394a12d06d22694ab69569453901e23daa1ac5ab0b523ac2a18d143125e4512a2cc8ef0b56516a871c70b229d4ab6a178ebb099223d426588ef118e11ac23992ad282a168c47288f121c611cc23584c911ea50bc26588ef1d764ab4a0a85a311ca16ac2d48eb108e2118ca2c88f128624724a1a9057084a4d54a2988f6a1c7518404a88ed26aa5142a1ad0e7087a229442254318eaa3c1c8f5545991ea16ac75d85a91d62165447192eb267a1d2447b52ada85e3aec26488f5099623bc463846308e211ac23a8473255a3ecca2c88e328624bac47894351b8a3a7c475867d1ff23bcc474844521c6437402780471bb22394759903521663b4c9828eb11d0e45bc149938aa8633aec26488f5255a3ecc26588ef118e11c423a9431284a515447b889511d550964739425289d50c6477943111ee22544755431a8621a2478f5431a34e222495188e8a86b469c70d91a711ea23bca1a94310e1a23aaa18d4311dbe3aec7d990d911d220fc8798f0711da47ac3aa90931d6150d63448f1ea12715c489d90931f46468a78fcf1f11d951861b5895306d151669aa945928c24baca27945511cd51869aa92ad1d76132447a8fb3099623bc463847108ea23bca2888ed21e623a2875d05728bd513e0a891c6a8b33aec26488f5255a3ecca1784cb11de231c231847108ea11cc99e94591d76132447a92ad1f66132c47788c7289e43ac9aa84c911ea4ab4a1784cb11de231c231846b08e65184a1a88eaa89f239c21a944f24ee47d49715459a8b223aa99ec8f3233e24948d1543591de19f430e870b1d7623d47d9914f0aae3ac4a1a91ab0f2a4cf48e454359d0e5152875d3551d76132447a92ad1f6650bc26588ef118e118c238847508e63fc48b7904d20ae49dc875946125c6239ca1a88eb0cfa1c2c30e9444a86b51644755445a29e1e54a2a5459a8b2469a875c4c911ea132c47788c71d764ab47d9935508e211d497590eb28a223b4a2290f311d143ae26488f5099623bc4638ebb255a3ecc975904d24ee45bc82b935528aa239c01c84351bfa3acc8859423238d51160a7945511cd4cf63aa933ca55b50949565355a6aa23daa12d42511d540ce47792cd20654ab6a1784c911ea132c47788c708c611c4235847508e623ac33e945b11ce4ab438688e3288a05448e3843525d600e4a30876f289e43ac478544591ea511447752ad91ea23a495691b91c9223d43b79435235605447919426a55b4ab40a89427238e3e8c97591a2a55b50d48d390f30efa21c476f92ad11da20fc81a88f11e0e23941ec836ea89f46ac82b944f11e1518647983c1233d3c8e3ca91c6a8b738a4712945b11dd51168d38edf286a1df443892ad107e3c1c8f5836911ca3b4c47490f311da43c639190f0a55b05844744f1fa1e623a2a1ad1a711124a8c4745447809e3fdaa2ad45511ed42364728e15812a0daaa17c4cb11de50bc33e88eaa85f132447a84cb11de231c23a8471285e3854479876f11ee469c407945911d53ca6474943ba876517e47888e9008e11148158da71fb9512e47b8893101e515270ace15289650bc47984c911ea132c47788c708e211ac23a945f24ee1fcc4718f2911c623cc47b88931b8a23d43b788ef118e4b64779908d288e382c75994351e3e203ca2a4f2991ce00e47948dff25593ca6475843511c600e40a788f31b0635fc4778eb31e52053c759843511ee482447988931b8a50d478f880f238d3ca68dd928f2842369c6d182dd232a3c7c2b18f29288a3c8aa2fc8f7241223cc44988f50ede46ac82b88f1101e45a49658425088a23a2956ce032629511692d828a9c1737144778ddb22e2203ca285447a88e0aec47854359b4200d420d93151b4e50d2846c8f72412217c4079168a89f053c01c8f6705c53a7e38688ea9c2b38544d788f6a8bb1c342af91be9c2b512c26488f5285e132c47788c708e211ac23a8e1528ba0aec478545d899223d4a1788f30ede132c47788c708e211d4a2e945911d5385670a88e711ea23cc3b788ef118e37140a788eb11ee19f444b94571d3e51444268847289e228c8468f872526382c472508d91e623ac44b88f702a223d43b791ab2366423482b855f1d7e238c21a94449c2b38544754fa39f464ab270ac8f511e6469c3b788ef28ae4a8c474544d91ce10d4a264e0ba21223a2a2cc8ef28ae386e95188e8a8bb512c26488f5285e23cc3b784cb11de231c25b84bf08d611d4a2e8873114e228c96c88ed1de642cc8b8809506b6239439088e91c361fc43f68ff311ed386e70d88f1088a50d4a2c8deb1c163852a2ec8f511e6)) (q (ReplayFast.packedGroup 6 0x23ba9b8d3711d69540e47a94d91f6645ba89ec7230b0e44f2a80c5870e0953fe64c8c9b2202320c93954f991ce1454a7c4fdb8f6e3f6aa7ec31d065a23cca7dc76f11e953e672791cca9ef0eb48e254f58a2a46f29dcd3b911c553ce3c5904ea9e3030c86253b98ab6178c831544b91ee224c95993c12896185c9dc54ef87d60fb4a4e54ed836606ec7cc54eb91ea1df4400916ea9d3144c7c054e791de407449b913ea45b1c8c897532589a64c92918d231245a2ddc5bc8b6f16c625345b054e5899641748ee54e391ee225482754e191d6225497b4fd59faa431ca3c88f89e8f35f46c18f1105320f341b2524d91f2451c4ce914a9f573eac4774f09a9aa46e29f6c8f71fe6241444c91c6a1f7239478883d120ee43ea96ac4a525a93cde79b93eca4973cdc92550f7a1ee3c22774cee91665489e9138b34a7db4fb49265323a7da33827a7cf4f26463d1c61654df9e9e30a2a6ecf4f184d38fe6568e3ea93b0354a4e54db9dce162c47254d99dce169c47254d7a9ae23ac38d823d11c5535e473871711d5535677385a511c940fea2f903ea31f238c09292ad231d4f069e088f6a77b4ef447b52bfa57e23aa951c3cd1fe20f64a6288e4a8af1dbca2b54ab87e252aa81cd03911dd4fe621a93f8a3df23e433e91ee9b97372c95154d391ea0f3415c91c2a6bf4d7c47c53d3a7a623e29b9c70d26e553462c387210bce44b295dc4cd25754bc633e88f90cfe19bc9785293a52623baa67c67b0aae49f277fc8f91126203c43f527f858e49fa6bccd791dfd53368378492a6df0fbc9b753fb85820fac9fd52ff8efe4bfa791cf2311dd3bde77b88eca5b34b6447754cb8cf2183c31f917aa0f751e483d886b20f153267d188db00f53c967d18f24a98f4bac46e874ea433489490c54c591ea1fcc2c4904ca987135c8a453a1a74223b2a60c24f11d952fe452914aa04b23948128937228952f606891c0a977225c8a454b987d60fb475754b78cfa451aa5ac8f920ba4502a59c8f909964502a2bc8c328ad52c682e91b4a95f183c8a754ad91f21dac452935ea95723e490294a4a95323ac2af94a78e2a42c2a52c8a51f25411647a9189208a3eec2cc80c511c54c9e9938cdea94732ac71f54a1809a4632a4fc8e30062463aa4ec0d71d5d526e309917aa933212c3a9883ea92f23e42669078a8e723aca39914ea66b23ac38b861b28e64cd2a4ac3d507513b9606480cd1d5d3b9e7738ee511c5524e4729115123e4092924d24924954fd69fa88e8a9231fcc826500199324fbe9f78ca92001523e3889484a0832c948208b26a91b04bc2f588e4a2f345e4476548b91c63e344bb9062a9131c8c38250218d0e1a147584e7f9cfe3ad26c6cd8d1b162a8c5509333025e238c9e488e4a4ab23dc66d8cdd19da495492b8ecd272a3fd491090211e69521e39188e4a90b431c4cd91b8a64f4fb464693271c7d520e6228311188d5206623830d188951fe3b9831911e551f647791bb1de61c8c47488e5009e4512a3dc04f11d1477e47c914112ca477a875d0eb11d151e626884cf11de231c47a54778fe61faa8c1c8e7230624748be50b5a16a16645308f4b151a2a2c9e480b514ea3d5285ac8e314ee3b9c53090b4a8eb23941279114a1b7163c2a9867321b551ce4ca9088a8e3380c759546f91da2d848818b6b170151b64718a7721694c669f69318a35b23d48d6898522dd4de644b9378a8d74de4479546991ee22548af5467a0863efc48154658ef61dfc75850db8efe15c489d50d9a1b2436a9b7c32305060adc9b7546391ee22549e0542780620b7a87acb8721ea2d845b54f23a27e24c47dc544591e23bbc4a9902aa3eb2294834544f819a463282cceaf20be463294ac5131dd950ce47a876f1b8b1fcc8d54e1ba4ee4c526f2c0c9285d4b2e5c7821f1719505e5bb93e116f13c7e473823123014826171895105c143ce20a8f949c17070c0e28902a85f02448cb52ad816202cc757545391ee514c956942f099223d426588ef118e118c238846b08ea11cc70590f2a21737f48854e0ba6aa23d447789af1c16514447689af24124d5475d88f511de23c415d8f1f11e223b44d7935511ea23bca0d877d114a222433e88ea9e3f23942d18f1f10f61dbc479933d11d20f049759417209e4b2c475914f1bca1c3ca1c88e69e3f26bc47488f111ca23bc47a85a30576111478f88f1088a239470d94611da623bc47a85a3057648246e2935511d619f43859433252a4bdc7b390dd1e06109482c817f27ea217c97291349e3f239c0a7843500723d9c82990591c81442e8858eb29c1748249aa8ebb11de21ec3b7941511e64cf41e0828525d6505c82792cb11d6453c6f288e7029e00e47599421035623a2a1cc03925b9390693b904ca0b323c47f8905920560a4c0238eb29c3723bc9aa88a5111219f44755411993a33e46558ceb1c7e469e9f68cdea1e711cc231942f28a64ab426488f5099623bc463847508e223a49aa90f3234e23b40ac8689135e51443b788f3267a0f0414294171d663afc47592b32822441aa0dc09528c15046385870f289943ae2228f02a8a74ab4a1784c911ea132c47788c708c611c4235847508e6514c33e88eaa12725448d04e9f8ab63ad2a29c8f711ea23bc471859528a63aec74f91a7212643ac93b87f3282246847d1941b1d66386c47384352506) (q (ReplayFast.packedGroup 6 0x583e64a837f192d583642888531209582ea1f88e8ac1319cc8fb546b8e9251aa90dd01118d94ed67b7909ca44348847fa4eeb8ece2004a6255ebabd623d291ec32926cd40de47a83d120cd5496a92903724794e5681b93949e0b549481b8f04a4ab40dc92a5203a06e480a8ffd525206e47faae4d5c91dd64ed2908d03724214836a92920ca7333bacae49398a47f549491f5003aa4a400a861ceeb21853d6677595c91eb1483e77595c9241d549ea9295c91dd6549c90d521d9dd648729f8ceeb2b924fc27a2ceeb2b923d127a6ceeb1e993d2e7758f4a9ec340dca928f60a0535724814520bab923bac905522bab9248aa914d5c924522d245af4ecda06e3b327fad0371fe9581ea928c64ac0b57245a35603ab922d12b00d52518cd463601f918cabff23e48ed8949228157f62c3906d0b7d57ee74b8fc8abf33f8449c91c4abef0f540688fc6a6231b1498855f58b2a46aa938c03324e157ce0449144abe34db416f55ef8066559aaf6d1211f8d57ae1e88ffeabd30ed497150bdab9254947758c3121794e8e81b922327453b1e7638902abcf3e6447955e3912a23aaae7d5cf2bc5579630994e2abc7087c868843f11d15786a7690dcabbf5724775921d20524e6c7a255dda4263d767ae90f6abb723e444a94b6abb3376c95455d7a29226c4a944da59b823694a3855d587ae3b42ae9cda30349574647681652551573e1f683eb20bd52ee47c876f297540de81b8d3d115e34fa81bd03711d943d65b890f49cf720e441b8f92a88f511c47854eda56a53b476b4e819d0239eaae6c6c9041623b299cc51326713f268a78fc923a9572e47987670fe646caae4cb3b273e2cf2ae3c43508414f964768b6316de4f92ae2c8f501860ed47f055c3988a0c146234eeda25a16c477655a391ea0ed4ad155c1806e0c0c90455bf806e414aadec3d111c956ee8d38ceaab7338e471a92b311ed509e1e09426ab6f23dc425915e9ebf3d7c85f55b5a40e00f4473526d81260c6c93655b39c8646fa6f0cdd71bc24aa2ad8c8f710965152ad7c36d125a0dba773c8ef09a63b9aad6cb77040e2de28e0c8f52386256c8e055aba73e267c47784d72a7556a647784d32a75569e5518aa10bee17d448255a591ea0f5405b8fc2ab4723d41ea80b72385568621b8422ab3f23c41ec804f2b3547267589465239156762529108ab3723c422282bb22b1544e478844505964562773c8ef01a24d72a36ceeb11ca2a2c9e48f4c9eab3bac7aa946c9dd7297c5308eeb1dce2392aa0cb5716d655029cfd39f2a2623ba804c4a5201154ce04a9532ab33537461e55979d5e024c1b255958cf219ec758559391ea1324a835591899656327aacf551e964f24546558fa93a0f34aa7558d886a108aac5c8f5238a24f48e155899082268c42150d587021f0486a5587853e12a4a0351ed86f2022c8f65087988a421c6235585812a4dc2ac1d0f717022e5aac0c3171d5d55fe6ee8eb2aa133734859537186ca25741b35579aaf2454a9bcd37911e5441e88393709ec7472c6de919ea1ef549c87b4f05aa4e48c45b88f05170a48d45cd923b1ec6400ca6e9241187a4924629924f18ce542490850bfaa4e42faabed5271ec548cea939232aaf7549c78250bdaa4e42f27b0d5271ec155e64cc914aaaef222c9be557591e63acc7cc8285233555ce30c906caae312a40468368a1ab4354759556faade4f8436292a8aadf3ad49f086c7255155b614791b49ba3374c6e8917caad71f7406c8fe0a95f23ac2af94aeaad323bc1268fb8aacf033c024918ca6a7467c8d0828526a55596246848f2a1d3b3e2478eceaac723bc265953aaac30c743b988f2aabf0fa4212555d9d323a0475a555b83de07b478155599b5636b4859555782ca1022aaacdab1b5e0d92aa9c36f1b6e0d92aa8c4a109564552aa7c3ad062a0ea298cc8f9112e1dac8ab523d984630fcaa6923718ce48f463d9241191a492464e924f29464c64908554d987e4e9a7cec8f90ede3e72aa5c8f911861df48a951018b0e1c34382539598ee323c9239249249e495c76693951fea488479a8cf919d6469ca518c9d21824404641533f970a43d4881933eaa9322544755547a7c223aaa9dc8ef277624c49ae553daa7a26bca9d5545964a19ac5935543a66e23aaaa0cb831696484aa9fc437229939fe72a8e7f22c554f63c98791229954ee3c98791209d54e641d89af107954de47585570d06453a7c1c7090e26241274fce9f11e53756476824f22ee37548594e9f9d3e3e0aa9ad4a911c554ce12790b2a02f206480b553191865142777c8f122b62484777552f8d021a0c758552d91e211240279158a4c349843a8552b8c4a45eaa94c8f929fa454a9dcc8e3277225dc963500f8bf217fc80753358462239c44e9334aa4f2e94a6b8ba2a44f489c5898b1aaa4b317462d94fd063a23e483888f2aa4723ac44a914ea66349e49985521a29a547e4d7904eaa3b17b42f98eb4aa37161c4725519a0de117c8aa4e079c0e38048cd5517852246d298fc3e9263d43b647183c1007243b2a8ad2ad1af1544e33f88eaaa23166c2cf8eb0aa1f06b40d48902aa1b134c115550b91ca0f446cc54af91d6225c38a8681295d542663d8cf9191a33ac64e94a3234d541e47a8315079a53daa82c83919cd53de47a82b929ed371647a831928fe37144794fcf9f9e) (ReplayFast.packedGroup 6 0x1c347a056ed84625ad2b75cf4b243d5ba62b485e0adcf30f4b72cc532c095b8e18f95f9875a57e2b2ccc8f24ea5962b4cd21119325a6467c56e18cde440291fc80f2a613d3e6478c9c9ef70754476825d1ef53a7e71b8e311d3d5a3e63b968e9fff23d41e68ffeaa2b3b9482f88e51dd6238a9a9c8f307824d4a6c0cd7f1b025452a78c8f509a653c2919d2331e9d55eeabd8f4ea46b48cc91a4f53aaf648d2766cecd1ea53d6e7668f5aac03580491f56dfac0231f2b02d60118f53ba67749604a44f489cb02557d973a55f2b01cb312c055b7645784ad11d93d869158f60a6133a5c984558f8572563ab50c59506525a82b40d68111e95b6e2ca96a0a45b48b447754e5a9ca23e294cd39f253141ae83588f4ad835b0447a5691ad2223bab2dd65b11c958f6b1e88e2a98319f4a605611ac2223d2b19d4d92c655676ace88ecabaf575c47c5009a01223e2a9ed53d11ed55ae26c956aa27b44f447252a7a40a4a9ab6cd4d7047d5b5e90283f6adab4e7c0ed56c3ad8623bab5dd6bb11e9594e4099652ac13154cb044eeb9dd623d2afcd5f911e9372e6e68dcaa7ab4f5447454d1a9a22392b69c685102618949644f27a8323c9a797d3f51e5d3cb69fa8f2c9e673c1c799521ba4364d5a85fd1a724a9420684090beaa4b2d8c9f2954117362e5cabe9524acb3327464c9658a1e3189487856ad95462a84b569332acc73234b31560dac1a33d2878c8ed0ae643c28d7d04b235e3fca88cc28d236957be16295eeac6323b447283d1012a58c488c9296ac6323941e888ed11ca097404a96312b394246ac48845115a42429f8d3f1217d5a3e64e8c892d1d598e9248c9d2cc557ce472948d2be55b465c69666ad9f19bc38256cda16636d48b850f797023d72b5cd6b92a814e669cc90f6a8bb517447156cba4ca1cbab0cc8e520da586473156c9a48232349248c9d29464c5e67388f719b6411c98b56c7a052485a835c2b920d542065a593f09cef39dc836510fa34e33746758ce919f233dc79a910e9d8f086410e90b2a65b580499694a2a15342a471f53a1906e20d49d0560fac1e3b1c840517fa2fa245c8bf4f3b9e76580ab62cf512d19581e6289606ad87161c3919690ad830ae49b256bf9de64542b5ed2ab1df245d4106820312055aee19484cd2ce95ae6b578b80a4b7496c24a5471a8e20dbab5bc8f5062a0eb48e1565d853e59727facaa302662a82887d0151dba3b348878f531fea3d92938c0cd24e15ad612a822aa45b19bca88922ca99f15b4a6756b3a57a5ac69708eb4ad175a2c47256afa2062d8ab56cec52a3950c6a1888e4ad572ddc5bc9627840e589a961d2c321155aa60c990b2ad4f2ddc5bc94170416081c87c56a596ee2de410582071ecd59560d49654ad474c8c67556a1a9aa161cade90d2ad3f56d48df4f31a7ea3cc2b3ad67511e95a760e79008aca719c4b29569b983623c4618910524195a666758e3f234d441e8838e539ca646fab44caff11ce23a458993492d113d0e477905f1e855a5e61c968ca47355ec91a9238ad2b325464b837f070a240ab49cb9b2af94f2e06b8f1127955a46337870d237551c6aa98da728e14a6e5979602a7970354a4e93cb2535565e7889596a7ff0bf49ff568fa94632648d393ef24a95a3662796069e3f00e478f568b84ba3c6a786cf0d25655a2690f9028ad0f36d46e19460aa4b537487b9524a6cb4d9447a4e0b992a325cb12838506fe382ab42c29323d5461e17e9186ad07057c884568187a2448486951998d8a4662b3fd02916ad59f60469178acf740a49095679862a59de7cc9668a1ab325464b934721a959d61e880d121a559ce8878ff4a1ab1f1486a5671989e581c63b53a5a74a581ab37d2b3108159b66d28366a3ff23c414982fd1f6148e66418b6f267e2e6cabe94dd16d62e0491c8c3d172e314c87b9601184648fc61c91feacd73b14853566986de0dac1499082accf2e5c87b566594ea238c4728a8b27923d62b31d4a3249e469c6758cf91e6a4e8ab30c0952231597e0439196acbb554c7b35351a6a2581ab2dc0cb0122450ab2cd24b1c7e4c5e92791a7262e48427e8cfd111e9595e47a80b72189486e63c8c8929fe486c64c565584724602b29c6252935594602480b324fd593e92f851ca76b4ed4757564d86520ed406183a8a8630254a18564b8e1623aab24ce3d1d61591e2b794cea41b485490656458e9620b2b21d43111c952de47c8897296d42be475889d215d4afe5bb95cd16f15306477939f0cea53047dc530991d61c5498492bf1d693f0eb1689631f85590612780d11f7158fe28993d6aa6754cc476563d8a2a17948f452d186520ed49684f7586523dd2b1dc20122f158e683691e8ac6f58dc4754dc586523712b1bc89d28e7186ca395635a73e073c8dc56338b2a16247e788e49ca7394c7c65631832a450ab17c8eb0abe3cfa7a0c55f113a3d029a8cc3111e2306c8829350ac5b4db43f98fe0ac573bc48ee56298fe646fa7e1d36d0fe63f0ab13d5cd1d6558860739620ac4b4d1c7599623992a0e0464b53a5986223c46128c39274958860729126ac3f3b0494651f78aaa47dab0ec8f71c6638dc30c93c0ab6f23dc3a595b6ac3712b4251914aac33260489c56178e925652b0acec11ecd584e7608eb4ac230c5478a55f1abe23e329eed4fd0ede4f728c6c02d2319))))) (q (q (q (ReplayFast.packedGroup 6 0x1d24ac692cd2f3d54962ae86a4a95b5d1c15d8445083d5e06149915aaf473bcc781579d84ba43a2a21c81128855e7e47b88eb2c6e186c44e855d21163a6473f55a5ab4a5e7c47c899f11c652a447b55a5af3e23e446182cb2e8e5694bce97a32f3e23e4461899f05965d1c1da978115165d64af48afd27e6489c9148f4b26b22d6c918974f1836481447c94fd1a02329c694844511ee336c44994ad208e4f4c64193e5062a3c44a78923518da0fb45c693f719ce56dc475870b2c3a186ca8e95252b9252a453b5525aa4a325ca9e941cab4b23941da95a4af4b4b3473f57a385965d1c222841eaf3b5e7c47c899f2f3a23dc47c94a911c55e862899330af3b5d1cbcf88f911860b2c9b2579f86525e7c47b979d0f9e262c46088bb2e8e1114bd0979f07e60fc41659747079a5df2bd0c8e30e224b5c9fb88f7240a422c30d88eaaf3f0b2cba38445083d5e76bce88e505965d1c7ff80cb019e4174ba8579dae8e111447b93f72e8e0ca49b388e32f3a0b2c3888fff29aa58f447b83cd238a4db49dc92051fca2274475579dae8e0ca49b388e30e2223ac978855f215e23dabcdce6922714f76475861522c639f48f257958c4a532abc9c55f215d3f9647b92b322d256dc7f25799a76e3ac2bc5d3af20ca0b9ab1cc8e30e2258e2bacc2bb2eb25e2c90297992f2623941ec804f2f164814bac88f911d61c2c33e97972f2a52dc83f88f70eee1dd49ee861b259a53ec78491e522a25a2c35488ecaf3323d4bcb88eaaf275e2c902975911d65e5c47a83cd2eb223e4475867d0e165e2c9029795296e1ddc3ba979327b95e5e47c867d11863e72bcad75911f25e2c90292eb2e8e23ac22288f70c364fdca7153dd91d653f4ba493dd238a238ca6a936d295e58fc97e5793a59a53ecba052f989a6108abc6c4a72ba95e2ebac88f92f165e3447a876f11d65e3e47c867d1f07225cba24f879f0e3e0abc6d78d2f165d6447c83cd2f1e2394bba804f012a238cb4592f929aa44ac475867d112e516c9eb9744af1f5d6447c978f0cfa23aabc8c4a92f215e3ebac978b11f25e3c320863f27ae5d1444b88eaaf230a7caab578faeb25e2c47c93252e9623aabc3c7112f0d5e36bc688ecaa031c44a80578daeb25e2cb9d88f6af171114ba3841eaf133abc0268fa0af0f4fac8dc5785837a5e0e0da8eb2af035d1c46195a4a3eb23e43b591f4ad7f5afc8a1575985765d644b688eb25d6111447b889d0c36109421b904f135e4532a9fc8f7084a10dca8fd51f2a7d5dfe0ff93aeaeb323ac97584452eb2481447b889d0c364fdc8275759a5d61114bac88eaaefb4bbc1da83a8aeb323dcbac889d0c3654826bcced31af1402e47290ad21423e547bc8eb30302402c6d890ceaef73b7c7814ecb83663b2abbcd3592eef4e6c94d577591ca013c12e9430aee7216c48257719a023cd2937c1b51f9549ae935926ea3af14548f48e5923994b5e96b904b0ab6522a8e7d1cf23ae266c476576f89324192bb6c8f70c2e21348b5576ba0de413a85fc49d1205486e63c8cdb243632249f78c9f2946492c85f5769a5664bcabb3d3f7209d3c3642388491e195d9624e95d4aec74fd40279136aec3024ca30532da62e5374996575f91da128c0b290b2aebb128caab53e791da128c9f3575b8e1656548dc50cb886a432a9acd21926b2580a77ac7231de95d6642f8428a86323941ec9430aea3111420f5669a79e59a2887cc83243643049f78e3f221d3e0e423884911ea168c82687fd10063fcc7c19750aeaf011cbaac30328894b1647185950e224b14b1e92b2aea702547a39120abdb0f54af6575190ba4572ba7c04d25495d361e683a8ae9719f43859740ae931dbca7e9364ae072d2c5aa970311d55d1e46384d511e95d168a489b3228d5d0e44e86130abe1c3434d5741a372261c8a84f09843e3c22b18c8e5224258c2b9fc70d2e7b16548dc573b91f2203c8915739970255f2b31c7890f1a325c63692412c0a598ab9bc6c721315cd67a58f55151a5b0c53b50f191da22ac87856e7a9ba5b9a996cc3d2659593eb278f309cf323dc4268e7921154ff69fe8903049604827fdcffb11d95cce409862510855cc647a971b218a0fc41f992eea97723e446194baae5f314cb00572d9ebe440c4754f5991d63d648818f5e9e3f3c7c47354fb8996134ca7d88f8a5a30b0c968560f992e0e14b0754d3876a534ab47ccdb2c0a323492292492d1d5cae5aa946ead2f23c461891052d2d3d9634491569d9b3b347b25729894a3dbc24557279de25bb2b92cf912a615a669258c89249e5a62b91c56d226d5abe7ae96af27315c863868ef8ae3f326471f56ed816a5bb2b8ec8ef293a404ab8dc2c32b8d525605b9494ae33537c61e532d98a64cb2b8bcc9b1c7d47ee0ea91faae2b08ec767571387e20fcc82e92ad012235e2b88c3f320ba50be7b7942eae1f41749da570da2425252b7bd24b2ded5c2e449923ea4d749ac4045709ac0a5b22b83c4a51c295c164769683894a074cb415703a42e5ae2b80c1d31f155bfe0ea8f8aadfb500c75954438e92510aaf4c2c32bd15bee33793110d493d26478844511d13d6e7ad8f48adf3508c8a756f79c7e4c5ab5acee52d695bd691d957d2de7400ca6e9241187a4924629932d262d5bc6a379666aa3b2a8ca8e8aa0a28325ac8a056ef857252527a0c8eb0cf2) (ReplayFast.packedGroup 6 0x3e44a95532fa65e5afa7b9d3451f295f1e1e9849f222d37de8158df722b15cf6388973caef73bccbbd55a5ab4a23dc47597c711ca3dcc47c867d2952238cad19205088a53cc21b8424a9e723dc4758f7311f219f4385941d113a186cad2880f29e5568e47b889d11f219f4bcb914729fa568aa79d4f3228d3dce47b88eb113a186c2228f730c825d6433d95950e924b04be2904eaeb33dcc47b88eb113a186c3858445215e155c96687492eb248144b69766aeb323ac38588f7215e11147b986410aae227496687490c36109421b92c1209d3dce47b84451ee625b49fb83f307e225b490297c711ca013c47b88eb113a186c38595a5209e1d24bac866f0cf256544768eb704ba41740478f85286a5edc222958caf6f45849db8e432f6d5d6647b88eb113a481430d83f307e225b4be388e5009e1c2cad29759088a42bc97b855f2f96238c21a965121ca4ab4b9382fd22a23bcc80557b791c65edcb214f8591ea3e14af64f739ee639fcbe388e5009e23dc475861b27ba19bc33d88ed04ba50c422293aca8634b049db943111c549be0ad926ea7bb23dc475889d0c361c2c97b93dd088a4eb29eece5527ba3ad43a589af229939fe2228e7f086e10927b9c445086e109273fd7c711ca013c47b88eb113a186c222904f0e9239fc337959511da09749d693b72862238a73fc8f711d6227430d8e9921161c2c22292f7275a39fabe3c8f711d6227430d870b2b4a5f1ca9b8f732e92190431f92cd27ae47baba4c8eb2b4a3dccbe388f70e1650742af88e32e965e3ca7d97489ee723ac38588f7113a186cbe39537088a3dcc320863f2f8a4ef27b9c8eb11ee1c2cbe3941d0abe238c2ae889d0c365694222974b09964fdcba492fb240a0fc41f9847b1ee6422c82f8e7f28a24a1c47657c5886e4fdc4b68424af8f23dc475889d0c361c2c22288f92f8e48144b697c50c8218fc9fb904f0e925654bd78eb0af8b23dc47c97c712da5f14ad284451f0e23e447b97c712da11149fb97c511ea1db43b388f920e25694475870b0b465b3c47684a5253223dc44e97c70c363dcc9029759209e422c3c592c5215e4224aca8eb720ba024c8bc92852d0e551c7b38e55086a43927c3d3f711d61c2c47a85a32d9e23b4252929911ee186c7b983f307e225b4902889d209e422c3a492c51f0e431c382905f2b2a4a1c75b97cb1caa41742ae80932112551c8bc56cf8e465b3abe3c8eb0e1623dcbe388112f9a190496695952f5d5f3647c95a511d65f1447a85a32f9a23b447b97c72f922e3422293ad1a0220444d791051836411c695861b0e1658d4bad90c7162630c4bab90d5088a5f248638ef311da58d49d684a5210610dc2125083aeae23b447b88eb113a39548b0914d1c861d2c3c58edb21123fc4aa3956f2f0245e40ad9082a1ab435421b8424a1ab3bcc5a58afd27e6489c5ac8b63194a23dc475889d0c36336c9db8e5522c2453453b90d51c861d2c7aa8edb23ce505c9ac85d30b8a1e543cb8b5515162a8c8448c6d16d6577caa38f612ba2339abe3c8eb11ee2274ad288f92f8a23d42d1861b088a5f1c320863f084a5f2476a843725e6413c7c387492b2a4b62be3c4452f8e10dc21257c7af8e591c475870b2b4a23e4be288f50b465f34476963511ee2274be1861b209e422c3a495951d6e3e1c86384cb049a432c7b897cb1caa057c2ae956f21113e1e424884711ea1c843938f86af8f5f1c47c564791d61c2cad288f92f8a23d42d197cd11da58d4b2388f7113a5f0c695861b169611143b689a523e2132cbad8b131862598c2af8513211257f473e93ad2399598e47a88ed2c6a47c42658b8d1906441460d922b088a29dc7aa9225244e2c6c5ac977924624f947a996932476537461e8c532c02598c21b8424acc723dc8238ca519b6413c845884f2f22339c6809662ac8f23ac47b889d2b4a23e4be288f50b46186c38584450ece2004b23904d0fda1fc4a9f97c9218e1c843938ff325e61092be6c7230cde5f2496c57c591f223dc475861b0e161114264841f240a0fc41f98f732f72238c2af90af27ee5f12be5ce551fc954fe47b953f25995f2626592faaf8f23ac38595a52e82132c97d57c58b0e23dc44e861b209e5e9c3a496390a265652be1c8f70e9656c2a80c7230d125402be0c0932ebd5e0617e9780ae171dbcb8557bfa0064902bd1d7a325b154fe3a4953eaf7b3d9c759829305f547c63b791f0af7710b418090e4af730f34194977caf6f3fc41ea8edaaf6b0ed47c29494af67314cb4756178e46585abd8c3f32ea15e6e0ad8eb29ccb543c86e57ada51a0692bcfcf0b207d585e34392d8a95b4bbc7f055a58576569447a94ad11ee48144c588c1117623ac385889d2c2e1114ad288f52e8e230c47c94ad11d623dcac6861b1ee65e7c902898b2eb25eb49fb88f711d6227430d870b2116413c3a48e6511d61c2c37597af259939968b08e7f25ee157436f9595211238f4732979aac2f238c3f9855f28ba4b5c85785132c2e5152bd7c557215d5eb647688f9094a0fcc1f88445009e0974b2892ad07b20254bb2905d1ede04840ea91fb20f2049c094917901d603b470b906505bd5eae9a695451d695ea6385861b22c55e9e47b8617109a422abcfc2bb11ee5d1c22293f72f3d54f612f9764af3f52b447b92052e8e1114475870b0c362274b1b904f0aae)) (q (ReplayFast.packedGroup 6 0x472a770cc97268e3b82c12c8f5098a0f4c8e253c18c2e4f02c11c7a50f4e44d2c10c8e520da3ad42b49134b03f19f444a9154b03b0b2c478581b808e3e52c0bc8f509a6605ac0cc8e507aa013c7855817859657daa8bc2812a2d60560d481b91df9482621a9208b02743ac478581191d21114126979aa2e7092c0969172af3740bc86e80472f35603e86e8d9b1e05431e8638997225d60362ac92b2a38753542ca91c2b0173b7c7814de580e6379278fc8e7086a3c7ac04c8f70c36225474c5807ab4a23c2c02c8ef118619f4a2c975aa94f466c7d194a711d5600e33e9801912a455a9dec89327795dbe24f976eafff23ac837845d21121b3c8bb57fd91de3bc47729320aff70fcc86857f991d619f4475861b0e165382a58d4b11d5d47ee03991fa9ecb23e44538f64afef3e8ca0e57f591865d1ca8357f391ca0f648a257f191e60f0401a9574afdf186c44a9168afdb23c41e68f0eafd75d1c477504f857623c2a4fcc8f248e492492792571d9a488479a8e6799f233ac8d394a3202232726fcc8f3062e0a0c8cd4d7d9b0635f47b784a506c946d642f88f6a87710dc2104e23a0de2254aff55f7abee23d2a9bcff107a246a2af0cdd51d6547e69cf81cf1f255f9647c8675114e3e4abacc8e502520f2c88a57d5afaa239c265975911e65f9440788f6aeb323bc474975911e1463e9059666a0731c2ca244ea199364fbabf2d7e52faa239c47b861b11d55f96bea88e7099623bcbf28fa32726507447b57e5afca238c75088e52faa239c26588ef28f2132481c847308c611ac25b84bf231e19f4475518f91e223bc4749759212623dc388844511ea168c9e188ed25b24aac8c791f91fbe3fc4400967702b657828c7c8f1057623a42229756afcb23c4474844512da5f5447384cb11de5d64239846307820aec8e592eb2fca23aa962c15b21ba37749544ea1afaa239c2358475099623bc750886910e63fcc96288a711d2514e476809522f13fce7d19393229d4b1623a92c511c63a847f9887310d20f04bea88e708e6118c26588ef099223d425f896d28f223ac38590972b9a1b24a2988ed1efe081c1068203231e54dc711835128763af48da92cd1bf2399c8dc543b91c60f049568eaf28763694a4f4e2391c60a0c14292ad1d663de4711543b9efe238c1e092ad1d5e527c01881291ef2419414282e89d4323dc81c84cb11de51e447594418cfa51028c7c8e30782472c141918e9ccf399c75952c5899623bc962867d11d54b1626588ef2faa239c388847308c64b1475084c911ea132cbea88e711de1c447fc8ef328f24b1481c847308c650ec8fc88f69d4323dc7508fa321613a861bc9092a3f31fdc3f7927711d642c48fc8fa31112425c8e58ea31d423a0c975890510b6413aa1dc8e911ea16547ef91ab1fe223c482b943aa31f47ec8d091cb1d5e37fc759802d231d5fa6475843729c623dc97590b11f46472abf3d03311c55f96a71843708495126a2488eaa58b23bc96288f0af9f5f3c4755039a07223a2bf1d2eb234940e626588ef2faa239c26488f50f0a1e1c966886d10f621e4235847528f223aca2c870b2e963ecc81c88e50c1e532c84b8edf0d4e442281ecda7207956fe21a8d851b0e56fabf0c37505264e2a856c8e9087e4e2485697df91d24a34759815d23155f7630d94e2afb737447cc50d59b764352becd29126a55eb60ad97acafa7069cbe957d7888a0aec9d6537991e61dbc9bc57d591e20aec47888e9088a25b49d657d382b64372be8c89524f22222be7c67d0e1642c27f9c0911b0154fe0489196ad3f472c16f8fa32d3d39f6a0c861b22f957f6779928eacc72254a15c77d28553e1647484451f0947c621f93aca81b2394476809504ba402ca064e81a5ee3a0475a54f3a9e623e27b8c8c311f251e446195feaf3b23a4222804f2f3942761f8909ca32b238c03b83bd026a4652b23d4d7046246fa8c8c8e3078246427cdc8ef20be3e6a6decdbd1b620daa7b0cdc11b660daa7d2ceaf1f4a5282732ce6511d1424e4799093234543564798dc321264352bbcd22511d22c4c58d9778a67f2d549f28b71267d3e6e47782311f35479e6c58d8501163e641b550259b6e40946e08db9234536de6d88db7234551ce475871528e5420e471855f0fe63e3286acdc31b76468abe4d4d7273e08448dc57cd86f2022c09191e0a50b3f1c87794db11c5530e26594c2a58b5d6447456b991ce238c01c919125b9482e7aa922516364a6c5ab920b2d7223aa838c3ed07d64bbab2ad65511cd3e1e67c93a39e6a4e8abd7c4d5099241fa9dec8f911861dbc8a351ef87625252ba4c67b227545364198ce6a86310fc1f49110ac1f583c64a53dd8876108ab57d20f2d5d39fe5b193f0ac1b5834679517fa2fe239aaf6c8e5151a4e1c90e53a3a4464e8c91097471eb55e0e2b2913aa72f0ee49cb5659ac0a490cb2c535b964a2c9c474935b2f05402e476815b2211503e47c8689281d5c9e45396dd11da025483b5289862a4a22aa5c8f9114a552abe5cf99267952b6a5688f4af6f374c6ee91749f0b06ac023902eaecf23bca4e933b2ad15f163b788f507a247029c7c435271d569615d95a4ae4b225cb92575985765692b67c5a32d9d53ce2518fa8ab474b34ba556bf91f2224cb5f50cd91da059486651b18cd646c2b5fd279228d5a1eb439176aa57) (ReplayFast.packedGroup 6 0x3d149cc55f1abe2238a7a2cf45241554ae713952aa31f3d148c75787af0e23bab26c4cd2c994e4e9c997f6afdf5fbc47b5727914a5c9abe9d7d311d15f16a7e97c4af231124bc85781af0223c2ba5d74b11dd5eee15d97baa4df49bc474573dae7a23ba77acef511c95cfeb9f88eea1970aec8655757aeae23c2b8ac3c52e295bfeb7f88f8ae035c0447c56e18e465b8274fce391d3d5456a4e9514a963439c4304ffd91f23ff48ee53cb91f245544d59146a18f431c4775007a00e23e28fdc32523f55f3603b97cca13b0cbc84e4f09ae8e3c22ba0d74111dd3b867708c94a97f52fc47c56e391ea132416196e2a96b36246c2935aa83b363c6c5935aa7233bcc39190b2a0a31e1c9825661acc22392a16c25d285a4aaa8a5c4a70936543a81cc60f2071542e47280952a155e0e2a79782abf7394cafd5745ae8a1f348a587d511ee41441cd839711ee4e44a0e80d501ae52d49e597451b063af406180d111ca452ca6c905729623c1c47187cd291617942f188f725664174ad9906f091652ccb6e880f290956ce3e688f72b6650ea9c8d3cb283a030c47180d111ca1f348a594d9291617942f192b301aa035ca5a905d2e8a3af41cb87d50736415c9cf81cf11d656cc20f88ed0e2a439c9c89473237e41bc72191e31d625b74b995485908a439c20f543b91c64174a39940b11d94f2ea0e80d501ae52d482e97451b061f348a587d511ee4f2c828d2eb050623cc828889d11d552d6a0e80c32e8a452ca6c88f70f9a3af4ad988f8ae8b23dcba2906f283a035406188e32296035c1cb839b296a5074ba2906f0186238c06888e50f9a452ca6c948b0bc6179440792b328aa3a1cad954b591f24174a05947311d95d16ba288e8a2bb2174447915cab67238c47595270e2a56caba2d41d0186238c06888e50f9a452ca6c948b0bca178c1cd80d511ee4acc06b83972e8a4e7ca5a880f11e211149fb97ef11d55d16a0e80d501a223943e6914b29b2030ca4588e301ae0e5c1cd974520ba3bc4a5990572876178c2f288f7101e4accbf788eaae8b23e43ed87d52e8a23ac44a88f6ae8b5d1447c541d8fb65364477941d290a46e438588eaacb35d1447c5485a90a23e4477867d11d5408640794beadef336cb7b575b888a5632a0ec8ef1326521447c914b283a23daa84cdcf2a115216a4288ed11de452c3ed83970f9a0e4482b94d92eb6264c810948b2cb2394c8df92070c9e193447b9617240a4ed497292b320de45ac84592eb1d0e5a7c7b191cb233e0b9496684131b52380c82e8d93205e40f4bd1867b11d5585e47490570736107c22288f0a043415c1cd88e9018202f482e841f088a23c2badc8ef22961f34a6c975b1d22030405e905d204223aa748c8e30e22394a810d75b11de0e6c82b870b084260cc47b84370c363952badd4d90f9a452cbad93b50fb60e5c1cd88eb11de1c2c97891b8a76b0fc41f9912125de239447185e329155d6e478948511da23bc3ed839b20ae5d6c47497b12b4a111447993b50736415c47497b12eb623bc3ed9021240a0fc497788f711c64accb9e886f28a9408647484450736415c20f53b5883e0e6c47b88ef240a0fc497788e325665cf4a2a939f20de4022badc8ef22961f6c3e694d91d0e5d6c975839b20ae030405e905d11d25ec49da575b91c61c448df8e432eb623aaa42c8ef0fb65364a4288ef22961f6c3e687d50736415ca6c8e49132623a48108ebd1d0e3a44478844511ee4fdcb0b97b122424bbc47288e3291659642f18e533071585ea0788eea04323bc31f839b29b24b348108eb92c2e44ec96c88e50d62033cb8b920520ba3f4ab8bc8e9083e11144785485a90a1c2c475552791d6186ca9787152a4539debad88eea02f23dc80b861122d23a6473b5577911e55dab2cc6490c9646fa7c5cd9320b9452e8a588e8b0734acc8b552d7a5ae238a8a5d14b0736415c20f844511e1452e8a5939f11d660e45c688ef072e0e6c82b866f0d2619f44768b6316f223e46958b4b11e230c460d8d012f6248ac22295a5220a3e2c1f8922f2b1a23cc63788f719b6339c97791211ea62bf482388e314ea2394545923b27e63d549e49003244e4d64ae48b59267e55049098b132d26599c7af94dd18465a6c9d2954d18ee581464792752cb2491c64f8c95192e4d1c925838b26b64c5ca939716a29760e447788eb240a1f6c3ea914b307223bc47594d90fb648143e687d50736415c2a9855920663af474388f1088a108c47b84370c36576c8b597b125de4484bb6884b25663fac472514b91c6030405e905d2bb623da7f5d06d0a2a3faab7bcc8321824d5cb7b583991e260e4a4e914b240a23a4061839b29b223ac3e690572f62111447b88f92b1a53d497c557fa1ba603cabf54f5912a53d28a5c8e9264a23c27d8c8f11f62248c8ad583991d20e5c1cd8395072260e406188e30abe23aac1cd83911e63e8c3ed87d520ae37bc8e5919b20de23c46f8920511d20fc42229513229649348a3915b008e23b49cf8e03049a12b41bc8f992f36056cc1b583991e2415c97d54f5886e23dc47185590e2a4bcc30d92e529ea4acac1bcddd22e160d6ba288f8a2bb1c748ae5833a0ae571ac18c8ef305f4b34bad582d84fe55b2796c8e7086a00e41e0940320a5608e8369822ad9747ccb658f2cb05738e4c1058299b7636c48ba5827a5d6))) (q (q (ReplayFast.packedGroup 6 0x2c4c7748b5911ce4d2457f93f316364a6c99f969329ba34043be9011190648ac9188f5318de49dc1e091a911c629d472496c31eaa2d8caa096671846553461f923720065a5cb4757b3af6623a4473934916262bfc9f98b1b253610d4475970317025a245bb92bf2b5a3d2c7aa81df03c22a2c53a81130072442c7e557b3acce308c61f92372006306c5c68b131dd22d6447488e726922bfc9f98b1b25364cfcb4994dd1a0240446418d2911de230c61f88f12d2e4414bd950b7b07a23cc47588ef1186168c4748dad0f0e1e14ad188e7086a1df4a7e90b711ce4e7c95581e52d3e535c1b588e306f20f04a1c50b7a16e23c2b5cc08d28c1617ec2f839307360e3cc1e8dc1273e36b447b88ef118623ac44a880f22aa5b742d188e929fa1df43c387852b46239c21a88f32d724554b6e88e911d6568c47388f311de5a7c85b88f0ad735ae4a6b92ab11e242de21a88e9088a5704be996769b5b370447588ef1186617447b585fb0be23a26e3c2bb11e15f26473843511d64e7c47797c92e7e238c1e08039289a5ae4a018dc71e4e36b485b81dd2da9617e47588ef11863704c2f920511e20aec222958d11ee239caed974b1e3b1e1c3c292ccb0bf434422288f0aceb2d2c4758b6b242e2d8cb9ad7352d11479695f985aab47568c4774dc188ea11ec0e981d511d223c42229858b07b23c43b788eb11de230cbc788ef08ea11ecc1e88e8a22b4eb44734f8799d649447c3582f850a0b92aa0d77911de23acaa0982f2d115f164c991649dff1dbc77f550b89961324a3c88ef25b2168c47a4f0991d24a44c2a5123a5da23aaa7dc3191f320dc29b5c2c726d53c5e0688f16b0c31dac3b788f50eea53f43bb861b101e618426a84c929f623bc33e870b259a448c78497af2e8246e48a888ed2dba2394779950b012a0f44be29727222a0dac6e08eb323ca45d476f94cb27d60ed447158618ede23d43ba9861272e0ed447187150abe59d44728fc50a26549a8f2c20723c959d63b788f530c20ed4471855f0e2a0b0c9cb880f0eea53f43bb861b112a0f44b3a928511de46fc729867d259a617c2898f1d266239d4be18eb4b0c31dbc47a94fd058647141e688f0b0bf186c38588950cfa4bdac2ec8f9101e576aa8fd1b52a3d616e881941711da3afcad68eb2af8f094422097c6a33318548cc4f299e5223c2c2cd125083d615e05f80312941615647490dd12463f2ab25c8ef273e592cba04db39b6636fc8ba5613a69a584c9ad54898d125222c29c4c32ec960de3be98369dc3073cb95c8eb16965caa818d0311d7e3b82c28c8f507a25adac27c8eb112e157c8ea4e1f9bce385c70f8902b09b0a5c1ba8368b09755fc0ae8eb2b093563447350eda1da23e27f0d2792bb5416e82d8426abbb23ac5a595dca65b55f499655dd91da2d8488195dcb08b0c648a356bf91f21dd4b5f50eda4f222549e555c591ea0b0cae2511787ba445a8a9cfa31df1610e21d844312054f6e475855927b55986b3084cb308623d48a9984329aa598426590c4a2a75a8447158438b46165447288e32ca2598426584350b4623942ca88e32dda075c0ec905d1efe10827ffc8f505963ffaa3acd012f464c5ab30d66111ed5786b6e88a72e4e479caf0566191f21bdc407966128ea610c8a988f929fa43b447a94d5049a08acc2281cb039a239493d85871fc20ed4471566191da229c84f88eaa8eb23e48a994fd101e43b447a86ef29aa1bdc118820f0422238c4758587112a23948aa93cb2dba229c884900b11da0f4404a8dcb28ea59847b090fab08f229c8aa515391f2203c37b95db11d5611647a81cb039a49ec1e88fc6a1db23ac47b85a911f216ac7c8979711e61bbc2ca88e30462168c47286d90dee576c7d98f3f1f4643b2c21c4d311ea1bbc2d485ab0b46087437986f7308623ac47a85a911f216ac76f98451f66480447b584591f23e44aed88f6b08723e47c888e509a623d4c2188eb11ca23e47d9984511ed610e47c8f911fae610c8a95845aca62254a9996dd1f25610eb6e95329bfb10d401c8dfcb08323e4a7e831527a623cac1fc8f107b20a7ca96583dab4a432c4734e41875a3902908c8eb2a822254bf28b629ccf31dc64792472492493c7339210a7834f0475a583b9b6645e2beed7dd11ed60de45294bf1332454a926cedf21d553d6b468c77293d3fae9f78fd3a0223262b8bc8ef267654eab94c80f11ed450647c914120f135f66be8df12e5144ee47284a5012a097483b91451ec23aca807d00f2c1960e647392cd22c14f4616693d0af4710fc1f48426ad3f19f438692aaa76b12a4acb5617ab1a481ead288e6ae6723cc47185950fe61c342af95fbabf6447a8e0c2c32b1950ee262943aa75723a421f93aaab7b53542c395bd2381478eada8f80a387161cade91c2a56f129495b8fb311f150ee1e78ed0a17f125c85f54b791f24f5ca5b57ed83a60754892581db03a5fb2af3cd8b1b0a53f43b795e728c152168dd88e91de6013c781568191ea3c44b4055f5a33e4cf493b83ad2bea238aa59d2ad1dca5cfc47155b387a2553ab5ed6bd11d93ba67748b25244e4fcc57f8afd128e2c9abfbc8f1060a1d8a905c8e329b6036a795d5b51e555d0e33c9742afff1194bff578b85765e2abcdd79b11d15abeb5788eaaf6b0ae4bda57b985725ee2bc4d78911d1475e8eb88e6a733) (ReplayFast.packedGroup 6 0x603c9f3975f1b6a612a79ac037035646028becddb1bba45f2923cc3129be30f491b93a72006581464692472492493c64e94a3234e33ac67c8f35202a3d6cb398edd19ee33a466e93ef193261ac6444e719ce223a2a3dd47b249941f621e907cac170b2c811507d8596107a880c70d27b561ce75a93110ad61b0abb6c7471d6939c62248f029c9323e42518ffca93723ac33e90969ddb5654a1c543fa7ea3b7c8754ecf9b9a3c0ab29cff12ec5545624f907388963b42c17c2fd305d61b6c3688eaa2bf457c4c7916ab0d7308cc3551aba35226a48d5586db0da41cc33788ed0cfa23e433c86d50dda1b84378821f0436085ca6a821307e60fc4a4e8ee520be545447a88e511c623cc400843511d2594c93b8ecf287e45bca328eed27ea23c415d84451fba06a4a22900930a612349d7543fa0ae50fcac8565391ea41348d4946520ae50fcb29586da0e619f447c86d50dda1b843789205043e53541f983f1293a3b9482f88f511ca238c400930111d223d440088f711ce186c33c98132b2a51948b788f11d0e3e2c8b58e552565604e473861b276e23c47c5c44527ed41ce83988e3017e030c05d88f520ba3e2a839d205043e5354839981330da3e2c1f983f11dca2394a1c949b1c921dec96688e911ce563422288f09c932394a1c88f71c9239c496488e911ce564422288f09c931bd4472880122de392437293010e1a23dc75888f11d0e5db422288e8aedb108cac6843711ce186cbb6916b10964accb0c85151c9e4592a4dd8131f160fcc1f88ee511ca50e41f4986d20e61c3490288f7043e085ca6a949b302661cc3f9927707e60fc477288e510023b7c839870d043e085ca6a910107e60fc477288e51002086c10b88e920fa11144785101a20223c422288e8a203108c9fc85b1225a4fd4781549ba936440437488bb1182582c4728801260223dc21184372ca63ac4ac693f911ce145430d92b325e6458c8b5958911323a743a3937d1d6a44b49fa8f72a20323dca4d943910021c3488087210e4e23a487894652ca6111447850f18e1a23dc826916f0fde1fdc97488f1088a108cac693f925e6239c721898f113243c49695653884656349fc851311cd43c67438eb09f174814aa5507d9dbe41f47c5977ab0e7604c1f983f11dca2394a1c88011dbe61b4839870d240a087c10b94d530e60fcc1f8905f0e1a535477288e530263b7c83988f7043e085c87896530c4223a4848947f0ece383cc0588e525ea0fa490293f51b264174aac96dd3046211442592b320da46f44788515088a6122c05d0eb11e142461f4862111ee594c1f983f11dca2394878905f0e1a535497a981310023b7cc3692050436085c82686e91176230484890e73016364c7bb905cb0e761cc873882f08463c0c9fa8d931dea41744768daf1b52556422e849f093255cc374904d235261bca325573886e439c47288f7220244b445d88c12ae64bcc4c7889922d64df49758e9d2346472c77e8e211c123992c37ce4327f161ce1f983f120be1c34a6a8ee511ca4bd440083e91dbe481447b821f042e084cc3993f51b263bd482e95592dba61bc42287550ea623c47588e730dd246a44748e43088a61c2739d1372c321e9c4748e73208a1114721958d239961ce10b90eb11e161c69fc8422b0df2394400884d10964acc8369619237a1ba428894652099608e47287533045383e47b88e90c26594c76f920521ce20bc211980b21ba10dc7078d93302a45a48b5905d20de4bac6d495592346472c24f84991c123884481509191e223a447290eb27ea5d8c89696191e1a1d4c84856af96965abac36d813240a035c06a905d2a95604e839920511ee087c47a80d701aa417447c889527961ba445c88bf3026412c979842311e21114474581381aa035c82e88f901a2087c10b94d5302623dc44a92051be261b420984372c3a4bcc425961911e24fd41e69158b0db108c478844511d1604ea4e8dcd26064fd4c095303a6062392ab9c8f7113a56dcab9908aa0e70aec478507d9b5236ac6d794d51e064374c0793f51dea556483e845d1bba435484990732395602ec05949ab0d75a5c63b5869aa125272c33d6e111d959e61e69678aa335b74a8c5865aafe4aa26f9cdf31b2a3abab56d5ad2d595cce47588f30ede225cb995863ab5a43e4a0b4e7591e63e64849566b9b1a4d34b35935aadab367c17255d982b657626c8d4ed2f354396173936d21c957c68f195f09baf377c6eb9854a24f56d43299126a1cb0b8cada90e52379606e47481ab30354fa69f491271f3236447578daf1b565182a1cc55325fd5a261e688f0a73357245a592131eaa4d64b8188eb1eba4e6495f94171d8a4d6ab47c3cd238955363908f12aa830aec4748445083d577e58988e911c629d49e495deaf9310d415d95c0af835f0447657d9afb24602bd9c61b307142de11a822ab00b1e143c388ef259a6012bd1d7d52f4536b6476815f2b3960f644a88f6b0bf4bac47b92b3101e471a6e0cdc71b8223ac47788c3273e23dc44a985f2dba203c8aa585fb0be3294475983d1b8223cc47788c311d236b43c387852b46306c5c68b4b16263ba45ac88e726922bfc9f98b1b25364cfcb4994dd16aa59d43be922b24623d4c63790b72f663fc4c2f8ca5307a370469488f311d623bc46185a311d236b43c387852b465f2460d8b8d1696)) (q (ReplayFast.packedGroup 6 0x3c1cc3683cd11d2087c10b9325088a0b2cad2978d11e60c5477e95af238a61541d794ec9fd3570cc3788f511863fa47178e8a9fd3087c47b986f11d2570cb7088f11fd261b44078f8b298e23aa745ce291d16540aa63c8f70c36538cc0494c724c23cca83ac8e7035600dc83a546f91d223c4c358f99088a606aad8d05d26495b8647488e711e2087cab94e41879a0e5cad758538176417c7bf828325c53a5682e9832ab87570c47180bb017e087c47888f911d2417422290d0ab8723e447495c330de3a54c2955c391ea035c06a905d264a23c274ac8e91e0e567ac29c8e911e2111447c821f30a6035c06a839920ba107ac29c8f111d2087cc2995a52ae6239ac29d86f30a63a5464b88f12b863a4c47b884b194a42d4bbc8b4b16aa2c4c7748b5b267e23ac6188a8b11ca48a49188e412dc234ac47c88e930da320c10f821b042623ccad884a528de55f4919923b2bbe111447b906f08ba432c47393f72615577e8ef83f307e2417caef95dd29be30f462997e8ab6323dc42588f923ba41e490283f307e241bc97991c72b62506473e88e7034e4fa2c29c8eb0e1a23a4478844511ca390447c986f1e0e61b447b821f0436085ca6a98530e4619bc89e80bf0176038407480e320ba5394a0596dd25c25acc8368e631d7e4e049fa8e4b287e3b4c85091d90d9246f44798f9923c255d2c29cca5216a5de45898ee916b62d2c99f88eb0e1a23e4c36821711d223c4222985318622a2c472922924623904b708d2b1906087c10d94d511da2d8ca0584a507e60fc483c905f2bbe5c0c909957d246655244799011091a3d7499b92bf1f7e56b4a0b985b20da3afcb3b83c905765a9483290e49ebb3d74a6f8c3d246e4e9cbf451bd8fe64dd62af85bea27b23ac337870d227a1fcc44e855f223e394c7e4513d91d619bc47287230e1a23e4479913d26ea41bc83c90092dba4b8289ec8f311ca1c8c9bb870d11d223c4222985320da3ad4731913d27ea392c7698fdd21d642848de8f8105764ad49b68fa31db23f8c849836905aa117421257e999b631bc8019605248232349248c9d2946340498b4e4191f2087c18c954911e55bd68508f98adc323a410f88f9087e0fa486850f1a972364c7d0572191d619f4b904f47b0da085c7a3586fb0de43c4c368c83043e5b8447c83f307e2527482f8ca515163d2c91292272ef22d6c47295df16ae43d447c83e91a5648a49188d0119b623c4618954911e631bc808910518365c0c91a96f4aa9323a447895a52ae6239ab70c8e9043e5b84aa488e711e211148e04dd1a2fa37449545549adc2030c47180d721e2035482e88e930de239490288f7043e085c47883cd2b4a0b2ca2f88f32a925404a835549b0da23a4ad288f3062a11141e680c311c61c4447b821b042e23b477e90dd255237747cc95af052655fc475820b2a92186ca4d4efd862a0b2c4748445079a37340ad949d1be256bc1ba83791f326044023903d05f53826453909eadc361bcb7088e329aa087c47488f11fd223cc2228e0911ea230c878920511ee086c10b82bb2b1a108c47384370e223bf472088eb0cfa576c30d92a708f25fa277ec8e311ce230c47488f70f0e1e149668efd1d62604c4754efd91ce1c44474844511ca23dc34790190c221c1476f943f1dfa1c9c86e912d0cda55dc80b56e1b0de2a2c7a596e121e2087c47488f11fd25de4912922716b64f9422288f5194a48a49188b131a020aecac6842311ce2bf490f88f1220a23cc05f80bb20ba61b4ae7901118de30c46418cdb11ee087c60d92352476400c9209249242240a4aa297689b3f0234af34fe9888a0aecb0b56e191ea230cc3790f1240a23dc45386892dc202fc05d905d2a924552b70c8e5114e23a4478844511ea230c90288e311d6427ca2096e10f0e1e1496688e72ac30aecac84e0991ea230c47b90f1240a5b74237981f11d555ce22282bb2b195406461940f2da654043208fb2b0df43c490288f701a2033406488f520ba23e4461986f2dba607c47550e785765632767c8e911e20f640278ecf22b161be878986f21ce535406880b511c60334064905d11f223d4461957311e6481447b821b1c1237c47728dcd2a66229c84f88eab0df43c410b821b11ee0334064905d297261bc7728df129aa034405a88e3019a43c4064905d11f223d4461957311e652e4902986d11ee086c10b88eb0cfa2254bf295db0e1a23b4a999561012a3b7c8f58dd522ee3fa47cc884b1d7e551c95985591df13b3e7678df29c1323a4c368217222e03247048f031f2a42846e68df31dca4ad46fa91eaa56b0ddc1ba837306f24ad4a76903d1f3241941df8d9f05c13826085810d26e161be47c8dcd2a66229ca9c947b11e155ce47a876f2921612690290e707fa2112c11d2051dbe100c41f4e0f91ea558418c8e0eb0173b4c046913d11d9439614290e49c1f53144794dbd91e63e647598dbd2125424647b920508de607c47551879f320a148c3512d91ca44b489a8ed3272161a645395329e8f3d1cc3450f191d2087c478844521a15536383954ca6fb23e4a0589651ff93a76b6e84a522a961ae0ad81a730a94cb6476808d216623acb6e84a5303d484647b880f1a524844996584b8e2223acaca861b0aa6453aa25d2c728955da640788eb2ff22254bb4586d91d261b410f90d1088a23c26dac8ed02ca) (q (ReplayFast.packedGroup 6 0x4e9e6378c3129be48dc61e9003274e336cb8451d7843e475cab988e6a3af475c69588f92aaa336cc368c83043e441468090b50576489c77493f316225d6c57e50b5aae60fc41f995a524522bf4a4e905f1dca23cc63788f5194a238c53a88e51516404485a93c92ef257246188b5b16ae5c0c91890f52afa48cc91d8c1b2de55766aec88ec9fd312947f4576588965d927f4c3192ced36bec3588e8a3af475c22288e8ab5f0a646fa95aeae1323cc63790112e113cd679a88e6a3af475c06a88f51b5e087c06488e511d2229c4618eb9240a23dca6a88eb28821e147f44dafabc6475c06a88f51b5e36ac47b986d0436085c47688e9258a37cc6c28d89301e011cbcd903d057651126f9cff11be611bcb4394129be723b446192051fe223ac33e97971f6237ca962c8e9258a23b26f9d67711e5475e8eb8df32bc63fc47878df11d5e364ca4e88f520560c0c82f88e326be3c1caaa88f730da086c1098217043e3d1c89f88a7249a5c2ca9c88f32bae4b7cac682d705aa239cb7a94a69e8f37c47578eb7240a23dc476903f1e8e5a1caf396dd1d3a3fb480355e791da0234af3985d11d55a1e476808d08de11e4b434f47912a23aa8ebd35f1e1e0a4c90288f70436084c10b821f1b9a475c1f98f47227e611a8ebc8f7112a23aac34d6dd30d13d1e9969864a6bf3c3c6f892052bc63fc410f88c311ea035ca4e82cb20ba3aec9af96dd114e3d1c1b091c5272e087c46188f50596568406888e501861b6c37a94d52fea56348eb88f2a6bf087c46188f50596568406888e50186238c37888f729aa5fd4ac688f311ce224c9af95b72f4e58fcb1c4f0f9e1e3b3c2379205277a230cb6e9090a77b5b749de88f3043e541a9dec213043e085c89f88f7277a4d7ca7e95de9e1f3b3c23796dd240a23dcaf18ff130da23b44968f0f11ea4d8c76783531e1e23d406880c32bc63fc410f94d51e661bd436d82cb238a108c9cb8efc9e673b3cb6e920508de23dcc0f88eaa6c70db4a7e831526c6401aaefc8f52bc63fc410f82cb238a108c16b915a9dfb239477e97f511e53c3e76796dd240a11bc47b88c3303e23aa767c2171d9e481447b95e31fe261b41098217043e53544728f0f2bbe23d47998d9528e244fc3919489114e5c2ca07952911e61e1c3c2836506de4b34769946ea8e33654af188e52bbe23d478788f730da086c10b88eb240a3fc4bcb985d11e653f4bf094709b2b578c7f88d9520b951be473946f1f693cceaf18ff12bbe23d46ca920511ee1b54799986d2bc63fc4a2582132aa623ac386870b1e5a238a799c8f320ba4ef2a25cf0f11ee53f423c985d11d5577e06188e32bbe1c344754fb59f6a3b7c78455df81ae3c3caf1821f2bbe512c165821f2b41512e47b80c311c6239478795e31fe2087c15c944b26da1fcc799544ba9aa030c15c821f289658f4ac688e6a897030ca6a82b9043e512cac688e6abbf23dc479905d2a0e1f44c2e88eaa8e323b4aa988e930ca5e6c6e6818f02b651c46f982fa9e674714a7e832930ba23aa787c8c311ea0b2c787821f2c2e23a2787c21f1186541c4794efd886e10d48ebc8e311ee239c8eb944a9b2b365477e5555aaaa087c15d843d083d5556c36829f2bc63fc41ff95551e1d5796af288f6a47b48f447a52618eaa4722a81c80f2881531e5b18b6aa46f48dc6188c3c9d172d2c99f5501809e11148ac52d591e60a0473c4dff888a6162ab6c28f2ada37fc8f5521f9eaa487aa2fc0f11dc5380e2ca96909c8310d421253e3a7c63c12746c12301160482855c8e902ca42aa73ccd8f1b125f2c4795873915661ca770c8ef171e3b84b3356d191ea49ec877572b9de25cacb6854778ece51dab95d2972e555c8e58d929aaa232394a8897231d6151a61da94ac9d275a4cabe8ee11719457e8af88f69cc734ac23d8d28a92f23e418f9496aa97203caa55427858e509a8ecc073232d3ec644a880f1d39461e6c78d89230d54f6260953caec7240c4278faeac5358a44715733a40a203ca055521aa4223da89fd39f0d1244fa9d9c4d327653c5e2698f169eeb23e426492971ee95936475867d2a9e5934b9956c5ad8a31daa89cb6f170961be47c81cf1c91570e82b901e9dfb364c8ac4f0f91e20fb4a5c91251b263c3ab70c3c906e656baaebd4fd0632575aaf1d5e32dc23bf406888e32b8661bcc3694d52a263bf447880d501ae56c4474551391e20ae4476868911ee61041e688e50e4623a478384452a264fd4bb18ed306da3ec421b92f89f6323b49bb88f711ca50042f292b311d223c47838fb10606229c40791d91cc63a4ca3488eaa3b323b476186231f32476473c88f29dfb570c47b8efd112a23aa77ec8e930de3c1c77e95c311ea230cb7088ed114e1a2447b880f111223c4ae188f50f0e61bc74696e111da23a410f94d51fd223aa77ed59f11c93fa639188c30d124bb4ab988e6a247417497d55e3ab865b8447b986f043e535405f80c3016a02ec47288f12bc623d446188ed0d12229c47b880f11123a3447a88ed114e1a2446188f7101e22243c391550e4623a482e90cb2246239ab09d5452c255b86b7088f72b86203c474986f1e0e61b410d821729aa23c47f480c301a20f3447188e51dfa0e5c1cc8e411f62380c22295a52a26517c47993f51f320de40ad957f25521c8c96a95009dfb3fa447896e130de) (ReplayFast.packedGroup 6 0x5cd4a954e09918a55cab81d2312e055bcea7e94d2a6b35f5c4785787ad2655eab81d7032af5480e5ad93e4a0cf0b0c8334fc191d623dc7e097f90aa6480a9aacf4b244954ae5ad8b5721e95f9ebf38b8d1ea654ac9aa5779951a3d2cbbc552b96263ba2bf3d7e727e6489ca9597872fce4fcc913922916962d649189235267e4d6447482552de554ae5458f4b26b25c545ad923516964cfac31c8ed16c2440ca8952bfa57e52d4aa29862ade723c4aaa82bb2de538ae3378e2b0c7e183ca955787afce4fcc9139229171e3d4c9188b4b16b15f9e47882bb11d223c4bf38afd2f0e489491395731b365f5cba397791c114d56914923116962d62a0ad2272e2b48a45ad92309c1348a45ad9231246a4cfc9f28e091699515e4728a8d270e430abf3d787244a489c9148b8f1ea648c45a58b589c1323e49028e0911ed5e1e7a58a8b016a23a412a96f391e23d2c54588e9009e0f64b79903eaf8b5f144734e0b9c1606fc0e096949d3b203c74e4f6191ca022c7b09144ae5b5cb44788d9b11d146160ad9184a89323ac2af9448ae5b5f543b7972d2f0e239ca5794f111c55cb6473887b10ea1dbc47a87770eea5cb447297e723f95cb6ad188eaafcf23bc05b94d52fcd5e1e473887b0ede5e1ca7888e3295223dabc3c76f27ae239c43d88750eee1dd447792cd2f0e238c86294d528b623aa907d20f2e594ce647188eb0e2a157c97e9339229d39fe21a8422aa035404478507384c20f84839572dae5a39faa69d4d311e95c96b9288e50b0e238c2d194d52faa431287ccd8d1fea43e48535725afaa5c94b5088e2ae4b5c9447983192faa515cb7188e92ca223acb8a972511e65b8c2d485ab1f22515cbca941526aa54c2b8ac8e7086a00e4b8a9655207202446c0807308f611a4849837706e6610c8685039886a5f5481c905d1d763dfc2104ebb8b5216ac46186891d765054be888f6ad431654b5088f49da3110c7685725afaa5354b9285a911ea0b0caf55725a8ae23acbea94d52e4a23d416195eaa9ff49d4a7f57258b565c92a2bc8e928ae23d4bea94d5058657aaa2bd0390b5216ac7c89457207216ac2d48f912a7e44244768dad0b2a238c8fd96511d5d515e479945711d5442647684a522123b7c04a917904ba53542d1859511c65d642d588c32faa3af419783f1286a3f64245906f1c2e22243b7877d11e6503424783dd11ee23ac309920125921b5c473949b0406610c82d553f8b2a238c2d585a91f22168c476825d2faa0254252903929aa11ec234847d11d6515ca9f9435201a4b547bc8ded2db657927bccf7911da5edc0ad92e6a01b23b42ca88e32ca24a5a7bcc0951ef2403402197caadb710dc210553f8b2a238c2d18ebd2a7e4a5a6c4cd8f1b115a2e472804f2d1540e681c88e30b2a23d419497d52db540e681c96d12e16535445388e51eee3dbc6d688e89edf3dbca9c88e89eef229c45296dd281a23a281cd70b11ca0f6447856d1afaa5c2c47288a711da11f40e981d52da240e445388ed2e1650d475e92972a7e23a2b68c8f507a25b42a9fd65111c940e647b90390c2623aa81cc8a711da5c2c472887310d226cca6a88e904ba40e40ea83312a7e3ddc4758edf1efa1b5c8bd5039a9aa5c2c75d88e52072239cace97d5086a3dfc210559d91d254e482e503991ee3aec45388ed10e621a44d990392592184476f883111d245a4ace97d5086e11ec7bf8420aa735944472503990e607548fd83312a7e23cc7d19038ae1753542d197d5218940e681c88eaa21f5f54ba3978e9f6f3bcc12692d8ad5b4bacaf44fbd91ea0f347de57cb91e60c64be5554399064d5ab7ec8e7050a10d4b7e5161807600e48b04e499c9223e28a8d151131644c2b15d62b11f14fc67af93f12a865ab27e9cc6f11e649d47e94e5f9cbe3eda90ad20521a158de475855d2c6d4af6476866f0e464af27bad34911d1524e472808b1ec2524aa3fd47f29fa23e2a6cd4d90b2a3ee26bfc4cb083d35ee6c18d7b1afe23e482e8f74ac0f581c6189214a74b4e948875495876a5252887d69b221d493612f9764a15723a402784492155480e75a861b112a49e474c55e5a5d657928b3ceaf00663e928fbc68d23ed600e4529802af8b5f148b35141912a450292accdb19ba4954ba39202a27f0b0c264842aa1bb5554ba652e791d24b9c86e57df809e3f726c3cd8f1b16361c21f97dea91f23bc2ca948eae4b1dbcb9254bb91f25e5c4d994ba9e8f134ca04537fa6fe418a9afd1fb20b940ae22295a52ff63da447955479eb6135c76653b385864eca989c437086a23dc4738715262538ee71d95469b2748148e34f0f91d2013c875509591d61c5484a541388ee119484956878576408a724c3e91c9153ee61888f1220a48ea6c4cd89052653eabcdd3af28893e1e8d38f869b0b3d8c6e1845b22ed370e6e18dbb2335418647684a320c137ce0928045024136ae40788f69f8f0f441938fc6a2b323c414c9158ade73d5453a8f4b1d1a2a2a8acc2c922b15c0e99f9692a923524447a555daaba422ab16c6e70dd21b842af870d11f2225cb2c87750eee1dbca7e95c52c5a517499c9448b0d761ac474575b91c61654b1450b5899251e48264fa9a0f225b47d44d9baae625b4beb4d979b2e366c8c051d7843e475c474844521a1555615d91d7043e4bec4745709aeae55d28ebd1d711d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bca1a953f240a23b4b81912f0cde23aa897d47909964b6447497d711cd5c0e47a84cb28f21ab4474970328b223aab81d7d711cd481ebeb9206a46f48dc4774e619022204c85188f5101e23e426588ef286a51e49d0953f1da63ae47309703225e4364c1f88e8a1b33bcc26588ef224a436447697ed20c15c0e15d953f1cc2204440990a311ea203c47c84cb11de50d4a3c9703087a4e847698ef71de61b4c4749485009e0594203840502ba23b42b883d9204e59b4bf94ef7aa7e39844088813214623d440788f9099623bca1a9479087a481496c93ad11cd5c0e21e93a1214654fc40788f91026204490285cd2e060aec77b8e2525823984a8591149def0aec21e9205083d4e8647882bb11e2203c47c88e5214623d441a93a125821284a9f856d106e5c0c4778ef70ade39747308ed3240a23a48f888e72b4a23cc18c984d11d6059421f84a111de47c4473901f0e1651e4a168ef922ea5734abf53a191e22394b81880f2742428c83e8811102654fc9028e2591ea0aec47c94791c4a23bc9c18ed31c82239c96688e911de23ac863870b245a3bcc94c90cca743481483e90d0ae07203c902907d11f2132c86850a38586428a83ec43f11d1428e40788f909924814474843f083d438e8ed88eb20de186c87153eba7d61c44851553fa40a203ca9f88f911ea132483e88f0aa7f54fcb8193a111d55c0ea9f880f11f24814b818d7f083e132c47788ed0e462394c1f88e89aff0aec478553faa7e23bc40788f911e25c0c90282bb1afd54fea9f88f12d0e1c8c85588e4ad0f203c47c968728f2132c4088813286a54fc8b692d90cde23aa8b6c8e711e25c0c15d92051c81521ea42948723755a1e40788f92d0e23c2bd4d7a911cd54fe478953f22da23bc6eb88e72b4a23a26ebd20511e20aec8f888e8a2db203c47c88f12e06481426582bb083d54fe40788f911e60c64a9f5391a56a4f929efc249040202248bb553f91d2481440788f330de23bc47c88f1053e54fc12e88e504be4f7c4088813286a128cb81939111d2097447288f911d661bc477867b22da0aec478516d883e542c9d688e6a7234b049c88ffd207212dca3c848d22d94f7e902880f11e661bc47788f11de60a7ca9f586f91f2132cc37553f9022204ca1a88e92a7e203c47c88eb11e25c0c902975d27be375c40788f9240a5c0c4088813286a23cc25188f127223ff481c84cb096e51e425f848d215645b44724dd7a5825d247d18eb911d2059447988f92156603c6eb88e510023e64be090b524ee468470384611b695f06b809858a7bf203c47c88e9240a5c0cbae8811102650d447984a311e2561cb7088e527be3adc9c88ffd20725f04a7284b728f212fc246916ca7bf23c4ac388e51022204ca1a88e902ca54fc40788f911e623ac2519703240a4b04aca93052e92238c7d18f03301e375c9ef8fe92fc2380470383d705da447473c8e212212118420f553f901e23e447988f12e06204c40892052a7e074c0ea97ed039e23bca1a939128ca0a7c7cb8ef311d25e24bae951727bd3e5e478829f11e63e5c47481652eba375c781980f2ca63fa2a9fd53f11e648144088813101e23e4b8184a31ffa40e4478829f099623bca1a848d097e51e425b88eb22da5654a3296e1094623a40b2979122124a847db8e0d081a384c473955f205e3e141768fe8a7bf23a40b2829f301e375c7cc95711d653e5e47988f12b0e0a7cb7088e52fda128c0f181e508123e5c9ef913727ea511470888e92542107c70e8424a723203c47c88f111e64814bf68eb7252e0a6c94f553f91e242ac472516d91e20a7c47584a311d242ac0b2979122da23c414f88ef100254fc77993911b6a0d8c70282bb22b545b6b7091091de64a84a9f8e11081a3fc48b680472ced44268b898551b6a37ac886553fa26e39148635237a59a523a78cc04f1e315c0e21f88e89d57239c4768ea591d6157c44e94729d4f23bc2d190349d5322fc7548ea71d4a3aac7f795029e973d2cb018b132dd53dd690c967f1eea2bf2915d22b2e055e1e90b92b524624f94bc355e1914a5782afad5f511e5430e9aa90c2ac0b3154b0256df98aa5b7ab00cc552c01537ea6f9236abd7537c61f54dda9ba48dabe8d4dd187d55f65c1957caccf2e0cb334ee99dd22d62b57cee916b548a67749228a44f489c5ac52b5a44e2d6a90bd22724515726ae49216a42757249095219ab922d5a7aacf55243148967aa92249e973d2c90c4dd39ba64ad26dacdb511d13d167a296aeaa3f547c47b584b9c4a612aadec5952b79480e90188eea0cf419c47a5793af2623aa7a3c2cb1e8d3f1e7e388f4afbf5f7c474549585725252810d02111f1380e70188eeaa97552c47c553d889654f2c05c08b3015449ea0c91269b3f1df46cf581fb03e23e2707c3291c1d445e12c9116b0830ca4c2056bf9c5a5afab25c1cf2c95615e15e98569dff3bfc47c5837b06e23e26f2c31b1bc9514eb6e9452aaf355e447c518d819a0b1c8c64fa991f212940ea83311f5147de3bb91f69b0f361c4744ebb9de63b4c0889138a6ff4dfc47150399f5223e28c3c293230d49f62b6868724f946ae8d588f4a8871da4a214e3b9c6638eaa95ced728c14b4626492d0ae6b306cbf352038b22516abd9c8e70e165ecaabdc80f2fc9475e8eb88f0ae2b2c4c7748f3b2e2a2e34abd96932406) (ReplayFast.packedGroup 6 0x149c8648f2b0c9e523ca5984cb26d658aa737c8f323be4a446e388f92f36467c8cd8ed91cde11144784e6f8e1a3dac32a94191cde392c71e85951de64fd4781954b0e463cc429390c91e554f8647684a530513c1e41f8f072b3d552e83791d5086a23b4252815f2a9623b4252808d2b9a01c48bc8f7f08c21194215554ba51a3b14aa593e12be20b041638f7f252e024c8bb4dc791e6477c948979b1c9638f438688f7112a371cc1a8fb30c263cfc142961f30bd3cfe76c8f3e9b8f371c22288f09b8f5f546e3958ca4cb432479551df9de64fd47ee88f0af375e6c72291df1f46499447c870d11ee617479f8fb2af37477c7d1926511f223cc2ca870d2e7e5e6c948935320de0d0c8a7941911ee529c8df8e6f1f0146fe7d18ef327ea46fabcdcef327ea3f7447851dfa4ca23e48ef88f3307a5e6c0d581a725224d4caba8df911ee546472291492aea1aa4476808d2dba23e4452946111e15466b9f95cd11f23bcc9fa880f2fca5464476808d22ee4cec10d936aaf373bcc9fa8fdd11e1452647c981f22921e1c93c4e6f81e65132932cd9b11e146fe72685c31f922394762928d1b6236e487f95e31dc54d4e479929123be3a0c2ca8ef30e1a4fd48d0919f26a63e8c14291bf1f024a343f78e4d0b8639a4a468db111ca43fc77186052bc6181cb9f92651c8a3cc2aa5ce4d1f915f6e79a97daa593204c96451dfa3be23dcaa58d9b11e1477e9fa870d1de6477c72286e511ee39bcbcd896d171a320c5bc88f3202231bc5898b4b1df23ba47d197110356069c0d492912aea39d4a09906f08ba123c233848d212a34ac79d9715267e2d54b4996752b06537c80192411c260644c2196cd0e4623941e58f609c2723cc8088c6f1b36375c66d8435190630bcb8c96e5191a32749258e12ae233bccb884e13a382384a737c8f930ba3ecc7379404af374fd477988f711e61c3477c8fa32f364fd477988f325223f74478579ba342123c2469711035223c422290cb057612fcbcd5711a7ea3f744785153a2a646828efd1df2e2223e4902973f0e1a4fe447b985d303e5b744538ef327ea23b488d889511e61c3477c9405212a3e8ca0c861325063eccaba8f991d6e02346fc933b2a1251d4b2f5711a3be5cfc47b870d27ea0fcc1f88ef91f4651d49b58ef11d5e5c44824986711c951d6af18ee528e9597e9b5965f1d5d51d62e788e4a3bf4fd477991df28ea5cfc26590cb11e151d647c870d27f223dc44a880f30ba5f94c0f88ed2dba446ca02972128323e8c94188f11b3e55d2709ce1328e9477e8ef973f0e1a4fd4265940b0e1a526aa05d40b11da1c8c8ed51df91f21c34a02861b11ed476e265956723a6425c7d1906f2126476c8ef835706be086c997549baace5016a02949a9c0b34acb928d289c3b2e3caaa8b8caa4b2a347a58b4b16aa2dac47588e5273243dc7fa96a69bab073c6ea4e6d91e639b4a92573b86525f548e253eb902e23da714ce271c524faaa28c80f28a25cea708d35516262c6a83fd07f2e5a2222a63c8eb169619d45aa94c6acdf0fa4b3788f6addf0c7c1d696ee9c273294a515411991a50449d14e0d96d65be2b29cc8d24863e1e64e924929463e1aa7fd27529fe327c71f924b1f0d545e5c688e911ce4d2479d967f2cea5be27cbc32128fe23d2884d19f267a468c4718fa326da1c348df583bae4a60d27f0cfe111f136fe6df983a9b1b36349ad4e21a2f223a273cc2cb2f615f4661197d0a6eb1c349ba5101a20223aa7ffc8f509923ffa88ec8ed1ece580c9d7516fa8f245ba700c8f71022471a85bc4b9216d3fa68fd97051d5d53964618ea6a89323ac33e94489fa73d7c95f9080a4d349a47955289984a3d42934c64324d2191ab41d683251153fea7f8fd2a41b31e460d920cab030c6cac04e07ae8e45be264916ea16b10944b68422a28341bc8a05117894e445abe0c8f525de4312b76d38721864364b4997391d262e345b596ed15fa486289fc435227d375e88288f0a2db4334b00512fa25e23d2ac2c29f09520f64ac25687add659ea6bfcc9d191a5816b0290cd986230e2916d2131ebd4e0ec2b8eae9b33239404a8d98a0fb23940258f1aac07023424d820922ed3f16a6b80f70a2a3f12a9ad4d70e1640728adc8f105fe0f248ad51cf91ee186c44d885d2a4146669598eb50cca46628e8d1d12ef6473aab3c61b11ed3b9e40788f6a7a70f641948315064e0cb447c88f3088a23ac9e988ed012a3b9c47395672382443c4795567888a23bc26990e69dcf0974165804f2b4a23bc77380d109a64cec9cf8fbb024223dcab380ef2a694f4e19488f911d619d418a88f3065a4f4c47b4f559eaa580c589921eb09b1b2477c56f9969623acac1966722062d8cb3d5421a8425be272ed06f112a41e288ac499093e4ebab22ceb525665912712c80f099223e2b36c8e9088a0f3414c8d9106dd606647283d511ca23c447498191e5136466c888e89def23a40278255214141864728a8b2792487286cd29b27363d2a6c8c37906ea3642897c3cd05725ada86bd0d71fde4552b81d67b2736484aa0fc8e504ba507a6eccf1f1bb25132c1fc8f1224a60faa28c8932e5a5142a9fc8f1053e567aa1ace6111e1428e47494ed2315398615d9205087a398420f4f0f91d209547874e619cc242ac9d04e619cc24b044088813214623d440788f90996)) (q (ReplayFast.packedGroup 6 0x3e56868844511e15c1ea0f84bf096e239418c970706ee0dcca768f951f96610c0ad8131227558c6472859511da5c14b188e231d7a612c8194dc58b2a438447b91df15fa23948ff88e71de64fd4b9f945b0c7e37141ec88f09b8b371438f872525d235fc6959077240a3a6ca159465115646b478387a930925deaa15cc6f18362c4c9148a8d1e965abc9188b8d1ea6618cb4994dd200643846528cdb1a0223cc8088c832482492498b94a3193a49ac6465077aa8223c26e2d73f0c7e306c5899229151a3d2cb579231171a3d4c2ca945b194a43849b688f72dd6239468088f30632404463793f311da2d8c9c88095094a507cb4994dd20063714902907711da129430d83190e1a2254a15847b2e0e402c7cc869b1b4a3afc6ce855930be386a83bcd2b16962d545b5907728ca46b43d687a911e2567c98291c905760d749758db9207d3716aa088f0a4d723c461891052dcd35fe44a9805247d36e66dc919aa0ef336c64191e720ee49049ad92492df24c5c61194a32bd635fa74dc6b30d5e3c1a870c3e921c139467288e9b24d63cc28ffd1df11ce157c38690af11ed590e47888e507b2590c7944db7899236da8efd1df23fe37142e78e0f2e8e55cc4784e0fa8fe383c47c88972cb137168ff91df27ea371482b94bb29225d1c7a4958ca9232394a3f85951de61c3419488f12b3e52447ee83d9052643fa6e2d1ff23be3714ba388c311f20cc4a2f8f7f1e9256326e2c5951b8a23e46d59796a8bf3d24bfd51ffa7ea477c8ff945f0b9e16543f985c3223e4dd471e93b101ea03a439188ed24fe52eca62974711863dc4c198e6f20924172a62c3b51c7a531476a8f4111ed4ec62ca93b11daa5d0c47b545fa3fe16548ef87f31c9a157c779870d27ea517cbad8e3d1e62149c8648f2b0e1a5e4c47b50ffa1fe4a328ffd1ff2e8e55cc47851ff886a1c348ef855f23fe1fcc2ca93f51db6170c39185cf26ea447c4768e3d2976523482b8dfb25764a74b9f8e950c9e024c05e81d5232e4ca407992dc9bf738f4a628ed51e8223daa46c7f30b2a1fac76a8f4111ed3936726948c9b6f23941e895ef2cb64174b8d548d9c964dd276dc8e523be3bcc9fa8edb291a0f44af7965b1d2a52eaa46cedb20ae239421a870d23be157c8ff85951de64fd4a4691df1db6391c3f985951fe2413476a8f4111ed5236a4681a72c86442aa46cef327ea3f744784e9589923a52b21c08b2c8652348a2555f887e557a76dc8e523be1fcc2ca8ef327ea54dca5d8edb2bde596c264905d2e353b6e8ef87f311ca1654a9b84350e1a157c8ff93f51db636dc0d390ff20a623c26dbcef327ea3f7447850ff91ca3bcc045964321fe5236a469082a3ff00e4ada975aa3bf23cc8ef831911f2230c7cb831930ba23da8efc8f323be0eb48ff5411a49e5b94a084f7191f23ea482e8f70a3ff47fcba3957311e147fe8ef88f307820efc4a883bb23fe4a440d381ab26da16543868db711f237ec72390bf097e132cab2973f1cea44243278fa31c963e3479585c32c9d42fe386859523be4db48ff88f307760efc6db8dfb20ae23e421a83c112a2069c77993f5217e1c8c47895c12eca559285fc8f930660fc482b958d11e606a40d688f9217e23b447b81a70356064422195651cea40247d48fa330523c940e792972d7a3cf49b5809501ba482a6fdc1a9035a23e485f88f32522069c0d58ef327ea46ac8d4908d1fe2173c476836f1ec24a346fd8ed1097e543cab288f71f5e39d2768c1a9035a23e485f88f32522069c0d58ed111ee543cab28e751f5f3ebc7d1984c9b6f36dc47694cb2faa229c8f088f6a99755cc4784db79b6e11144784db78b2a477c9b688f323fe4a441dd83bf2296423472390571b6e5f546948ef327ea3e846738b1326920f04652977b11ee336c8238895101e6174bf28fb316c6532c57f8d0111e25114b5292caa11b46ac8d48ff10b9e42326dbd1ff11e6477c1dd83bf2296069c0d5936d0b2a36dc812844511e1409682b958c9b6f46ac8d48ff12cee23c2a2fc0e928bd571e90295c6a59731bc6188c1b245229d49128b1b25365abc918921f2cfe43d491a88f1220a48ec80188f31de64fd45b597392b325b94a4f8c7726a2560c87b92cb2cca174478d51ff9de64fd47ee88f0ab8323c447283d911e657048ff8e751d6636dc8128db928f9477e8ef97472ae623c2737c1d303aa119476ecf7f2b8d478647c880f303d36ce6d991e0a9ff323ca7f5673ace6340476e51dfa3be111447851dfa3be23cc7378285251a3b0414192911b8e23dcbcd8e4b1c7a3bcc38693f52ef63c0c9ea92b3296641bc8d091531b6201c46dc8ee311f210d40af8f7f084a25b473f4ee391da1c8c35488e51e623b8c78390ff24be578c40986452e7e193c32154b3a3be23cc7378285251a3b04bcd8e4b2522371c47c88f725664bac71e94b30686504c2a992c128aa3cac28e925f1e5d504e4798ef327ea3c0c21a8e4b1c7a1c347b591d50caa5734a0987231e62499429354b3a3be23cc7378285251a5e6c72592911b8e23dc77993f51c7a165438691a11f4636c46dc914f0caa184ca5988f9094a40e49349634a96723b439188e51e623b8c87f925f2bc61914321973ea82723b4252815f011a45e423081d528263dfc21553d591f2392c71e8ef327ea4f547d084a107d223b439188e51e62) (ReplayFast.packedGroup 6 0x132426988f930ba5d0444a864f0ca254847c08e890aa6568aa69d50711e143a647b8ef32c5a1c8c47693f51f42411c6738cdb162648a42e88a8b26aa2c6c86c96af24624e449e489871a02477c65388f511ce2bf4b758f6111e631bc80890e914ea48646e292331836534ca6e84c909a6400c47c8d2930ba480c8958fcd19064904924924f274633e467591a7294632749358c8ca9a7239c8ef8f6111e6541c47850e9a3be58b44c3872311da3bcc9fa88e71ec223cc47b88f521d2132426984bb098a23e4c2e9203112a44ac74e8fcd29a623c2874d1df11ea239c7b088f3062a4d9c47854d391ea0c5422294d32cda43a27b0c8f70e1a5e4aae1cb4b261e570a874d0e925dd36de6db961111e536de47a82c3218a3f0c88f53d791f24f5cbc7562dac5a239c6db97472ae623c26dbd1df11ea4fd477988e507a20b0cb1688e71b6e23e447b889530ba203c8f094fd27965b747b08f28abf357e447a5037a97247c2b16d1df11ca58b48ef88e5206e39348ef88e51de61c349fa92032d425adc8dc88f7112a43b4716984aa1db225447a82c307a24b347f090ed24f23af4b5f94fd22aa23ccb6e9851075a44848e28dcb097613147e588a729da3854476562d8e1a23e4b7188f311ee157c857503791ea0b0cb5d903709a603441d6962d11e539368ef88f505862394ba388f71c9a1c342af90ae9c9b23ccafcc3152bf15ade47a82c311ca0f44a6a858d2d6e23cc47b98611fc15a8647a82c307a21c34b7197d52e764b4447996a126da23dc2af972d112e3934a2e91b90c3639b4352864d101e55726e2cb6316d623b4b9c957d257e391e5a5967aa3bf477c72388f91b8a415c4738ef327ea23c4ad28445288a5d5c479956706321c3485090b51f320b5416b919f1db23daaae1d6f9257e560a733c8f318de399a723cdc51c8e1654ae185cb20a23bcc9fa87231f22477c47385cf0b8640ec37294f91f663e7ca1f88f0a9f3391c7c888e70e1a4fd447b889529f24c6c47884451f163dcc7e0503b8b2a230c4768f9120ae1c3481d92b711e2370422290a1288a3d9cc058e212b9a60f484a88f6ab87570c8ef88c31b8a391c473870d2c6a3a3c3c38fb31f2238ac307909b1e62499c39888f7112a607c75191f31d064252b1ad5c31186617447b509b9c9e239c966909aab8737148ef8afd151a3d2c72393f311ce4fd447b88952b8658d471591feac6b1c348ef86e529f22254473861b11ca37142ca88c32faa391c77988ed012a1294b1a90b31dbe1a6c9648e5f1d525b2aae1c59511865f54ae1905711ee598c9408ce71a023bcc5c698051afe5e1c754944116c64e44b6e96932c86230c47b96631906411c44a861b19b61fcc3e68fef11e631bcb188c1b194a3a0c8088b6b16f2560c9235643ac8623cc18c96831fbe3fc47b0903ea3ff3ecc91f5643a0ae165438696429b8b371447c88c30b2a47fc47991df11ce60d439387210b9e23dca81861b112a61748f0947f1fde46a416183ad11e2134c86e4fef91ee203c3fb87ef25d23fbc42d9168b06b371447c88c323be239c77993f511ee60d48f088a711da516c10f8f1b11e1516e8ef88e71b8a23e446188f7306a47844538ea30e1a1b94a7c96cab06b23e444a88c30b2a6014c1a4dd3a4da4e0a6e2d1ff11e6404463791df15fa4fcc47385951de61c349fa8d011b8a1c9c2e887210e46173c54588ed1e964e446e9974709925f542658e07194a46a46958b8d2e82516c7d087f70fde5e1cb49863f19ce306cb0694dd28ca336c8018c832482492492793a319f233ac8d394a3193a32344788c31220a5b9a6e9d1df11ce47fc479956706323bcc38693f511e23f7422282bb2eca3c0c8508423288a374c7b382d705aa3b647b58f629c033a24700550391ee165440798050fd6540c3fb87ef25d23fbc42d97ee9b8b477c47391ff11e6559c6e286e32e8e239418c8ef327ea23dc4788fdd088a0f6415d97651f166054211903f1fee10c416b82d5275e12347b156cb91ce23c4b658f8b1d0a5ea26e2ccdb0b2a2c4c91491df15fa2a347a596af2462239468091ff11e640446378ef327ea306c6e295371b721324bea84cb194a46ac6958b8d19065c1c7a9963130c65bc4b4994df1846400caf59605248232349248c9d2946469c92a93ef2d2e550a6dcc8e50b2a3714a9b91df23fe3bcc9fa90e11b723944bcf88f09ca323dc47387252206411c67388e50b2a54dc60d8cdb16262bf45468f4b2d5e3404479901118de3bcc9fa8b8d28b635fc69596311ca2596c16195b3019e4174aa088f09ca32c4c9148ca5235646a47288c83188e30c47824db991ca16546e2953723fe23cc18c8ef327ea23b4b828095094a507c9a08db901a2073c6ea9475019a61b48468d83227636941608283067636741724d839b0635f26dcd1df11da12942ca88e51b8a54dc47b91ff11e60c644738ef327ea5a0c8d591e711e20aec81f579faaaa0aecbcf528b85860eb4945563196962d52b41c8ed11ca0c6416183ad2d060fc4b1890d09b8b23948ff88f306323bcc9fa936d1b8a12dc25f8db907b223c26dcc8f11fba111415d94ed207e3fdc85a808b05aa36e48a24dc591ca47fc4798ef327ea37141e8965b058656cc067905d2a8223c26e2c8e51de64fd46e28f9511ca0f644784f959f2a0fcc1f8947522863c2c0488f7f207d))) (q (q (ReplayFast.packedGroup 6 0x23dc44e874928a9593686a959311e1435686a88f32c9a23e4ab088f10572391286ad64d11f243546cd88f0a1ab4354b2688f92ac2239cb1d88f72da6559c38682c309920eb418f859527ea23c4222962d1cf23e2c21190d11c9e48141f8970d26ee239495990dd288a5d5c8af91692d220b5483787d721be5824761976d1c954ddeb8688e50ab24ddc1e685e30f8e0ea4bbe8f569b4f369cb6a50d5ac9a23e4ab088f105724354ab0964d11f21324ab083ad2c9a23e418f88f105722c4c5b188ed1a56339c38693f51a0239e4ab9962d2a82111447b8cdb11ce2bf4637920507e2108cad0902f208e186c9f9970d086210b47278b1b1516436495a93e52a7a23c48828c31162648a49f982b9075a0c7cb868a8b1636436495a9231183648d491d900311ca4f24222902f1d8238e41e683a91fee5df46fb903f1c3a0bfc7b38a752c26091cb4992a11bba377c7a29081222a12347d393511b6e5a6c9068c9729fd54f695992f322d641bc975919f2a7a53b286ac8f31c8b1324b1654ffa48653fab26d64d27ea230c722867d0e1a165446192ab21a9391647688a723c223dab26d63b2ac219f43868ff911e2555415c84cd079a5932ab0d3f511ea558447c867d2c761c347fc8e450432435647c88c311e2111415d90a1288a3d9c90388ed114e478447b520791f219f446188f730ba3ec46cf4e45aac21c34b1d88f90cfa23d42ca88c30e0a3914478961791f2230cab988f711ce617431f8fb2aac35584b0b896d240e23c2b0bd56111e2111415d9616a47f3ecc44a923ea7c312944798319011a0de49f090d51b654c1eb28935ea68b23dc97b9344acc719f44619662aac323cc47a8ca51836339cb1d870d27ea23c4618844505764414ab08b8d260e55845c688f1220a0aec2228c3118de23cc47a8ca5183658ec38693f506324044a2284a505fa0bfc1808d011b36239c57e956727e6485c58996af0e1a58ec47a88f311e2558422282bb27ea51146cd8afd27e6485c47395671a020c0417f82fd094a0c646528b13205e2c6c8638e45216a46d421882d705aa393c47b97cd27b64e7c33e867b20724b04837848d25e64a8495990a12c295abe58d8c83216a46d421882d705aa393c47b8cdb2f9a4f6c9cf866f0cfa40e4695848d25425042983c8ed16c2440c3378e031ff25d1c6808d9b1a565684211921511ce2bf458988f719b6559c9f992291636411c727922f260e0c64a2282fd05ae0b54be696af2c6248e29edc8f7208e336c58988f105765114b5284a511e60c645c69105186231bc2ca8c1b19ce1c348dd8ff92e8e34ac90a8b4b1dd248c47a9923b20064cfc5aa96932b325b9473393512b062dac5b1902d27b641ec9a2d2b325e55f36479929b21b23d549ad8a8b14ea370cbe650c791e2366c47382bb088a23d42ca963b0e1a431c7ea9131118222ecad0841f0cde19e433d88f71c9e5ea49db8e4b268a481433686691e5e1d54293852b24ce49749318865236e52c4ac4556191e20aec22288f32c761c349fa84cb2aaa23dc20f95612b425fec211920507e2239cab38e4f2f2a23c422284cb057623cc2118431083e0fc4bfd955527ea093481790eb2e820c64a228d9105fa0b5c16c82d5207a466c0388fa4af2b23b433797950632511416c8fa51d7207649ed8e4b25664bcc8af8e5d0e8e5b74b58530791ce23b4bca866f11ee22ac86d92e1260e392c75a92b30e8e457aac4d5892cde212c42492e91fb65fdc7c491aeaf5b5eb47594e47acfe391ab1dd1df0cfa23e4478963b2b4a366c473563b91e20aec22291df0cfa23e433788ed273e3bcc9fa88f3094a5114bab831920720bf417f8301091a123cba090851206056c759808d2c755d0625f978ca4bf2dacb325099a1323ad2795d68d2dbd609e8af906f304d606647882cb3031391e5b18b6b1c8e55f271ed3511ccd47a61d682b92e195996ac192bf2df1570e5b195c311d936de61196049ec359fcb359218a8232c4c91496af24623d4c91d90032482492447693911f425a4c6739599208e5042706d67f1c1943a6b3f96c69c97239c96697989c9f393c7259164ac5b1114b0b4f87991a3e1a8efd1df2c5a5d1c87488f32a0e23c2874d62d2e8e43a4ab988f0a1d323dc386979311cd58b666d88f7162648a4b1685d115164d5458d90d92d5e48c4391939116c623b42e193c9130e34048ef8ca711ea3bcc9fa8fa119ce411c87493491ec22bfcb75967f16d636dc53a96651e8a55f491994df23d223cc63790031c7a13242698d29171a42046129605293e5a5c63b4e3da1d258b48ef89870b863d846db91e911e6541c47851e98e1a47a471e8e4b1e56147492f8f2e9b6f58b439190e90ba22a2c5899355163643648ef89870b8623b477993f51f423d8457f96eb11ee411c6738cdb2722340465388f50e1a36dc26484d311f234a48f08b8d2e82545cb8a88a52d263914a6f8c832c4223dc7a093d6ac4323cc637901120064904924924f274633e467591a72946327464696051836308a6dbd62d21d2477c4c385c31ec236dab02d5eb2c0936de47a95e9086a36dcb8d8def2c423724be04f6191ee23d4386861b1ec223cca6988f70c3623d438695c50992134c47c9741112a1944a9092eb2bd1571647a88f3062a1c3447b861b11ea57a416195c52b8e5cc4975974111f21944a7154d3a9a6) (ReplayFast.packedGroup 6 0x306cacc8b1316c6239c9a48c832b5a36bc12e8a8b2dd638349a88c232fa64334646921b2d363d7c5a5967aaa9f0f3415c954ea18343048668c8cafa7320c9229241191a40446368db69bb73d34b8150cda19a5b7a8c1caa30c062a82bedc8e725223cd4bed91831f32376c0fe5653a9be5fb48019652a3ab37c4757539599b630bc61197ed18724e546eb968cad33320c63b90c12d3152f61e894bcad3f02341bc9460aea72394ba9968aaa370974a8d969eaf1f0ca4196978eabe3178c2ac95f09b1f363c0ad91752c4e4752afed5fd2fa561160ff91709f2f3e5cc225385aa1e39f2a67c777299d5f6647988e700725f629ccd3991e89553633e954ca8133fccaba4e3b96f238ec5bb5399aa8a4e62c01c8f9101e600abe0d4571e2a23e447197c111ce23c41e695a5059623cca048315270a4d9ca6a980511f2230cb2c57c1aae623c2b8dd5e92e3637bcbe057ed983636dab2cc8f9112a19f4b2c545791ea3c5447c867d28ae230c7d888e327ea5fb4473870b285a23c4bba85a32976617422288f328fe367cc02902f21424e4c8eb83c1257255d2bf6d57311e1515e78a88e311da515c47888f9112a19f4bf65071a1a241c486257ed901e5f94c209366a8af23b478a88f911ea230cbbec8f9114e478278acf152efa23c4a2b93f5208e1114bf68cdb03aa074c6ff905d1cc6407c6738a77244a2d2c91381cf171a34044718c1b2e6a4414b169573254a594401888f318de239c57e8ca515160f047aa982f267e3a4c589902d29ba487c5b195c32006308c6db8e672d1a3d449f8941d257e4ccc91656c999b6320c80896c89e2b5df44718f1511ea23c422282cb1cf2107c23b83f128d15ddebbb8f549e2b23c478a94572b3623c4ab996b2ab3723c478a977d11e24384acd8c31088a4fd460d91052ae6434457e847b16263a2aacdd62d11e13a2e64188f3202231bc476910314ee48947aa92b51d16485c5b0922f2b3648cc91d900324820c64695921f1a02238cacc96e5191a3274bda8ca525a20b0c9528a8b2dee5a3461c8c23285e5cac9cc941d07e260b499957b59a563404a518f37262d50be476910316c259fc5b590f7169659eaa2bc8e328ae5dd4478545791ca515cb71942f11e5515e478844514ee489454688e328ae436495a9863242e48c4bbe8e93246623b48818b6111ca4e1c680910505765944b1695732ff65ed44798c6f15fa336c6528b4b2432572490990f729be400c8918b8d1ebe3094b028e0525de0fa4aa052ef99ce411cb318d2b1cce5a3460d8f509c0b336c4738d011906438480892412492323464e94a3262e34ac7028d7ea24707648914e49ada648fa9afc5650aa25d22acdd2b51d163a4a9fbc3191f325182bbed77d2c5a23c2a17d62d11e15aa60c896a8ac5b0aecb164f7da0ba0fcc0588f7d285d3c56ab984450576239c385861b2b42393abbed77d1e2a55cc4784f1591ce1c2c30d8e4f1f1623c2bbec8f32efa23d418f88e327ea4a9478a80bd20ba4fda9f8ca77243e238cb3d93f0aefb5df4473870b14ee489457e8f55256a411c63788f31836485c47193f511e230c4882844505765fec66d93f7240a0fa41f88ce72b364fdc47988e32cc64d7cb318d2b2efa239c385861b11e2111415d8cdb18de238cb9a8c31220a48ec80197fb1a0229dc9128afd1eaa4ad482388f30782306c9fa96b31c92339c18c84a525de511472e8ffd194a5a945a5920507e24cfc5aa8dd3171a5a4cacc96e51cce4d44ac18b6b16c619bc9a28422a6bf2394546965126be5df447388f111c659448158d2b18de5cd461891052476400c15d861b0e162bf482388ed0cde5bb4a1a9141268a4c7ab76cc6f11e2441460d8c3111c629dc9128f55256a4e1c90c90f511da440c5b096ed2b325b944799495194a336c6808ce71cce2c4cbd79350ab37320c18c94452eae5ee4652971311ca168cacd8dd32d4a2e349f1867d11864e4c75384671f6e4b1473a559b91e2111415d9445257a4acc21192f305aa41bc72e933d06b20d5cacd53e3a022340469593e2ae275944b8953f7aa8223c2b59c44511ce186c38588ed257a19bc39188ab0ae65b4c95996b31ff643449fb92051d32457c34b874725fe5924c1c577daae623c2a4ac31f292944fe21f83e9227d5826476866f0ad61b1c8e852ef91e20b2c1e6974d1af6456497757af94ee238c9c38b61273147be16591eea95b0b0ca56568791ce2bf49a696869ecb4384ab0531991f2229498c5341858657e286fc3cd21bd435e47c85e90bce435a86fc2cb200960661d892ef05965d32b7cd6c72df143568fd8f7ea1bb581c63b564d96364362ab0d63b0e1a5584b2688f30586437447c867d21aa1634c0c962d11e14356ab0964d11e6437447c88970cfa43549fa90df29aa161c2c888e51f220f449a088ed114e3d94bd791fca1bf5584b2688f321ba23e433e82c32c761c34c0c962d11e15a06af79680a1bb5584161964d11e61324b1688f0a683239412e93409f0f36dc7c34e0d96c63832993cdb7264d4dde90c939b2cfd5c365458f4b11ca4f24a3693552722391c9a488e715fa48646e25819ae8e134c8dd564da1aa5934c0c88f111f2229ca83974723c223dac0cd0d52b2623c284cd31121315936ab090d52c9a23b447c867d2c761c3447895072e8e134c8dd94d50b0e239412e98189c8b)) (q (ReplayFast.packedGroup 6 0x238c6c3962f087e5b0cba391c09b0f4b0c33e88e30e1a23dc6c390952f2623ca901c67d24063f84bea90e0a12b361c96188f7112a433447a88e507a258bc21f867d11c60c5484a90cd11ca5b8cba39340a12b23b4254816504ba025484a9389278e589c02195d3283d4d069a088f4adc7239486688f72dc65df26c3d62f087e433447a88e71b0e5d1c8e04d8791ce23dc86688f52c5e4b0c4718d87219a23d4471831523da0eb4ade4d8791e6361c2c8858d24f244fc7a094b69b0f4b0c47b8895219a23d447283d12c5e19f4471870d2376361c77982c32bde47c481b920507da0cac04880cb2aa2524c87d51ed91ca433447a831507a258bc8f688e7258623dc44a843f0cfa238c38691bb1de642b4aa89205086a4442b17d2c32c5e470c47997f511e1470eb1797472c5a23c2b17d0cd11ea0b0c4718ce7258619f46538a75244a485c3868b8d1906306cb1788f318de404418a83ad238646ec5898ef316365ddc95a92311ea6368c9e4903511da2d8c9c8969329ba400c92088f719b622548238e9d2492493cc288d012bf22a2c92f8db7191a3274a5191a719d633e49d18d292b2623c2c28c8f311da23dc44a867d1d3a23d44738f8511e157e647691bb1de623d418a90110586329c5c68c8307a25b8cafc9851012a479c69484c50976043c1b594ed2fbe50a4617815b210e50426d1d0cd11ea58bc479831511ca5b8c47b977d23c223b4b6e8da311e158be4718ce7258619f4866870d171a157cb178587206a46ec47b97cf11ee411c66d8a75244a2c4c58d97772f0e306c9c8969329ba3bcc65388e715fe4d2490f8e0d184657ac8b697d32492493c68090c11a0223dc8238ca719b629d49128b1316365ddc9c896931836239c9a48aff243e3834bc394dd184657ac8b697d32492493c5b188e32792161c641972d11ce19f444b88f711da3a7447a8f8511e15cb66368db7191a5cb454590812749430669493a319f233ac8d394a32d2e4302b17d2c311c6157c47b962f2f9e2e3496188f728a229d49128aff1eaa5e1c60d93912d26537447384352692238c476951b11ca433447a83d12f1e19f444b880f20fe5c9cb6e90470abe0b0c6738ca70e1a2c4c90f8e0d184657ac8b6972d1a5234049ca83d111da02541b583ad23ce0cfc6d08d8f1d654e5663693952f3a5d4ab17c67d101e1c34b9285912c5e52dab96c8f507a2225c471855f058619f4386972d2e765b8c9b695faa4bf489458d9777243a4ddc92f4f85862a0f347c28daf2ced4b0e86688f9258623d447c84c92c5a23c2961c8f32b2623c2adbc8f7113a56dc95992c2a19b433447856a7a3065a9a9f6d3ed1d5a4b4a866c8e30b2a433498b8b8d14ea48945898b1b2eee380c9c8969311da1294bc38b6311ee411c8668cdb1a0256944798319202231bc22288e31906368c9e4973d118651e46958b4b1b36441415d90e115fa108c673921f0862570cb0594df1516400c6ed92411fa63094b028c8d2d325a3460d8f50ae7b238c86695a511e60c6470188ed094a368c9e48b8d14ea48945898b1b2eee4e44b49978716c623dc8238cdb1a0240446378c831b36441457e921f2e7a19f469595c329be306c8018c231b6e49046468c9d24965a5c9ab8e3f234e561c92a94b5283a4fbcb3c8ca4ae7b29d45898d9b15fa487c15d910511c64334ad288f30632380c47684a51b464f24b4f8b8d244a2c6cbbb93912d265e1c5b188f7208e186c66d901118de11142ca870d19065cf48dd942d0c7e58c485a963b2e822dac8da84312cca3644a6f94612836400c76992411836308c6db8c8d193a492c828934d26b63b14bf09424a0a35a5c9ab8e3f2b0e34acbea9805101e5f7482892fb254e4bac7258e872be94c5e47c88c3300a617447b560b894a0c64222825d28365d046c855879a0223cc18c9587194a1324b0593169b471114472804f07b209748508fdd283e368cb3b4e0394ea2c4c86688f711c616547019479088a0aec6bf8d2b1a0256944798319244a2c6cbbb8b8d21a243842118431085a58c4bb28f61094a54aabb2cb13086251e44798319088a5d947b084a51b225184049955b009a41727b0c8f32022320c6378a75244a2c6cbbb92b521ea485c91896932466306ca6e90032482339c47b904719b65bc46118db7191a5a5cb4c4e0391ee433447185951afe34ac337904719b656944798319202231bc53a9225242e2c4c58d9777256a48c4222870d171a320c70196c3290e3bcc4728a8d009e0f64bef90a11b362bf490f8f61057642d42188c1b2cba43d47a98ce72d26537480192411f0e12940f7974122513e1e68095a511e640446378c831f0e23941ec804f2b4a23cc16584c92cb64bec82e80cf2ddd3e1eb788ca51f0d597615d84a12cba409a866ca75244a485c5898b1b2eee4ad4918844511c61c345c68c8311ce2bfc9a4921f2cfe43d4b499233219a23e469488c30cfa3fe4a5d8ef311e631bcc0d90111a02486c4768b631c1a36bca6f8f992006490447b8cdb208e61747d894fd2cf2367ca0d8ca5210e23945459249279242046129605191a306c64e9586a437433447c88c32efa23da866cd9b11cd5dfebbf8f66aa57091c12f81ed2a55561e66d8c832946469c92a925127de4e8c9ab8cf92d1a33ac7a88ce72102561c54550c199064302ad6caff27e63cec9c896931862) (q (ReplayFast.packedGroup 6 0x5bfc7bf901ea7a34f4447c923d11e60c64a9f923907d210fc84a92c3099212fc25b90d511ea4fec1e08fe9285a4e7ca79906f091a5b3412388f106320a7c15d96e125595b3647b88f32ace168c18c816507d2128421f870b27ce5d7cb668ed330ca4e84c0793ab1f424b1414b83751bd64fd4aba975d271644dc7d18411221a1c84393908922d23b24368885d2ee550b696188f92a7e48f44799239212a559c1e0947927a21c2c26488f50b46435418c816507d2128421f950b285a4a4c393980f281212dc25f88f3099223d43859479285a4eaca768165087e603c47b93fb1fd2559c18c84a108c2074c0ea933d27c2424c7bf92eb050a55fc7598ff3216a473c9d081b30362226421b915f2ec63b249695409a9e65b34962906f28114ab683290b4a7a323e491e88f3063254fc91c84a1212a1c2c96188e504ba02548fd93fb2ace59447f4866f27a148f6c039094aa7f23e491c90e111f2425447690d5247254fc47250a3887e05848515239a12a23e496188f7247248f425292ad11e60c641e08d7b25864ab447988f9063248f42529239212a23dc30d91dd273e19bc9788e5d20f20fcc247848d2a4248f495688f3258648e48ee809311e219bc9cf88f9094a45e418c9079091a123c1e082bb249a51841b9833d279a5e2c0ff93f6aa4341747bf803111e20f0418c84a511ee4934b4f8f8b305e548497597bb279a4c5475982ff2efe056c95092a89af723d41618d7b295a43bc1f8929f25e2438c1aa8fa31bf1477691e88f9255a23cc91c92c32e6a42546958b8d23ba0fc41f9930721b223e495688f3247a47741f8909525a2168c18c84a50e463c3496c907b11e2111481650d991e22d2c5898ee915164d5458d90d9267e5a4c6808c831b365ee457e8ca52dd6570c9d34f0da12a1c2c47b861b247a23e495688f325ee425c96191dd260e481496885a324721c8c35592d92f8244e446088bb11e23c347c59168a3bb48f447c92ad11e6425418c84a5247223dc30d91dd03a607547bf8421086e3ff447852ada12a5694478523da47223e4961923d11e22e349568a8b26aa23b484a8b131636436495a98632d2619bc96887230b464b6438591510c82340447c923911ee5f049178c6f11e65b4c96197351a5647bc65296312de2537c80196c9183636da91ed23d11e14ab647c922f24724b0c4789713aca223cc18c84450576013c1ec97b12a82108c1f8971320ba10c421692ad08da1194039809120e6424c1bb837327f948be84a95a511e14b4696192d12eea23c2968c8f9258623949688ca5151a4d5447b904719b65cd46738d2b171a320c5898b1b21b24ad4c319693245e23cc63790111a02594cb788b4b16a948be5c68a8d26aa23e496188e525a242544768b131636436495a921716c2440c9178ca5247223dc8238cdb19ce34acad28c2f183634048818b4b16aa375a91cd09511f24b0c4b6923921aa23b4252970f11e60c641e0960b273e4c9c12e80952e0a402c7f491772ada0a0c6e18eb30086369c8798da0a64f23e484a923921aa5c3c9618b132e6a339c5c68a8b11e223e44799355163643649c89693202231bc2648ca511ee411c66d8d2b1906306ca6e9003248249249278d011b364e8c57e8cf92dd633acae193269fd323b4b288fe8ac1723e484a923921aa23b447b84c92e1e23cc5a592c307820c648088c6f16c6329425b84bf12da411c66d973519ce34ac5c68c831a02582c54593551c2243649c88b552d262dac81c846103a607549d690a51efe60b41bb83732ca6560c7df96ab28ce4194a1e53ad91f2425491c90d516c623b447b84c92e1e23cc5a5960b1516384486c8b5516d62e349aa93912d26340496183c1202231bc5898ca5096e12fc4b6904719b65cd46738d2b1906074c0ea92971efe00c4b2995832b865bac57e93ad1bfa482421d8e22a07323e484a923921aa23b447b947909921294b8788f30e1623d4a1692c307820c6430d903920de3fcc73c551191e6111415d8d91084a466c975951e9cf323cc47688f1088a0aecb4f92c52e11582e47c909524724354476970f11e612dcb0588f0ae1f56944785239a4724b0cbba88f0a7a323e494b8eaf2072057c83781fd0d92425a91cca8d26aa23e42648ca511ee411c84a8cdb25865cd46738d2b171a320cc0388f318de2c4c8088b1b21b24ad4c31969316962d54b788d012ca5375e6eb92389c475aac1859466abdb23949c38a8d2bda5c0a816d297009a40b27fec8f9063223dc2528ffd1c464f440e981d52e1e548286ac66f21a947be91e831923de39e43e998191d7a544286ac7232a155c3e975970eae0b5c1486a4f35a58623cc1e088e7086a0c6401c85a32d864a3c79a97d928064604ab291952dfa3acc18382dc9b0f461cb5557c19eca5f02947c66f0e464a3aa2bcf6528ad425647888e71b3623e2961d2c30cfa238c386909511e6157c6c390b111ed361e47388e31b0e161cb17843f2586433447a870d0586565c81a88ed1c820fb41f5981ca12b425496197f511e15566aac90f0a12b4b0c84a88e327d638b447b889530954faeb1792c3212a238c6c395a327d623dc44a92031d125f74a2a84372f4620ccc0f509591ce433447a88e32c5e10fc961909511da12a4acb951b1f0a23c2acbd7472381607625488f1303a0a7c1e6804d2b2d425647390cd11ea) (ReplayFast.packedGroup 6 0x45a474c884d21313a46471859511ee186c385889d2f861fcc2af8e912df53c661f883f311ca3b9412a844505763c641ec804f0116024482e918d1dee5ef26ccc8f111ce366c47c50d39caa518a7ebcfd721a60aec47850d3a5f623c2b67c8c30e165b3c3208e489f8f23d41688fc6ad1323d4b4490d2a2fb239c21a88e5012a09541b5917d20ea084c6cc517d812a09547cc95e102b608448be91749faf23dc7eb861b0e1657f426588f9112a19f426b8fb31d3a134c47a821f043a086410a93d12976617447994fd219e57f426588f909a623d447b84d730ba3f5c33e94fd297623cc9e8861b112a3ecc74e821d04324e147f983c11cf14e16afe84d711ee3f5c26588f90c364784451889509a623d49c2985d0f0e1e14966954d1fde19f42d192ed279252ec479901118de2c4c9e89229101e3ecc74e8c1b194a34a410e8cdb190629d49128b1b2eee4e4491a9533151648749bb8dc529ba400c920924926b22bf4bd093a319ce54148a6843f20324bcc212905723bd433e4718ff30782433c8c98dbf2fe2425c0ad92a8af432d8c9cc55338c3654cc2e38edf2f424dfa7ebd5fd043a086410a88e7086a3f5c6e884cb11f219f426988f5043e52ec47991912bfa087410c821511ce10d47eb8dd120ea134c47a84cb11f219f4a5d88f311ee135cc2e94fd18de203cb128aff27e64d249c288951f663a7460d8ca51a52087c25e84c719b6320c38693c916263cec9149391246a574438695fd043a086410a88e7086a3f5c6e8907509a623d426588f90cfa52ec4798f9911ee135cc2e94fd23c222547d98e9d043e12f4263809526d654cca2995e123d6057c1e597211efe3abc212828f2d52589c73e9096aba32a2cb758e4729ba400c92092492ba241d447988e7289a0f0401c94192a463e8c0828dbf2ae9574653a8f452746339c21f81652ba24eac9968deb1b2e0a5caab910d2dc223c28c8c8e3078200e48c8905311e14e8e823924f18de32946418db7191a3274a5191a719d633e468093a29faf57f447b84cb27a223e29c2d5fd1f66087cb4588f0ae431c3444a867d20923e8cb90869b041a4e127d9c8f72bfa132c47c93d111d94dae024936aa553081c954583f8886445a961c8e511e24b0cc1f4e2b89a623d4bea84d711da38ac453870b0cfa1c8cb6786411f663f5ca61927d0ada1a5c7fd51df8b2a19f43c387851f664bb48ef92958c824a52746c3d9009e3a32961c0911e3148e65468b132dd550ee12f943a9b2f239c759928d1b2e40baafed5fd087e48e496188f72b2e38044799861221e48f4461907111e948f670088f32472565c47b9861221e48f440795fd087e4b0cba5907111e9380691c95fd087e4b0c70088c32e8e41c447a4e01ab2e48e491e88f70c36203c44a95fd087e4b0cba588f520e25f54c2e91e1106638048e392f32b464bac8888eb9284e52e2ba5d74b0c8218fc33e85a31f6648fcbea95daa47b4b0c91e977511e1565eacb88f12ae6239aacbd2392b2e23d44618ca515fe4fcc47b95fd247a19f49618b8d2faa4f446948eff30ba23cc63794fd1e764ad4bc393e52d26306ca6e8d01200623c44738039078210d4254969f2b5a414aacbc8e72bfa10fcacb88e72bfa10fc8e092c32d5a23cc1d8831511ce48e447b88952bfa10fc91e97d512b6478441995e9086a00e472092eb0802364ca1181a7252255c488556ad91ce57f421f959711ce4b0c47b96ad2472203c44a923d2bfa12a421f867d20fe5e3c41991c722be5064309843722fe06ac0d381ad03524444a1883ed07d6100477f94b71d6e52e49da8093079e0da4af4971b09764f3aafed2392bfa595447997f511e15956b2a95a511e157f647892c32bfa23cc1e0965524725394ba586410cfa23dc44a880f27263e5c9b3923911ee225433e923d1d3a57f4479880f1f2e5a7cb2a92c32726186ca7296c127861c2c95582bb088a0f04bea985d300a23d47de98252e9e12ec05e95112cda3abc20b815f1b9e4ffcc3253679f164d9caa097dd2c2e119cbf155fdacaa56944785655a5865cd46739239171a320c4738aff26924fcc47b90472caa23cc63790112bfa230cba38ca71a025cc4b2b8d291516336c7a592b52df22bfc58996eaadf359fc87a96932ca62d2cb7c55fd91e248e447b88950cfa203cb2a88f31f2e48f474e92c30782239c01c843529ca111415d96c12d3e414cafe92dcacab239cb2a97472ae623c2b2ac8f1247223dc44a94e50cfa4b0cb2a85a329aa5bccc1d5655857623dc91c88950cfa48f474e88e7258610d401c96552b7e23dc91c867d11ce366c77f55bf91ea0ed4af4978f079a0b84adf9365304a0c0425d940329ae4aac6d79668a807239ca01965525c64b749e796b8ad83168cb605229a45248c45a58ee8ad8353547de54e5a47a4b0cbba88f0a47f10fcc0292af21a14f46ba397d52ef948f647692390cfa4b0c91e93d1247e1c2ca7288f511ee6104b6088f0a47f48f491f88f32a7e239c91e92c32e6248fc479831927a248f491c972511ce4b0c21a88ed11864a3c79a97d90886119c868553faa7e541c478553fa472230ca9f523fa47a58b447853d1a47a48e4476867d25862394b2b88c327a25164715923f11ed4f4647888e72ae648f647692392e8e5f54bbe88f6aa7f23b4bbe88f6a47323e491c953f247a23cc18c93d12e02))))) (q (q (q (ReplayFast.packedGroup 6 0x23dc47c88950cfa4b0caa8861b29de53c44618f9d1e264abc47986e50e461e1c3c288ed24da52e475b8e7b266153be7eb94bb11ee55441f488f90cfa57f447194ef1fae52ec1f488f92aa219f447b8895240a3e4cb0895fd1fae52ec9d988ed0952059412683eb07da3b1c049978911e1584647888f71f1620ccbf754ef91ea53bc2699611295223ca9d9d2c311c6161c7eb94bb11ee554430d870b07d223e444a843f240a57f43918f1311ea53bc26982c3276658447e892f92b4223cc7b692f330124e74a6797a49e271c2c1f488f90cfa230c7898f1d255d554647395512bfa23d49d994baaaa357f44738fd729760fa447c867d11ee22541f583ed240a230c7ce9551255e23cca7e8f091fae52ec1f488f9240a23dc44a97e49e1323b4478824d02ca5e247849760a58723947eb94bb07da57f41f58ee504aa4b0aa5dd5fd297653c48b3905f11e6238c2af88f72f9e57f47e3955511e13f1eafe8fd722ce19f482f88f3112e52ec47396611f8e239421a88f50586238c2af870d09a648147e18fd128ba447c72992c707560eccada95b7284206aca2488f72bfa459c33e94bb11ea134cc209688a89323b48a59449309e3f248938ec504224a34b13967c9f8f23d4269920501a23f1cb4091fd2d7637346e7986922ad52ee8b3905f11e6225c33e8fd7240a1dbca5d9531300e459c33e905f11e623dc44b876f118660ec471870d26f2157c3f990830e96394c82a8e6b1d6a186434d505fabfa417c86f88f0a0bf459c47b905f1e324e4c33e8fd7240a22544618f970c364f4438595fd11e21114aaa95a51f165f7497592872d9e23b4126978d30ba119c23d90b71b22468ac2ed85d0f0e1e1496690e72ff2434a943cf1920be23dc30d9167112a1c2c33e8fd7240a57f4472928711da5f94724847b1d6e3df278cd1670cfa3f5c90288f7112a230c7cb88e31e3223b47d895fd11da093482f88f70c36459c44a93d10e1619f47eb920511e2111415d8f8b2d3e5d5cc0497ef109e461c759981130d606d4be285151d013c6647b905f1fae48148b388952bfa5f94b678f1911e14f468b388f727a223b433e8fd7240a57f426b88951f2e132c715905f2726134c47a94bb083a106410e821911e2481c96283c12e1138aeafe84d311ea238c2ca95611fae107420b8419043e12f4263821d0432132c26b905f0e16459c33e920511e238acb45920711ee22549e88fb10c364784c2e92c51b223e5c45187870f0a506ca309757259a3b4cb3b8eb32a9a3fc41428fef226a57c48ae85e521ae216ca314e2b91e257f47eb841d043e08648b38e2b11ca0f640278f0b1e51417eafe905f11e2437e47a84d32aaa437a82fd05f11ce3f5cafe8d9904625df4936944d1bb237247938f7f21720fe4b6b8def286d5df68b3905f118623b4bbe88f69b33459c82f88c31b3253f4c2e88f69b3323c4473957315fe4fcc53a8f551b324e4490b92b52462239c9a495fd22ce230c33e905f11ee45f44718b13243e391c91988ed23ae3ec48f0904719b640449e494bb18de34a46738c8309a6085410e8ca520ea3404b298f4515160254af083cb2a1145f6afe8d9911da2bfc9f98a751eaa4e4490b92b52462238c8b3867d20be52ec63788c31a52239c9a490111fae481460d923511ee336c44a91e11f623e5c8be8b4b11ca0f446529047151a4fcc7aa939116c623b46738c831a022c4c90f8e472cf6594c7a291832a495426473936b2bfa23b412680951fae542421a983f042a087425e97db28a647acb9091d4a50f5554b454d99a2ce417c461977d11ed417e47388f122ce5f54ab95167abfa3f5c47c83f107e6459c82f8d9911da073c4b6928711ce4e34afe91671fae23e46cc88ed07e20fcc6e988f0a71b23ccad288f0b00f57f47eb83f107e6417c47681cf12da4a1c47395a511e1459e8b398072bfa4e347eb88f922ce57f44b68d9911da073c80488e31d7e23c2c03d80711e54e36aaa88f09d7f3f5c4b688f72bfa23b40e784a50632397430d870d049a0fc41f99205088a0aec7c5969f22d2213c8c38ebf11da09349624ebf9d663afc9c692b31d5e156404997fea2cf239c47c8d992bfa3f5c1f883f312da23c447c88ed094a073c126955522ce08ac198809320923ea4119917928c236ec70b8341299a496ca644d99abfa3f5c47c83f307e2366447a949d065225b4b444d9991f23664b7d85a30e463a4447895fd1fae0fc41f9905f11ee186c385896d2f824814ad28f8b2ae64e0c479926d066207646f291d900e64af4769913925ca41bc8498e5c9d233a44478509386be424a748c8f91fae48146cc8e9111e60c6447196fb0e46168c47b861b0e1619bcafe896d2f823e2cab9909926f65b240e784a51cba425c97286ab22715b2653a9225242e3664b7d8fd711f225b4ab98afd1eaa4ad491895fd240a3a4460d88e327924264545921921ea48d4aaa88f32a9e32946378d01220634ac5b08b6b2e72537480196c91b6e43dc5a59212a1333664b7d8fd711f225b4ab995fd11ee3e2c9028e9111e6238c2d1861b0e1619bc12a97bd21323c1c837969d25793c1eafe825528f6555422288f3063219bc7eb88f707e20fcc4b6920521324acc8378f0722be5b749758e5d03b23bc47d2918d2b6a442477b8f98af7b1454bef866b2f895bee7eb88f92bfa3c64478509991ee) (ReplayFast.packedGroup 6 0x48645b553618b124d84a6c557b91f22254abd568ba692239aad8c0d701aa56c2854cc83202242a2a6dd4db0b125a2a76ed5fd11d15c0e82388f6abff0fc4aff5685a9b6161c9ae4f999f325a127f5d2751fd53d3e8088f4ea603239440093009fcb48147f2506194ea2a2c8309702a877110ca1d568795fa29d447196871db95fae26b97eaa7a723d49e995f69c773d2c5aa8a7511c62dacac196671c763b7283ec0cd20f952fe3b594be9f1f489c90b4f4391ea0b2c7a151a3a5d63e8c3cc91a29f23164c7c84f4381a20f5480257f391ca011409997f29f23163c7c856ef81a25bba85eca7511c6239454590bca0c329d483088e2ae8b5d14aa74ff59fea483a945c31509a64a2a85ed3c9217952f647a831529793b7685392129e3f4884aa3556991de072cab45563ae8e23bcab188e71e3e3b7426583f107e63d0a78fd74711de558c4738edd09963c7c791819321a1558eba3956311da23bc2658f8f29e236347918ef304aa095c12288f130ae111415d92fb1b36417447b95a108464f7490280bb0662186c218901d2a6a466c44e97a7266a58dcb228fa325ca393c8cb8ebb1da62624899519b91e60f0476b807323364684975976aa7bb10b49ee4d8dae8e23bc0eb81d91efe23c4c2b9122abab112c12b95d4ae475c8c7aa577f840a5dfab3dd67b1b1a5c0a76ec8ef03b2075c2658edd1efe564401c83f120b2065c7cd556391de073cab15133a2664c748b24f8f91e25d1c47288ef04aa02d47c784cb264211140ec985907e24e0a72bce571cb55e6686d9798ae8f5d1c47b5723a7365c8aaa0d8271eb5430e7a5939b218549469108f5aa79733749e55323a64649428d3d1a724a14f2e8d38cec9c4b323c64f5245991a4912918cc8d193d485e90b9230a4af34a492b52239a52488a910cd2924414a6e69592569f8b34ac91158279a5648829a2d34511d5422e8459826a4c349847585487a90e23ba891c94b224550ee253943aa97b52f447a551584be5452ae1d5c311d55906b2088eea6db4db47e252958b224a52714ce2911c545468a888eeac07580c47653dfa7be23b2ae4d5c924333d5490c50c3a1864a6a9b2d00324855d1eba393652bfa132447c867d09aa225471293caa6cb4d9447895a52ae6239a9b2d7472bfa23c416593652a820fc4ba383f311e60c7cc0c88f0a6cb23e4c01966329fa4d92aa0d54111e13986902841e9ef723b40b28f7aa36b46d4212574791ea57f4b3188f911e2366c478974711ce23d473090ab11da57f4337966311f25694479936f0782186c385965107d20aec22292cf084a428c02782bb05aa406a730d5fd11ea598c47c88f11b3623d4ba388f111ce3984afe88f511ca2004b3188f91fae43547b28f149cc323b4473870b11ca168cafe88012cc623e41f48e6105761114c37863f0c824b3c212946528f212fc25b90d5085a46d470393ab25565654743915f109e5e429d5c4a302ca239cad288f326de0f042228fa127564fd402692971b6a5d7c9f3912d050a0bf414a8e191bd64b6cbc5838906c64672c37d5fd2cc623e41f488e72b4a23ccc3783c10c361c2c2d182bb088a408caaf947921aa3f548da92991de64584c178db4ae8f23c4afe88f52cc623e46cd88e711ea23c4ba391fb2da657f4455866f009e4e1cad288f318de2bf49f98ce7220a0aec22296631a5623e48238c1b2fce3294680971328f225b426590d528b248e42128b8d2ef22a3458991b519b64ad4bba960930c65a4ca6e900323762d845469103194a23d4afe90db14ee4ddcb788b4b184636dcaf696c5293d46ee9608eb10eaa46ec2ca8a7726ee5bc46118db7293e5a5c63b51bb971a2bf49f992b530c65a4c5b088e70e1619bc589861b19ce411ca4291bb1dbe3bcc41f92b32a8a5ef4b3f8a772de23d646118db71ea15c4e47388f511e257f4ad296632e2623e2b62cf5f2d89609ec139168a3f757f4b3188f911ce569447988ed23f60974983804f2ca20f0415d8445083e5e748508f691d5e0a0c88c93cd1d6602247b184611b093d467a894f4ae8f239cafe88f52cc623e447288012e8e4354a2b8fd6ae8f2bf45458b132dd65d1c47888e72b4a31bc8828c1b2fce30c491d90031e964fcc95a93e511e6339cafe88f52cc634ac47c9047194a3404bfd84cb171a336cb4995992dca527c63b95c326a15fee57e8a8b16265bacba388ed1e9623d447285a32bfa200447888e72b4a23cc30d870b05761114b3188f9208e3294a2b97fb21a256841f8964b1c7a2e3470e81cf0dca35e271ec8e72b4a31bc8828c1b2fce30c457e93f3256a4f9471e564b888a23e4bfd8afd15162c4cb7588ed1e96239447983c127e6239c15d8c1b2fce592c8b09163305e5e145c68e1d27060c94994574791e2239cad28c6f220a306cbf38c3115fa2a2c7a593f3256a4f9447688f511ca168cafe880111e61114b3188f9208e3294ba394572ff643441f88e3d171a38740e786e91af138f6b4995992dca38f26bcd3831af244dabc2cc31256a4f94637910518365a4cacc96e51c794ca69949785302138f66808c6f18364ad49f2969329ba400c6738d2b19b6570c71e50a391e612dc25f8319214602446c050a39d5e428c99e919b1f463daa6c0c8f300e63604192846123953f5e47285a31de9396e72d9164a0e7127c83955fdabfa3f5c90294bb07d2)) (q (ReplayFast.packedGroup 6 0x2a2c6c68fd2aa9f23a4a8390e911ee55ec476824d0c3623e444a880f088a57f4471858905761c5426983cd2a9e0c541d692f9264a50ecad084312a3e3644c0492eb1db256bc738956ea46b23d426982bb246a23b447a84d311d643a447c88f3112e238c2af8c6d0576239c38a8afd11d22c4cafe928127a623dcbe18e470c3644bcaa297ab2d0a3db4b47523591ca4f4c4744e47990623ac60d8a75244a2d2c9138f55267e238ca368e4727922a2c7a297d11f1e48d4a6f91051b6e5cbc5b188f509a6329c54588eb1836238c9e4855f169643a447c8c8314ea23dc66d97cf24922e3c90790dd1912389475094a327965c0a7e1c8f509a623ac87488f911e6225c471855f057603447e194c1261152d647795fd11d14afe47592bf296943e647187f321f14c8e9919223a48a488c78f5703ae064942a5aca8d169623ac53a94b511c55a8eb51925324ae5dc47665221857623dc8238cdb202243a464196671b6e4074a5191a724ae3b3491092452b764f2c6739001087a322421290dd07f6361c7af5251a6464942bb8d2212ee2336c9a15251a4ae49149284ea1969623ac64190011d42325464b93472c4654d4939575591e20114baa50e991d6238c874871511d257f447784cb11ee5ff418c8fff273e07640eb97931efe36f4478844525f6448c2368465231a3bdc7cc4dbd91c643a447b88eb0e2a3ffc9cf979318de320cbfe901111d257f45c78a75244a2d2c9138dbd15fa3d54915933f2d263b84a6f97bf11de073c476910303b2075c7bf8b61208e336c2658d8d1ebe57ac47891052dca407487092fb19ce0fc423d958f27353ffe47588e92bfa23bc2658fff04aa3ee499080cd20ba23c415d92fa9fff238c47488eb2bfa23bc2658fff26c22e3c53a92251696489c6de8afd1eaa4cfcb49922b2ffa404487488f70c36411c66d87151906239454593c92b925ccc8818ea52b0631bca6f97bf11e2441415d8f8b21c24becbd88ce7240a0fc4ac78ca5229e23ac47495fd11de132c47882bb25f6481447b90e91f165ccc6de97fd0632186c4718715094a3974b4f947322d2156442792b325ca461c72b9810a29f2d846c68f5f2bd65b9480e90f50cea2254bee8467229e4bdc9758fa32d4e49dc8d2573391c636f457e8a7528da239447488eb2bfa23bc2658fff26c22e3c9128b4b244e3d5499f969324565ff4808831921d223dc30d904719b61c5464188ed16c6570c25290132e663634a6f8e5d21c2339c4788f8b2b623a648b48ca5109e21348c3906d23ca420c7af8c1b18de43746db97bf19123d3c85492492002469c80a539b994a43d26dec8eb11d257f447784cb2ae623c2bfed0e911d623dc30d88e30e2a23a4afe88ef09963ffc47987f30abe5e4c44e939f21124d84a458e531cd223c415d8fe591ee3e2c7f292faa6d70fcc1f888ef09964dacbfe50e991ce23ac47495fd11de132cab988f09ce3238c28a8e70ace74ba49bf4fc5a492528cadd91a71f893ffe7ff88e92bfa23aa80ad3cb2686491467b90152ce63d6a7ffc8f511de23a447895b11ffd39c62f28f80aa5b23a4027952d080e39c2b00cc83202258048829240abef49d47a795f6b05738c4c1557498b2a154c3bf9748acd73a1c8af51b196963e3ab45d0c316c623b492f968b1c194afe95f8f5e9f7323bc0ec80c91f71395e4738e571c9e14548d8572394ea2c4cb9188e3243a59ac874507d849e41f287cc59321f15a1e5898a7515fa487cb4388e8ac0330bcb008c1b269d3e661ec8f991b7959fe91290c3256a59fc9cd9218ae6f23dc4718675112a5cdca31577f91da3d9c0ad977f22e15a9e47b861b11c61c548b492e5256614549bf54b5a41e52d4b5354838d964ba2a40d60124824d3ca40948328ce560a7f3c8e30e2a3f9c84794e91d61437694490dca83b2d8c4768a752e46238c706941d24bd3c8647187f31e4223d4266906aad1f23d415c8fd12d1e0c9cab7c8ef049a035ca4e933b02be55bc84450bb98624d3ab47c8f505725a3a7e7c10f1f9d3fae7f596a3248a42ecaa3967319ee336c9a14fc5a48a3f14aa04f459e9a430c7068f45171e57f4588563d91c61c54b1e5243a022490a87ad4a31e6e493c94d90f52a8d58a6b1488e2a1eb56ec9229826ae474894b9188e8ac9b23a49aa964caee333ecbb8522399f2488a7e2ccf91f89405667c9014a48b33e4bb855eb984a57aa94dcd012535495e6809256a177340485d572fae5e4912801d00324894906b979240ac0358049205243ac02490a90cd21921e959feb3f90f4ac0f581cb6f568dad1a31e29c7c4cb271d4f669ec88eaa97f52fc47c56ef899a5bba90ed0c3162648747ba88e92d8e4e6cae450f9a1f2238a9c7c3e9271d51ae479889d0eda51aac00c8f90cea60027d5c1cd1f555a9eb538f5ea78b53f43be93c4a1f3144c97e50c3a18623a2a9ac7c126b654d2762c32726754e3e15d938ea6d703349b5512fa73e42baa83c8f52a0e24f489753d98ab24f62b43d6871d8a59ea9a6d0112e3d45ce1009172a83b50749a690f8a0fb41f44725535a3ca42f276ecedd11dd529647c880f2949407664190112655363653a88e311ca2a2c9e49212a0c32c4c47488e311ca4f2483055f7a0225c7a7fac5e52801401647a84d301a24012b14c55f2c5152d654688e5296a3fd2b94c8f90ede225cb949156a9b3) (q (ReplayFast.packedGroup 6 0x238cadc884d3041525e47882bb25f623a2986c8e70a2a4c32832d0e92cc611ec990576f839e5dbc832848d292d60fe218824d1d5623acab388e30e2a48140e78095307e0c6480484a522f241bc6f38e1f2a3e3a6476b83bb25d63ad476c97fea1eb3d3c92190f4a3eb3aacac988f09feb23947278ff4a09f43a482784cb09ae47d447b504f91d6413c47c889721d25e9c3b388e30fe6157c47b9021101e22f445b94bf0e2a43e4a938e4528861f6496b54bf91e2239cab988e8a09f23ac47b889d209e52fc47197a70abe3aaca7387152ace3a94857908911da4e7c1279633210623c404a83d9094a5fcc6c4962722ed539e47388f12ae623a2a6bd4d70e1a539a827c8eb11ee238c87497a70ece1fcc8278589100252fc2af8eab1e921c5497e93491d4a42bc47895b511da4e7cb77824f209a1bc47e78fb9289e41749be4f4991ce413c7a49590a97f238c47288eb297e5e9c2c4963d0fe64ee482788f7113a23c47f288e8a97f239c21a904f1e92108abd3ceab2a0e23c2755c8eb21d2238c479855f1d5623e444b876b2f4e5fac26994bf11ea3e443f995cb0f464efabd3c8f111e63aac47c88eb11c65e9ca6090f928d623daa60c8e72ae623a2bd3c8f31d5623acbd388f501a223e4874928129824c62755d7a711c623ac479855f21d2132c47482551d5623b445588f105763c84a3d88f7113a3a9447390cb271e571c9b594990e1a598433791069d575e9c4748255099623cc0e788f105763aac26595729d57239cad293211f72033482e92faaf4f23cc87488e311ca23a4bd388e911ca23cc47590e911c6132c75587f30ece162482788f1088a23dc44e8e9f1b364becad088e7240a5a9abd3c8f911e25e9cbf584d31dd55e9e22282bb11d6225c471855f21d2439c94095a111ce23dcbe197a7295e5f7483687491fcd3aae26588e911e6238c47a88f111ee366c75595b12c5a404a874d0e9288e48d447882bb20ce0f6447594b5200a55ec47b5447a46a419c47594b5190640445b188f107b20aec474944711da5a9453a92251696489ca8991b12bfa2e3cb49923329f64414618911715fa3d5498795832e324904945511791e223a4222923511da52d488b95fd04ba0f6415d950105325e04a23804f2eae5eb4938933b2c0612f411993baac0723b412e96031b160bfca87911d045a45ca945c8f1246a419c9458ca5220a30c460d934f1e564074a518f3711ee23c4833923511da561467390e9208e336c8d3506791d2419cafe88eaa0cf23bc833972911d5419e47788ed20ce23b491a88ef11e249c4c0b88eb21d223e447888e91c1223cc3b7923504aa23b41ec804f088a4564938933b05765d5cbc097ad2c063b9c88b94472af2562cb6e84bd27bd419e473906711d623cc87488f90ede238c3f988e911e2536c91a825507b2013c15d9447112e157c38a91b31d2e522c7298e6b1d6a3b0c7b38f452be54f7e9ef93aeae5343a447c88f3114e225c33a9729246a23c415d90e911f223d478b928122ad51ae479855f28d6549a833c8f511e623c491a83d9057643a447c88e311de605c127906701a2134c78b907d1f763f0c475855f26d9605e47a98171d8a59028d3d5bb234e488a91ad0e911d648d4a0a957b11ed505687488f911ca48d4a0a934918de23dc8238cdb11c623ac76e8e61097a131caa78ca511da23a47a29011186223c48828a7515164f248619225256a2d2cafe8b8f245648ec99f969316c64c3c6418c1b2b32520492496e5203a528c589925f269e59c4644900127964c8a9a4c8e30b1223ac3f990f92c7a4ee49a44e6191e223a422290e911f20aec47188eb246a3984aa78ca511ca23b4a0a8f45202230c48828a7515164f248619225256a2d2cafe8b8f245648ec99f96932eae1c545b1930f0b12320c47b8cdb112a186c7c5961d301245a460d906d109e56648419187248231bcb5592492dca560c80e934f294659c4644900127965c0aaa7c8e5246a50547a288f111d6553c76e4f4591d6238c2c490e911f223cc3f990f92c7a4ee49a4c8e311d6157c47b880f25663914a93541594ea2a2c47188e52792430c5a58b63261e23b491a90e911f223ac76e9225256a4cfca0a88f1057630c44738aff1b1a55f491994fb11d257f422297571dce4d245c78f452e325cbcb0090fd2fd6134c65292a318de5fb480e94a31e6e3b7421a8c1b18de134c65297eb2bfa2e3c478844505765d5c91052a3994a404447882bb220a30c487488f91906238c3b792a32af25e04b558c1b1ebe4d3cb4d8f2b2d1a407464490a920023cdcb5191f7229a33d287ec8e711d255cc478572f98625c64afe8b8f21d223e447882bb11ce3b9c4718edd11da09342229757086a16248828c8311e631b43f9876f112e157cbf6972f2b165fac26993bf263643f495194330ffa200c9cf952f2f02390cb558c1b2c52591c8318f5f269e437438c8dd1201e3224b1292312e3e3cdc8fb558baae623c28fbcca521d23b74478910519065a6cb468c8920024c8c66d93caa46b23ac47288f1057643a447c88e311ea0f3447495fd088a23bca8384d311e64a0444b9235114e19d48fb915729fa1dd4ac59285272e4ce48e088e6a46b23ac47888e92bfa23bc22288f509a623c4a8390e72469590647a84d32c8150765468b1314ea2bf490f88e711d2507447552f994ea) (ReplayFast.packedGroup 6 0x3c44ba64fd1887e43441f597169f5702ec7d554bdae8e52f47e898011e8e23c2c00d801297a60dc93688f09fa323d41d884d3018656a4ab481cd24f63f42936c435007208c493683c1049a0aecbe498572ae65f5cc1794372412131c25e828306020bfc9c1933b1b9a3724842914b031960de4788c1b2ac623e4b9a9747171e6004c1b8a8b26aa2bf47a592b527ca5a4ca6e88f711ce3dfca5e94a524da40446419047101e225466d8ca507820934222910530ae52e467396eb18de3e0cbe1939f18623c8cacc84c7097a490492491a729464074795934f298e0aec8218fbf23ca0a4c142915aa98f531cac156eba97a23dcab188f9112a203ca52926d30ae52e46738c1b2e6a5d1c5c79801306e2a2c9aa8afd1e964ad49f2969329ba4044641904719b632945b197bf2492469ca51901d1b6e5bac5a5930eadd72bf44738a8b2e8e2e3cb328b132dd5456e8ad978aa9730aec22284a9053e52e4aab8425109e4bca7bfd4bd07820934ba384d72a76072c7bf985326d13dfe4788c1b2ac623e4b9a9747171e6004c1b8a8b26aa52f426b953b1696489c57e8f4b27ca5a4ca6e8b63261e239c47b94a524da072c7bf93dd2b56411c407889519b6329412688e5088a615cbc692fb27063e2c211958129720a64c04961d2fde10c467396e12a3a213ca33918722ae560c63797d12c0252a49248a77234e3d34b3d94a31ebe40749449606a2af3d2c8088c83194a23e45c789ad2b56455c8a68b4b261e560ca6f97bf2492469ca5197ed20396006ab1957b11ed52f6a78956311da55ec47b5837b06e23d41d884d3297960dec1b980111ee5296ab188f9112a1df4a5295ab20415296a5288f8b003558c4769837300223da7c1c8f90ede3e0ac1bd747306e23c404a926d016a0954222804f1d1a0f6477b979d1e1e37cc7598121224a0a4c77d937120b207a40778facb06f558c476957b11ed529644a94a4b00323e4454877d101e6002755d0e911d63aac26584d309ae23e447a9837101e23da755ceab11d643a4471949711f2229447882bb209e19d44748445250255cc21195a111ce23dc38a8895213e55ecc00861b27b251cc47a8f4329fa393c97283ad29ee55ac7f89400a09f23b447882bb21d2525c47c88a51d5623ac47188f7112a203c8278f43049e47e4c1b88bd116e23a42229573009e4d84ad094d711ce5fbcc04861b20963e349e08e571fb93e3647588e30ab23e34a419088a09f23dc70e949711f2203c4758895208e336c5b188ed11e20aec88290e9114a413c6378eab14ea48945a5922711c6239454593c921864cfc618922b2d2648eca83966323f223a4222824d2ae64bec9ae95a111ce2bf4c048d8d1c76306cbf69719269e490cb388f4f24962c4c7e9969b24ea5564673934d234d5566476816507fe556270ec8f1292e23e475588eb21d22e3c70e93c53005541e47895071d55525e47590e911c623dc47882bb292e48141f483f107e65d9c45591f51dca4c84ac688e70e2a559c474844504aa013c7c5947b29323c3c77b97df1e024c340b593111e72108c21896b51bc65b62b5ad6b51f764e7c0ec847722023be47d292b31f460b6c845558d91e20aec47484452b194c86a4b83f107e647d477290e92ece22ac1f4920511e223dc47588e3039e093ca3d949911d24c849b99101220623a4478844505765632881c8e72ace3e2cbef9199a61a46628fad1f521d2238c47597672206525c1f48ce711e2441447b904719b6413c6378eab14ea48945a58f8f244e239454593c910021624861933f11d24874b9c92331dea2e3cac194df22f22d848308f5f2bd65b94b4e88e70e2a559c7c58ff52e6e43d4a4b8eab11e20fcc1f8958ea1eb329460d90f4ad3b23c4474844521cd45e6475976711c6239447b91f5292e4814755917911ce559c38a88e911e23e2c87488010b123fd4b9b82bb088a108ca39906f2d393bd687488e32ac23bd2a39c8eb11c651ccc0692f2a2f323a4478844521cd5d9ebb388ed039e525c1f983f111d25ad48bc88f1088a013c6f182bb084610c4b6c824324b2238c47b88e71f1623ac38a9567049e5f7c9868ee51e1e056c8fa906527ba60fc3329755038d5d9e5a58b6322f22bf475588eb11ce559c476949707d2339c90288f1220a47d447b904719b643a447188e51516363440085892ece23a45898f8b2afa23a447882bb088a108c47b917911ce3e2c476824d2ece238c8fa88e50b1243a44008eab11d6559c38a81cf292e0fcc1f883e9240a0eb418f97c72e3a5274a8696632ac20ea4adc83c722d2457cbb78e5d25d6378c6f496dd009a0bacc2a905d262a608c75c95b50eaa60e2abecca52afa23ac471871511ee43a4a3194e129c615642f188770d023f9c74394eaaafb55f45c795612b7245a4837969caafb29d49128b4b244e3d5499f8f8f261e55f491988e327924e64a6f88eb209e31bc7558fd32bd65b9460d90f5a1ba4a2487a576794ea48945a5922722f22bf47aa933f1f1e2d8c9878d8d2afa48cc47191f511ca16249e48a8b1d5623ac47395670e2a23b4a4b83e919ce0fcc1f888f111ee411c66d904f18de43a471985e5183653744748b13049a4e647c58db71caa4c347278fdd30aa4c0c026815b0dca5d9c8188b8f194a4d947e9969b2492437493a924f1e9e5c7c7f5517991e2366c47455b9a1d2)))) (q (q (ReplayFast.packedGroup 6 0x3c0c76f987311d211140278ec104ba42847b3921511c6156447b88e72ace1c548e986cb1cd2522c8f192e92b855ea6b6988f71d5623bc47191011d5623bc4c588f72da6239cab388e3221e10dc9db97832da63b044748e33009e0974bf588f7221e10dc75588ef2f5249bc7b388e311ce1c549fc95b52ace4edc60d85592c5a31bc46088bb1316230c5c690e92b86412c7c6948b103e1f243e592e926be49847428679226157fe88088eca82f23ccb1688e8add338e471b90e911c641b4b745783a1d2238c408881325825654a329782ab87239c53a8afd1eaa2c4c90f95c31696489495a92171ea64f94b4994dd16c6493c47490e119ce38c471c9417086e23dc8238cdb05765ec44718715220a4bcc8af906f25d657fc70d8ca525ea492454696871ebd5b4e719910f086e5fac92788e911ee111415d97b111ce559c75588ef1182262c471871521d25b4c719910f086e23a4473956711c61c5412e9723261a5f7ab91d7eb249e23a447b92b31d5623bc4618e3304ba013cb16844505765ec44738b8d11c643a4b91841f1e060fc48f48ca518364d3cb385723afd6493c47488f725663aac47790e1221e10dc473956711c61c5487493b72e463aac5c68a75244a2bf47aa92b516964cfcb49922b2fd6493c47488e318365374473910f21c2339c589921f0e2a2d8cae1943b2626239cab388e3221e10dc9db88f71d5623bc8748eed1d565fac92788e911ee238c88788e70e2a4fe4ada92b311de230c719907304ba10c421b962d088a0aec979915f20de4bac18c907b2012427493b939f252e4544a508d910b8e468c7ab5313951a4afab69c8ed1156436cb69851526264c34bd9841f1cb2199c8c587551c6a4dfab69c8ef11da19bc47190e921b622ac21b88f7118222ec4c588e72fd64accb6986e3242a4b34970976d22bd5b4e47b92b311de19bc47396d311c643a486d8437249e559c38a97a9276e5e648a892c128ca3af438f92f322be47a444c87471d0e3ad43318f89120a1fbc8c44e35a5d2608a9a7c8ab21b6608c3aa92ccace32d2c53a8afd1626487c7aa88e72b8629d491292b524564cfcb4994df249e23a48708ce711ee411c6378cdb220a5f44b388c31269d5c8e45590db2da619bcbcc92c122a21d54357883ea57f5a1c95f4eed90223bb496055ff863e57fc8f44e3391d23aac477898b2fd6493c87488e311ca200477a88ed21c238ccab0982a9c6723a44718eab221e10dcbf5924f11de239cab3898b0e2a4384ab08e332e453bd687488e51002438477a4e33a1d2238c7198e351caa1b8cb0c5723afd63aac47788e92c5a31bc8828b8d11ce29d457e8b13243e2a2c5a597232cca238c47293c92cfe5a4c4c590e91002493c46190e11dea2d8c97c95eb2dca48947aa92b5242e48cca6f956119ce443c21b8cdb11ee1114ab388c111761c5495997510dc61bac31f8641242a4c0c9a294391d62457c2f4889918361d1c820928921ba505c75a92431e9e42f492595f726955d4692797eb1d5623a48708ce7221e239c4718715183650eebf588ef11d258b4637924f11ee411c66d88c3057644149248ca5063e0eb4a1d907b240a5d4283dd24f094a23dc9598431086e23a422292f322be41bc83d92eb273e467c8a88ef31b21443ebf588e9088a0aec21151e9863e47a2c15d0e911c638dcc15524fa1d223e4452924f221e5fd48f088f6a21f3aac477524fa1d223e4479876b249e443cb1688e8a49f3aac477534b91ee336c9a5924ea49357acb72928921ba490c7a79248aac7558c477974711d1492692494a3249f493cadd929b248a609c7ad97eb1d9942ee85d9671adca59c49218f4f1f8957de4798c6f2ce257da989c5152625558e47488f12ac6134cabd88ed2e8e030cab495a9039a49ec788556391e2306c66d88f72ac623e4b9a94bd11e623d43b78ca52af623b4126889718da5d1c5c7844530ae441415d953b09ae131c25e93f3046200e421a8fab101e40dc98d957919ce4e7c9d488a5208e02d46418a8b26aa30c4bab923b2f7e589470595d903195efebdf91a729464cacb7295992d264e44589964ca7e754ec25e84c709ae0aec88284451836336c47b956311f25cd4a5e88f311ea1dbc652957b11da09346369747171e2bf49f9961b19ce411ca5290691f06320cb6e939f18625d5c91d97c3016a2a2c7a592b527ca5a4cacc96e52006469ca51932b2c4a4d1c0ad9844af874414ab188f92e6a52f447988f72a76135cb0d880f11ea1dbcabd88ed294a30c491d844505765d5c7c1939f20d25b74641889711ce5f0c8238ce715fa4fcc25e84c71836336c652824d16c631b4ba38b8f27522d2c1179227268e5efc8d394a326565b94acc969327ca544c7a596a523ca2a2c1498eeea68f11149a396252d2a5dfc6f0842d1d95586eabd88ed02ca54ec26b985711ee558c47c94bd11e623d43b7824d112e203c7c1961b273e42cc04994b8aa770aecc2b84451836336c47b956311f25cd4a5e88f311ea1dbc652957b16c623b444b8c6d2e8e2e3ca9d880f21ce43447e8971708464f749cf91f911ce2bf46fa8df119ce52ac21892f3228e2d2cb6e88a3114252a49f99407208e320c42388b7244e575453b88e51516569cb07921929b2484cb49966729ba36dcbdf932b2946469e92491a6aaf7558c47b957b29e13c461da80c330ae) (ReplayFast.packedGroup 5 0xaec9278e1d12da46d4471859522be4b3487487551d0e20fc3d5916ea59b4b34ba487b10f5e20fab9fc8e9249e3874265844511ce559c4b688e32fd60aecb9f867b1caa4b048da93b69cab493c70e88e30e1a16544748fd504ba013c222896d11ce0aec8da924f09965fac22288e72ace238c9db8e551cee4acc8af87471ee63ad2a47c8ed1156436c337948f2d865a44966948711ee2394779877b0eaa20448da97df1dbe4c34959883f22be54b47438ff122dd565632090e911c65654a1c92cc9fab493c70e88e9088a239cab3896d057643a447188e51faa190421291b51dda238c2ca90e911ca200431f864128ca45bc386950b11ca43a447186dd2c7650e4a68966b2599542ea8595951d0e547c738915e9fab493c70e84cb11c65fac47290e910021114473956712da165438682bb1faa5cfcb1d867b29a24bec96091b5276d39c634a8e7125654beebf5924f0996238cb9f86790b2a1114473956712da0aec8da924f0996239cbf590e911c64edc8af94651cee3a1c8b74e1d91ce387447995a511d138764738e1d2b4a23a270ece1d11ce559c47492fb11ee42d492783e9240a23a402788e711c6165438690e9115619bc7c5923704aa51ec7ee9499233148de47188e92fd643a486d88ab249e0fa4902804f088a239cb489237290a3bccbbd87551fba5264c11930d256142d64768c1b1d56493c15d88e9088a42d44748e1d04ba23dc47192fb009e111447395670e1a5fac87484371fba3c0c98692b32ce222ac86d92370eaa608ab38c8e925f6493c47b8e1d21d22e3415d97b107e247a465296632ce1387647388e30b2a5fac87488e510023874775974528ed387670e924f11ee238c47485951dea2c4c87496632c32329460d93c89c3b4bec47453c9a49e23dc82383e919ce336c9e48e1d17194f2647188e527922bf453a92251eaa4ad45459219242e5c3491994dd16c623b4637946d11ce4414b45924916964be2b0cd619249e23dc1f49205075a0c7c47188e72ace23a4ab092f31f4653447c5908aa5e7238c47288e9249e165477a88ed088a239c38682bb1ce24bcc85a561991d24bee15d92faa9a343a4472880111c653442ca884d10964accb0c906d0a2a1c9cb3952f3a49e23dc9599205075a0c7c4739567086e10c4979916b211641bc975919f079a23a422283ad063e0aec1d495151b52417402694ed205d5faebf5924f1b3623a2bf5d7eb282e23cc474962d1d5623baa0bd4172b26493aa0bd7eb1d5623bca0b8eab11de238c47b96d32bfe3aac47796d3183638e47188e3711d238cc027910f2fd658b463784451182262c4618b8d21d20974bd486e30dd6)) (q (ReplayFast.packedGroup 4 0x58b4637924f19b623dc823966321c2339c71492772d862a3490c969329ba23948828c312b3242ec880941cad8729d491292b5242e306c5c68f5311c6156476097eb057644142f196c323c64f94c17969326b6537470697d1217538a687488e911ee598c8238cdb2c5a31bc2228b132f6229d49128afd1eaa4ad490b8e1d11ce306c5c68f5311c616549af8e391c6e429c2ac8ec10e1a5fac15d910525ea38a44728a8d3062013c90c877b18625a4c826923b2b323fc485d8df726b6463abd8c8e711d243a447185951c3a4d7c92782bb2f6247a49679560a6bf1dfc9af51e99c3a238c2ca97eb249e47a43e387cd30564a5475e51e991c638742ac85950e1a5fac92792f51c52239475ed8311d7a47a270ece1d249e366c47450bb994a42ea70ec8e71c3a23ccad288e89c3b239c70e95a511d1387692788e72ace38744b684cb11c6165438697eb057643a44748445291e31bc47b8a75244a2bf47aa92b5242e493c70e84cb171a306c7a9904711d2111458988e72ace1324652896d2faa238c38682bb220a43a466d8fd5009e0974b9f86411f4246d4bef8f0319ce4c3476f92b322be43a431f864128ca238c2ca880122de5654408966aa2bf2a348af92c121b62d8c9f2941d2d26537c9248b4b257d457e87488e70c7e1904a3288e9088a) (q (ReplayFast.packedGroup 3 0x19bc7bd535fafd6493c91290e911c6165470e935f0996239c713910111c6165470e8e371c6238e447495613042493c91288e7099643a49af85590e1a5fac76085e31f02144cbc1983128ca493cab38e1d11c6165438690e925ea2004b7487f70fde45bc39387211d0e4fb2760c8e904ba013c2228ec1057612941ec8095283e444cbdb9184a3a323b4455866f0d8e15ac8e853019c7238c471b88e30b2a43a4980963b3041389e7138e2f3061489692792251b3623a2912ceab2449608687488e311ca2004c10522594ea489457e8f55256a485c70e8c1b171a3d4c4718e391c6e429c386859521d25ec4589921f11d2) (ReplayFast.packedGroup 2 0x475956311e2493c75588eea49f493c474930111ea1324b16959311e54c0698088e31c3a156487488f30f661fcc3b3905511ed4c0692793011b3623a2980ce1d21d223a42229301009e474470e88e926021114471870d0b2a493c91288f709965fac9af936f02ca5e7412e94852f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000005000000040000000000000000810008020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000005000000040000000000000000810008020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000005000000040000000000000000810008020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 100, 107, 174, 204, 206, 231, 234] 0x48000005000000040000000000000000810008020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
