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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63cc5d8b3)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xa212422809) (leaf 0x115623444)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x128820)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xcbd9031e)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e604be)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xffdf83ee)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x16f6d729e)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xbcd722e2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x124e42274)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf25dd256)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x15e6b5294)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12589a)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x142854)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x133836)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1568fc)) (leaf 0xba16c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11a804)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xba14426845) (leaf 0x138840)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xeadce252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1488e0)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x123816)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1408d0)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x105e04262)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x17a6ed2a4)) (leaf 0xbe16c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xc4581300)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12c651278)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xfadee25c)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10c175) (leaf 0x1656c3584)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xdfdb836e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x146685508)) (leaf 0x1f63d4798d3))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x110e1a268)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x11018f) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(prev h 51 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc728e3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe75c738c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x150e9a28c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x122814)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x136e664ca)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x102dfe3fa)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x151872)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xc0d7a2f2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xae15429813) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12d82a)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x161ebc576)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdd5b324a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x142e7e4fa)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10de14426)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0x10e18d) (leaf 0x2b3)) (leaf 0xee1cc2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 41 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 26 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xb7d68236)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1398c2)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xee5d53a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x15a6ad292)) (leaf 0x1fa3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x124818)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13be704de)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10960b264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xc7d8830e)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13065927a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12f82e)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1696cb594)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe2dbe24e)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x149e8c288)) (leaf 0x1f63cc718d3))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x11361f26a)) (leaf 0x1b234464889)) (.fork (leaf 0x1a224446889) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8d3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11762726c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x1468dc)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xcdd94242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x134e624c2)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x1508f0)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x11d88a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x126645274)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf45e1258)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x14b866)) (leaf 0x2023fc60881)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xdc5b124a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x141e7c4f6)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10ce12422)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1578fe)) (leaf 0x1a233c2884f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb5d64234)) (leaf 0x114197)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11ee36270)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xecdd2254)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x157ea8290)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xd55a3246)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13ae6e4da)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x107607262)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x17def42a6)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xc658523e)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13d84a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xfbdf03de)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x1686c929a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe0dba372)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x148e8a288)) (leaf 0x1f63dc79873))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x111e1c268)) (leaf 0x1d232463889)) (.fork (leaf 0x16224447889) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 13 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb1d5c2b6)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11ae2e26e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1298a2)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x15369f28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd1d9c244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x103e003fe)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xc2d7e23c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a64d276)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14c8e8)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdedb624c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x145683504)) (leaf 0x1f63dc7a8f3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1348b8)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x2bb)) (leaf 0xf61cc35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 34 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xb9d6c236)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x122e3e272)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf05d9256)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14a8e4)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13e675282)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10a60d264)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13623445883) (leaf 0x184f022aa)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xc9d8c240)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x132e5e27c)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfedf63ea)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x16c6d129c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe3dc024e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14be9028a)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x114621440)) (leaf 0x1121cb)) (.fork (leaf 0x12e25449883) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 49 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 25 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 28 5 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de39c678c7)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1368bc)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x14d693524)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x121892)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1346614c0)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x130830)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1706d929e)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbdd742e6)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x125643484)) (leaf 0x1aa34c62855))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x12c8a8)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x15eeb6294)) (leaf 0x2023fc78881)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xdbdb024a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x14167b284)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10c611266)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x188f0a2ac)) (leaf 0xde1ac2784b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 49 7 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [37, 39, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xb4d62234)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11de34270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12a824)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x156ea6290)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xd45a1246)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13a66d4d8)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x106605262)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x153876)) (leaf 0xf616c1d81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x11f80e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12d653278)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x165ec4586)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe05b9370)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1448d8)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11161b268)) (leaf 0x19231c62889)) (.fork (leaf 0x12223c46889) (leaf 0x1be33c4f88f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb0d5a2b2)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe7dc838e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1478de)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xd0d9a244)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1376674cc)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1035ff3fc)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x176ee62a2)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11e80c)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12964b276)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf7de825a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1626bd578)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12681c)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x144e82286)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x10e615428)) (leaf 0x1111c5)) (.fork (.fork (leaf 0x11518d) (leaf 0x2b7)) (leaf 0x20238440861))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 42 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩,⟨⟨(bitC h 5 1 4 (by decide)),(start h 3 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xb8d6a236)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x121e3c272)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12b826)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15b6af292)) (leaf 0x1f63cc5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xd7da8248)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1418d2)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x109e0c264)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15587a)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x120810)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x13165b27a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfe5f525e)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x14e8ec)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xe35bf24e)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14585a)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x113e2043e)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1a22c448889) (leaf 0x17a2d4568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 2 4 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 7 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 36 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 28 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xd613425843) (leaf 0x117e2826c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0xe6dc638a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14fe9828c)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xced96242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x13666527e)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1025fd3f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x1736df2a0)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xbfd782ee)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13b846)) (leaf 0x1ba35462855))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf55e3258)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1616bb296)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xdcdb224a)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x14267d4f8)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10d613424)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x18c7112ae)) (leaf 0xea1cc2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(prev h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xb6d66234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11fe38270)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xeddd4254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1498e2)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd5da4346)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13b66f4dc)) (leaf 0x1ee39c638a7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1328b4)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x15224444809) (leaf 0x154878)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xc758723e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12f65727a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfcdf225c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x168eca592)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x12789e)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14968b288)) (leaf 0x1ee3cc69873))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x13583a)) (leaf 0x1b232462889)) (.fork (leaf 0x14224446889) (leaf 0x17e2dc4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 10 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb2d5e2ba)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11be3026e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xe9dcc252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1546a128e)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd259d338)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1386694d0)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1318b2)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x152874)) (leaf 0xba16c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xc357f2fc)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13c8c8)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12e82c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x164ec2582)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdf5b736c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x145e84506)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x110619268)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x2bf)) (leaf 0x2023e440879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(start h 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xbbd702de)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13a844)) (leaf 0x1b235469855))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xf15db256)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x15deb4294)) (leaf 0x2023f4768dd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xd9dac248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13f677282)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ae0e264)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x19623445883) (leaf 0x185703604)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f4bc)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xff5f73ec)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14f86e)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe45c124e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14c691520)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x114e22442)) (leaf 0x1a233c6588f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 49 5 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3946a8c5)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb212422809) (leaf 0x13683c)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1288a0)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x121812)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1005f93f0)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x16fed829e)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xbd5732e4)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x125643274)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x12c828)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x15e6b5568)) (leaf 0x2023fc7e881)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xdb5af24a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1428d4)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1338b6)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x1887092ac)) (leaf 0xda1ac2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 22 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 49 6 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb4561234)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1388c0)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xeb5cf252)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1566a5290)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x123896)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a66d280)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x105e04406)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x17aeee2a4)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xc4d82302)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12ce52278)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x165ec4298)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe05b924c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x144858)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x110e1a432)) (leaf 0x1ce33c63847)) (.fork (leaf 0x11318f) (leaf 0x17a2b44e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 13 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc738e3)) (leaf 0x16a2744a815)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x13783e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe7dc8250)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14785e)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x122894)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13766727e)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1035ff260)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0xbe15c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc157b2f4)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x128e4a276)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf75e725a)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1626bd296)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdd5b3364)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1438d6)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10e615266)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x10f18d) (leaf 0x2b5)) (leaf 0xf61cc2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 74 [78, 90, 10] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb8569236)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x12163b272)) (leaf 0x1e635469853))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xeedd63aa)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15aeae292)) (leaf 0x1fe3ec798bb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x124898)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x141852)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10960b414)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x181efc2a8)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc8589310)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x130e5a27a)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12f8ae)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x14e86c)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe2dbe37a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x149e8c516)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x113e2026a)) (leaf 0x1d234464889)) (.fork (leaf 0x1a228448889) (leaf 0x17e2ec4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 36 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xb613425843) (leaf 0x11762744c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe6dc6250)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x14f69728c)) (leaf 0x1fa3d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xce595242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13f84e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x172ede2a0)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xbf57723a)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x126e46274)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf4de2258)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x160eba296)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xdc5b1360)) (leaf 0x34c2d8570a814e28843026)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14267d284)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10d613266)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x18bf102ae)) (leaf 0xba16c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 29 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 15 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 12 5 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xb6565234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11f637270)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xed5d3254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x149862)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd5da4246)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13b66f280)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x132834)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x13224444809) (leaf 0x17e6f52a6)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0xc6d8623e)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13d8ca)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xfc5f13e0)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x168eca29a)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x12781e)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x148e8a512)) (leaf 0x1ee3cc698b3))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x111e1c436)) (leaf 0x1a232462889)) (.fork (leaf 0x1a224447889) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 52 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 14 0 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [123, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb255d2b8)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11b62f26e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe95cb252)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153ea028e)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd1d9c336)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13866927e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x131832)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1776e75cc)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xc357f23c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13c848)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf95eb25a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x164ec2298)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdf5b724c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x145e84286)) (leaf 0x1ee3d4798d3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10fe18268)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x2bd)) (leaf 0x2023c440871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 5 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [122, 123, 105] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(start h 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xba56d236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12363f272)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf0dda256)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x15d6b3294)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xd95ab248)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10a60d418)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x15623445883) (leaf 0x1857032aa)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xca58d240)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f27c)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xff5f725e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x16ced229c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe3dc037e)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14c69128a)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x114e2226a)) (leaf 0x1181cb)) (.fork (leaf 0x13625449883) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 2 7 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 49 4 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 25 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee39c6b8c7)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x116e2626c)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xe65c5250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x14685c)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xcd593242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x134e6227c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1308b0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x150870)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x11d80a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x125e44274)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf3de0258)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x15eeb656a)) (leaf 0x2023fc70881)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xdbdb035e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x141e7c284)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10ce12266)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x15787e)) (leaf 0xf61ac2d84b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 19 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 49 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 26 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 45, 53, 61] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb5563234)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e635270)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12a8a4)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1576a7290)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd4da2246)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13ae6e280)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x106e06262)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1538f6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11f88e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12de54278)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfbdf025c)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14d8ea)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe0dba24c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x148689288)) (leaf 0x1f63dc798d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11161b434)) (leaf 0x1b232463889)) (.fork (leaf 0x14224447889) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 1 4 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11a62d26e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x129822)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x152e9e28e)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd159b244)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x137e6827e)) (leaf 0x1d2394628a5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x176ee65ca)) (leaf 0xee15c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x11e88c)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x129e4c276)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c868)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12689c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x145683286)) (leaf 0x2023c4768d1))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x134838)) (leaf 0x1181c5)) (.fork (.fork (leaf 0x11718d) (leaf 0x2b9)) (leaf 0xde1ac33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 34 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 42 5 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨⟨(bitC h 5 1 5 (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xb956b236)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12263d272)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12b8a6)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14a864)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xd85a9248)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x13de74282)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x109e0c416)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x1558fa)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x120890)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13e8cc)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xfedf625e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x16bed029c)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xe35bf37c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1458da)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11462126a)) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x340580a012223846010) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 2 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 40 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 25 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 28 5 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c728e3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xe75c7250)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x15069928c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xcf597242)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x136e6627e)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x102dfe260)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x173ee02a0)) (leaf 0xde13c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xc05792f0)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13b8c6)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xf5de4258)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x161ebc296)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xdcdb2362)) (leaf 0x1101a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x142e7e284)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x10de14266)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x18ff1862e)) (leaf 0xbe16c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [41, 43, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11b806)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x139842)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x159eac292)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xd65a5348)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13be70280)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x108e0a264)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1548f8)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0xc758730c)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12fe5827a)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x1696cb29a)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xe25bd24e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14968b514)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x10c145) (leaf 0x1358ba)) (leaf 0x1d232462889)) (.fork (leaf 0x16224446889) (leaf 0x1be35c4f897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 48 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 10 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 52 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 5 (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb355f2bc)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11c63126e)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xea5cd252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148860)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd2d9e33a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x140850)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x105603262)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1528f4)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xc3d802fe)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12e8ac)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x102175) (leaf 0x1656c3298)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xdfdb824c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x146685286)) (leaf 0x1f63d4798e3))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x110619430)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x63e)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(finish h)⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xbc5712e0)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a8c4)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xf1ddc256)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x15deb4566)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12581a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13f6774ec)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10ae0e41a)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15687c)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xcb58f240)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e6027c)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xffdf825e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14f8ee)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe45c1380)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14ce9228a)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11562326a)) (leaf 0x1a233c6388f)) (.fork (leaf 0x13a2644a893) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 49 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x195a6c9c25704a6339a6c8c763041e34fa6c7c23b047e33aa6c6cbcf17bd34de69b8a3a9b1734dc51c4d899a6e28da6c3cd371469361669b8a329a1f343c4a74d839a1e25326c0cd0f129535fe68789489afb343c4a34d1b9a3625026bdcd1b127d35e668d893c9aef346c49d4d759a3624e2686cd0d124535ce68689209ae3343448f4d6f9a1a24726b6cd0d123535ae69889129ad3346445d4d679a3222e26b2cd19116d358e68c88b49ac3349444c4d1f9a3e22226afcd1f110d3486690887a9a2b348443c4d2b90d634ac68a885c9abb34ac42c4d5b8ea20f7a6acc74d079d355e3a683cc9aab1d3c0fd4d538e9607b26a8c74b0219353e3a5806c9a9b1d3c0234d4b85aa1d8a6a4c5cf0ec9351e38884110a8d351639085e10d61350e3aa807f05de038a6a0c6330ec60b9c15d4d3f85960af269ec26119cd34ee24a84970ee534e652685e3149d34de5178cf5146134d60a2875897fb1d540718bfd01cd30161118c05045534ce44888931a23104c3ad4d0b884a020c3ae4d0d922e33cc48c4d1b926a24dc68bc759023a13243ae4d13924a1eac4934d0f928633ec4a24d1d889202e43af4d2f9206240446a87a711ad34a647580db11d934c669888fd11d623b46918d311a4e346447e8d29115622ec4668d311a32349447e8d2911fe238c47288d511ae232445c8d2f1151348e45f87a3118134a647688eb11421e544514d319a6234a468c88bd1a4e22bc691889f1a3e223c68e8d0f1a26345c68d8d0d1a162f745ed881e9a17342c4164d0d9a1a20ea68dcd1b1089345e68b88529a27344c4314d0f9a1e21ca68ecd1d110134a668c8d271a4a347c69088d111a622fc46088bb115622b445088a31136222443d8d291a2a344442d885d10ae212c63888489a5321ac432886701ba34a2698cd191a4e349447388e911aa235c69688cd117622b4697c89911221e444494d2d91ae235445f879f118134ae695884719de2122695cd11109534a623687549a3322c467c88b29a4f3494691889c9a4b34946938d191a2a3444436886f10ce216c42e8857109631bc4244d279a4221f2692cd1f1115348e6918d211a3a21fa691cd1f1119348643a8cf710ed347e4418cf1110934766878d1910e1343e6898d0f10c1344e68b8d1310a1345e68d8d171085346e68d8d1d17b62f6440e4d1d9a1620aa68dcd0d107134666878d1510bd343e6898d0f109d344e68b8d131081345e68b8d1917b22f5c40d4d199a1620a268bcd0d106d34566878d111099343e6898d0f107d344e6898d1517ae2f5440c4d159a16209a689cd0d10693446687883d1a22344c5e98bd11029344e68588229a2334344184d0f9a1e34445ea8bd3102d344668588249a1f20cc686c74f105d342e3a588209a1300243f0800a9a0f00243ef800a9a0b00243ee800a9a0700243ed800a9a0300243ea800a99ff00243dc800a99fb00143c1800699f700143c0800699f300143bf800699ef00143be800699eb00043bd800299e700043bc800299e300043bb800299df00043ba800299db1d443a6876e99d71d3c3a5876c99d31d343a8876a99cf1d2c3a7876899cb002c3a4800899c7002c3a3800899c3002c3a2800899bf002c3a1800899bb1cf40054cdb8e76002a66cc6d70015335e2f9800699ab17c40034cd38bde001a668c5ed000d333e2f58006999b17a40034ccb8bce001a664c5e5000d331e2e28002998b170c0014cc38b82000a660c5bf000532fe2de8002997b16ec0014cbb89c2001a65cc4df000d32de26e8006996b136c0034cb389b2001a658c4d7000d32be26a8006995b134c0034cab89a2001a654c4af0005329e2568002994b12ac0014ca38872001a650c437000d327e21a8006993b10cc0034c9b8862001a64cc42f000d325e2168006992b10ac0034c9387f6000a648c3f90005323e1fa8006991b0fcc0034c8b87e2001a644c3ef000d321e1f68006990b0fac0034c8387d2001a640c3e7000d31fe1f2800698fb0f140014c7b8786000a63cc3c1000531de1df800298eb0ef40014c738776000a638c3b9000531be1db800298db001c1da800498d7001c1d9800498d3001c1d8800498cf001c1d7800498cb001c1d6800498c7001c1d5800498c3000c1d4800098bf000c1d3800098bb000c1d2800098b7000c1d1800098b3000c1d0800098af000c1cf800098ab0e6c0044c53872e0022628c3950011313e1bd8008989b0de40044c4b85e60022624c2030009311e1008004988b07fc0024c4383c60002620c1e1000130fe0ef8008987b07740044c3b83b6002261cc129000930de0938004986b04940024c3382460012618c121000930be08f8004985b04240004c2b820e0002614c1050001309e0818000984b04040004c23812a0012610c0930009307e0488004983b023c0024c1b811a001260cc08b0009305e0448004982b021c0024c13810a0012608c05f0001303e02e8000981b016c0004c0b80b20012604c0570009301e02a8004980b014c0024c0380a20012600c04f00092ffe026800497fb012c0024bfb804e00025fcc02500012fde0028023000d2fd60028021000d2fce002801f000d2fc6002801d000d2fbe002801b000d2fb60028019000d2fae000801700052fa6000801500052f9e000801300052f96000801100052f8e000800f00052f86000800d0005) (ReplayFast.packedGroup 6 0x39e2784c0b50162339a783c7530b3210446da4f058eb2045469a4f038eb204440a88dda9e031cd415d4d4f8ea634446a74eff8eaa074c01f80e29dfb039c3aa4efb8cce19b43b94ef986361f1c18c4ecb9d9621a268fcd1f11e93afe75f8ba29def3afc5d04ef59a3e23da699cd3311293ac675888a49de700c460582249de31d7403f81d31d753bbe54f824115413bb64eb856513b13bae571866515c93ba65fe8cea9dcf088c62382249dcb33f46754ee3942a349c5094ee193ca279c4eb89d913961edc4e14edf8cd21dca76ec5550eb93b6e3b182bb0f3a0b1276cc22b0f0e089a72dce5b07ba1d5276bc3351ad53b563b0824b05960a0a769c14b0eb13b4612582c09a570b043e082ba9ad70c6c3e183129a531d4c06b878701a934b61b98eba9a331cdc1e84d279a4e34640eb87589a3316cc3aa4d278ebe07340e8875d0b6a1d52692c75f03723892698c75f037206b46b3c17d02f6339a6b4c42308ed34363ad85450ff2150268dc75b0e1e343e25b853c9a270a8414e87709d9b3b346898d0f1a3635cc4998d0d1ad2359c6988d251a4e34644898901122a22fc6968d29118222fc48189011122224c06084510ea534a644c88ad1a52230445f89031202228445180d908c61d52694c8bb115222e446788e31a5223e26b3cd67119235ac69788de9ad335ac6978d6911c623ec69889149a2725444ad4ecd92de25b4766895d1a26257a766cd73125e35ec6c18d2192a225626b9cd731a42347c47d8ecd1ad22392690c9111a3e23d447588ed121e240c3d489009a3f3b3447088df1a5a3b3e6b288c49d9b35946b388ca9acb35947668ecf1a3e34847658d2a9d9f34cc44b4ecd9d62229a765cecb0eaa21941ee88669d97219472d88669d93288467f8a229d8f296c67e8a5c9d8b29a453582130ec53b0e7618755162a0bc45894ec3962619fc58a4ec19d821d945b986cd16e93b063ab8b73065e2dd275fc765173e39b45ce4d61977e341c5e04ebd978e34245e44d699ace233c6b48eb11a4e22aa6b3cd671d7a34cc6b04ebd9d6222a2699c8910eb6224c6998dc50ea53aee0c3875c9d731d6c3878eb7897e14f275ac11302a2052a759c75902aa00ec6dd4eb19142342c4514eaf9202240c2548ead894633b2755ca9915562ab454f8aa115261f245454ea98eb2051461881469d4f33b467c8cea9d4b1d9c387851b0e053a8e0fa821703c93a8630a860f199a0f646764e978c2e3a5a74fc75b097e1d6c38785a50a853a7620585469d37150c3ad4e99897e150a719c75305aa0b2c7198db49d2f18746764e958c62101c1fe4e939a2e342c2a981869d231d547358e8f887a10fc6744e8d881a33c431884171be533266658cc90ec23a2440586589d171d9434f88030d413a2632887609d0f14ec3ad4e858492090c6754e83865e3012740c75d031e061c03b8ceb032e06543b84e7f806209241124e7d80ee33aa73dcae315ca384c33787609cf31d9c37d880b0e0534f612e8d3c9cef06443ae4e7586a21d9a739c293188a0a5a738c5090ead39be13687629cdb1c643ad4e6b8eaa11ec7298e69890e33b2733c70d0d0a1c12732c763016e0e2c15f4e6386420c943b84e6186520c5272fc45d0ea5397608c81869cb701143ac4e598146029c6734e5785fa0bec6734e5586460c9c3b84e538eaa11ec64a84769b1f363c1124e518ca61d82727c69b0ec9393625284a70ee5392e36186bf0d7a1b04676849f09421dca724cb570d8a2d62723c66b0ce233b2722c31b0f8a0c52721cc3119d539063af84e50a66161271fcdfb0d7538f65d28377174d38ee3af85af0a5e162271cc59f0b0938de3ac8dbd067638d63d681489c6710343b04e3193162682717c489091637ea711c4c71c4538b63f284809c5703a43aa4e298cb61d82713c2f5066a0c4a712c1ad0ebd388e3918db71c431ad440286b89beb37d43ab4e1f89ca387625a84b09c3711942368dac9c331c846db86b49a072e1c6818b889c2f1ec40d64e158ebe07246f04e1395c60a945724e1181d61d52707c24f06a1383637f88010e09382e3b182bf0f960aea685c0811a161d52704cabd159d381e58f8d01164137fe5d48dfe9c0b1d8c12f82ba9c071f341a94e018ab61d726f5cdeb176537fe6f58bb09bfb1afc35e87729bf71c7c38d87729bf31ccc38f85b10e8132c63ab85091962141a6fbc6b310261ada6faccb7196614126f9c43d07f937c625d8cec9bdf0af43b14ded8eb20ce46dd4deb975a34145d74de98fa60b0a6f3c5350a6633a26eec6371bb937962c388010b1937566ea87529bc71f3c15e4de18ebe05cc6e54ddf9946197a6eec63519d1376e0a687589bb3327c6598cec9baf0aec3b14dd588ae1fc422a4dd3857e1d8a6e8c24b0585373e0d7875e9b9b36dc6a24dcb83561d7a6e4c1b30ebd371e1a787669b8b01a420a87609b871d6408d83351a6936ae10a8daa9b8306cc3da81ae9b7f0a8c14f8cea9b7b1b4c6ddc1470eb136e630788050c2536de348869319d136d622d87529b5f19846d74db38ec60b4c15e8db184d209ac6734daf8cc633b26d6c45f0ea536ae1068ce69b5301e40c34da785fe1d9438b8d9e9b4b03bc0788cea9b471d741b7807d030d36861b7834a9b3f1734360869c9b3b189c3158ce89b370d2c6ccc26704ca339a6cbc2d30ea536563b0865319a2)) (q (ReplayFast.packedGroup 6 0x3b167628a7c9b0f3f5c6c38fd914153f5e7ea8fd713e93f567e98fd513bd3f4e7e78fd313913f3e7e78fd113653f3e6b68fcf134535b66ba8d6d131935d67e68d7512f13f366be8fcd12c9408667880a300ca05c40304ea78492186c31282431d4d37ce31b840519e214a420f8df29c47317462c8e229c3f33cc34785331c3d407e2db83d6a03b1a041ea501b8daa0f8a80cc72d0ba9405e39c84ce9d7f1ce41f04d6183b201ba760c39306bd35961c9810e9ae735cc6b24eb19ae623c47588ec1121135f66b98d7d1ac223ca681cd031d7d3f6e7ed8ebe9fbf340c7ef50159fb63f7a809cb5516c940465a98b64a01f2d545b1500d96a62d8a805cb35168d402659a8b44a00f2c0c68a500595c22bca801cadf15e540065708af09fff2b7c5784ffd957a2b427fdcabf159d3fe654d8aae9fef2a745574ff595362ac27f9ca9d15613fc66b78a869a6f27fc69b4fef940234da7f6c9d513d13fae4e989e89fd327544f54fe7935226f2766cecd13313f9676689969acb23c46be4d739ae635944634d73918623726c6cbb71b1935c65da8d8c9af72edc5dd4d83976a2eea7f1cfe3130134867f1897e9d9b3f8c76689829aff35fc4b34fe39fc634846c18d7b1ae235cc4984fe39afe25aa7f0cd7f12d136365dc8d8c9bd72eac6f54ebf97363afa7efcb991d7d3bde5cb8ef69fbb2e5477b4d0396e2340a7edcb6f1a053b2e5b68eca9d872dac7654d5d96d2357268acb111a29357e5878d5e9c0f2c347038ec31631381e7038b249dc72a3469ccec514f135be5258d6e9aef29246bb4d79948e35e2763ca431b013b166c28ec51d8e290469c8a509d8f3b1c52f4ec59d8a29b269bca111a6d362e5078d8a9b1328346c44ec99412361a6c2cfd91b0a3b245038ee3142d3b267648a249fb327c47ebc9db1fab27147e9c9af1fa3267c7e7c9891adb25d46bacfcd12c135f64838eb09f9b3b047e68d7d1aea24a44828d6c9f9b25444a94ec191de358646188d89ac7215c6b14ebd90aa358a6c6cd8d1d7a35845e24ebd9d7a2f326c6cd8d1d8235845e14ec19d7a2f2a681cd03170a3b045bd4d039a062e3a765cecb17063b045bc4ecb9a062e326aecd5d17023b045bb4d5d9a062e2a68acd151d862c7268ace071651357e6af8ec31635357e7038b269a6734cc7618b169a67381c5914d6f9ade34cc69c8a589a673b1c5334d6f9d8a29d26bbcd771ade34e452b4d6f9d8e29926bbcec514e535e66bc8d771a7229526bbcec714c535e67628a709b0336046bc8d3914a535e67638a609b033b145374d379a6e36047718a1e9b033b245164d8b9b1636047718a1c9b033b245154d899b1236047718a1a9b033b245144d879b0e36047718a189b033b245134d7f9afe36046b8892d1af135fe4a889569d633ac46bf8d771ade24aa758c95112a9358e6b18eb11a66357c68a8d5d1d953f2e260875a9f930f2c01a87529f8f1a2c3b24fc596fa1b4c5bf4fc39612352c5834fc18cfe0bc43aa4c09980203c460480f70ea608946a5845a9b371d9c1b58d9a9dbf33cc08a810a9cf72b8c5728e7b1dbd3efe678840307f93ef63b1826305ce34aa7ddc54b0a921ac2751ccf51d453ee6678809900f2018274accf11d2938766798e1c9c9733c403e80609ccf399c3b34e4d8d7a1afc7268e4a9a03340433386829f6f19fc7024df999e237ca684cd091bf13ed63b3870f0d1a1bf27d9c2970f7e0a627d8c29b0f260a527d7c75308b21fa46d64fad8eb615143f585429bcb37943af4fab99f2025a7d4c3530ecd3e9e1a587669f4b0d543b34fa38ab21d727d0c5410eb53e7e29f875a9f3b155c3ae4f9b99fe16e27ccc50d0ead3e5e13d87609f2b33d42e34f938d3a1d92682cd050e5d3e4667e85f49a0f341c1cc4f8f858a1d8a7c6c2c30ec53e2e16087629f13115c3a94f8788aa1d4a7c2c4590ea53e0e2c4875e9f0316143af4f7f99f210ea7bec6550ec13dee68b875109953de667a81e49eef342c3a884269eeb195c3b04f7399ee0fda7b8cd010d053dbe679810a9edb09f43b04f6b84fe1d827b4c2830ec13d9e14087609ecb33ec2714f6399e201827b0c0d10ea53d7e06987529ebb33bc0144f5b82921d627acccfd04093d5e09b87569eab04e43ab4f5382761d5a7a8ccf309613d3e0c5875c9e9b06343ae4f4b83121d727a4c18f0eb93d1e34f87649e8b1a843b24f438a0a1d5a7a0c50b0ead3cfe28387569e7b1a8c3b24f3b9a0e1cfa79cc6ff0ecd3cde38187669e6b162c3af4f338a7a1d6a798c6990ec93cbe38287669e5b1c043b34f2b8dfa1d9a794c0e50ea93c9e07187549e4b0d343b34f2383621d7a6e0cdc10ebd3c8623e87549e3f33c41fe4f1d89021d5278dc4770ea93c6623f87549e2f11e43aa4f138b1a1d7a767c47b0ea93c562c1875e9deb34241ce4d719ae23bd4485890d120624046978f151dea242c697890112062434246875511da23c446d8ecf117e34744604f158ea603cc47588f111b63b3c691c8bf1182347e05687629deb3bd468f88ed11d6348c68f88eb1e2a3bd47898ecf11ba230c6b18eb11a66357c68a8ecb1aba21543c488569e2b347c4758ef50ea6235c46d8f131d9d348e46a88db1a463b3a789c8bf01422302720c75f0b3e3902788c2971b7e0a8414e816102c61dc2787c1350ead3c3610b821b19cd3c2e3b387230a5e) (ReplayFast.packedGroup 6 0x3f7a765cfc51d953b0e7e28ec2a0173af480550099d7a40226afcfc31abd34567e18b051a2945fe75e8b30a2fb3af4599517b888a111c6744dc98a461d7c28d875d039237243d28f22a2f33b844d589b4a2ef15a42b38ceca2eb0b8c6eb51738ac234328b8cced20c6176435b516f8da60c4a8b6c62f0c6233a28b5c335022e34d2738c72322131c348844c49a2ce31246754f998eae3e643fb8e70a2d32a7c7538aa0a2cf0aa415887709b8b37143ad5165841608446734ed18ec60b3c7685163850e0a2475d4d2b9a561d8a8b0c903091a2402691c8bf1182348c2218752a1fb1d845618e1321f9457e3ae837302363d2a8aed0630d0a38828adc763071636428acc75f0a5e1d7c71d85af0ffa160a8abc68520c63d128aaccc7226233a28a9c75f22a30724791514f9c922d7a8a6c5cd19d9452e3ab83c70b463cfa8a4d1371ac625cc6b64d1186520c543eb83169a93352413c8d111ca1451e1948318a28b046c7694dc98a36148c3ae8175039237226e8c763059e37428a1c98521e6144c3ab51419bd63f746ff9132a27f14743ad513d8ec6083c1698de39bc6374a766c5970eb544c63b2870d2277172c7274fe59ac63f9489d8971227244c4766513b9a423b3289cd0f312b93af65958fc71659358e49287651f96249a89bd1371ac63f2475e51378eae3af401b8d62a26b446c3a95133977a3632898cd7f1fc5439e3af809d039e439a897c7630156433a7d8c1f3053e3ec2896c90301e6240288ad1150d71433e867876298e331c46378f1aa2573c846408f1a9f3b1d7420c8f9ca25312242458772a24f1d5424284191e3941c63b08d4908223942714c7e91c51447688e87e720e144963aa8ced07b239aa891c755090a10647905121805600e47ae511f866a0c7a6fcc41d1bf141c63ad855f20e144763ad855f097a3a6a659cf3319663e8285dc75b0b4642ea88dc2dd0cee1d8288cc02f1eb9445e2ee8ce8a22b333435851138922123c3b951118ebe06e46e7510f8ec60864886c2e31db5442e1ec8759039e1d52866cab9159a2b6c8665107a20e1d72884c6851e71441e3918fa2a20b1d7c0e48dcaa207084410590eaa20326140b28986a1ff25cc6c350fd958e3ac656b8ae89a5f1d6c7cf87f51f4135ce6b98d2f1d6143ee53f8a92a1f326142888986a1ef168c6a350f596ae1b1c5ac50f3930a05644c350f195c60ad457250ef967a2d32876c75500fe3c9a64dc9ad1369391e5718e4715c9328e6518c9b1ee932767148c9d1ca143ae0b7817119cd43a62598ce8a1cf1d7c0dc8dcea1cb32b465d8df6a1c7275c2b389d8a19b401481a900715fe40246af90cca1b7157486d4fa38eba157c7d150e19206240407c80fb19d5437e7a88ce8a1bb32d474d50db8ac61dca86ccadb15d9435e10c90aea1ab28f484c8a3ea1a71d7c0e78dcaa1a31d8c05582d31bde08441058d669bc3072c6f050cf859e37ba644cf3f19123d02866d00d1666431c865cb4121932d3c5af50c7a02a3b0c6f58fdd1b0637fc6b850c5897e3d0a861c56119d93dfe2b08f7ea18326d44e550bf88123c7a85ec33506253e762b08f9ca17712e479950b9880a3c7a85bce4f196a3cf285acf1d0fde3b3a859c755090a106c79050b18ea610442d18f88a15f0ce418950ad8eba0dcc08d8ef0a1571d5405b81cb1e4d42a66768cd7199e3cc2853cf3319363a6a852c6230c3e1dca851c76506521d5c25f86cd1e8941ae835875c9c6705fc0c18d349b2f365c16984851c6542867d3909f86de1d7284ec0a50152339a84dc6d3062d42666a481eb0ec1425e36983390c154256194803304453d3e7a787ad1e99424e0bc8177206d3e8e2628fa2a1231b4c18b508f8eae3b9c8238f56a11b1734798508b9f8e0c52844c0ff01fa1dc278acf150ffa3e0a843c7531c9a418c1e48faea10b342c03f8f1aa1071d943b98dfd0d923d1a840c2e7013e0b1a83fc5ad0b6237f283ece531d9e3234831507b9c4e1d6283cc4e709ca33a264fc4fb09fa393a7cdcca119463e6a741cc051d061b343ab50439e12410a64bcc97193e3c8270ec4e51c3941de3a9840d090a36d283ac4bd19d941ce7a28cd31c9d41c625e8f9ea0df1a1c3448ce8a0db1d842078fa119463dd2835c4190ac2380670087fb1f3941a60559040a0cf056c0b08dbea0cb05bc76f50638d821b0c6764fbf882e3efa830cfc705ea1d943878f2aa0bf34443a94e779a4e07247c14f498eba3d243cb8e769c6b1d6471a8dbaa0bb083c054903aa0b71c8c3ae5059838e07543b850578b5a164c6f2505583ce3de2829c76706de3e9c828c17902ee339a827c5ad0b223e0a826c15102aa36fa825c1b903823e0a824c1151edd411e0a8815519d5411605b904385ce0b1a820c1c9037206d2736ce6d0ec940fe3ae811103323d3a81ec6850ec940ee0168f5ca073112c78f5037843a087c6734cc78d1a1a3c6744cc39986331c358503595da2bbc7098ad715822b1a819cb3b169534ce5978b0b1a6540c65738af8a05f2b1456c502d958a2b52815caa3156d3b167628a8ea05329ec5474ec794f62a52764cec91d8d409e4ee89f2a04b27744fc50239f9e271a7e8c9b1138d3f664d889cc9adb35b44d04fcd9f9a25f26c2c96312f936067e689769b0f258c4bb4ee39a723b8c5524d399d8a34e45484ec59d8a361c6c08d851489))) (q (q (ReplayFast.packedGroup 6 0x33b2938c75324df11043aa526d8a4a1d6a935c44b089a33a2934c15702a61dc2933c4071e3d49967e08f8ea4c73f0433d8dd7016e1d52930c75505ce2ff290bc75b0e22168c2939216a4bf2b2c5af8adb169e2bb490791c4a4bb1d8c12582e324b9385e3af80ab03721d7c70b8dce9eeb352c7ba525d8ec6081c9264de19bc21d7a92dc4410b1d49665748aeb1dd62b4c8164c838eae0f24641525784c61d8a92ac5cd1c51320e6418f98a4a71544358525185963e3a927c2d10ee149361658f8e9cbf397c3a9524b8c86393a924c0ab2279397e20684851cbd491e3b2870d20c6455c8da84bb2299491617b82f92415490e5ad8ecaa483309c905523f82ba058c6df4fe9878e36b286bc38b21ad3fb67f68fe913ae27644e789c30f6e270291ec3871cae3e9a91dc7650e1e393a6b7c75b0e1e429a805cbe517d634f40fa82e3052535e69198f80a2fb1d544758d231ae541f66468c851e3141fe3aa907f20f93ba63aa8d3d05ce39cc7745007a00e45f268acd1522f9402668a90089b1336246bc4d219a42264a7f1cfe3132945f68be900aa1ab45f45a14e079c0e2b9c57e4d779aee43546b78a88a47335dc542517f9aee2a0a703ce0722fd357e5808d5ea41702ec90552379a3e110c3aa5235a46a1d6c2d381c10ea548d63ab85a50eb548ce68f844f0ea942a63ad87650eae12fc36690a71e823a6c6478cb72151481e6329206a17f317485f5157a2ae1d928aad1550ec941b6836875a984b097c3b151878652461a7dac7670a463ed2614cc29184948c63b182e3040e3e32884d1090ecd39c67388766a23b44743ad50d18f6a4342917c4410b5a122476750a18a461d9c29285172141413e827875ea07314842049038a0af415c3af503b842a40ea6cfcd9f0ec948b6736835ca313083417b9188a457186c74286251d7947668ec875e9e2b3c543af52298a3e12cc2728f509aa742646a952279b8a1d2c0355225a1321d342e85143a286261a6c2cfe11b09488e5f98bed1b7d48860e5875c9e5f1c84797521f8e223cb290ec2f705f2339a90dc5231e55486668291289ef3395c7bc521789663cca90ac7670c521c8488452138eb61044908c5a31d71483e57f8d5ea40f481c3b2520d865a341a905c0bd19cd48267e48222a40f418c25e8f92a40b12dc7a852038d82176c35a52018ece0e2473a4f718ce63dc28ffcd271b9547963ad91e51e65347605780b319cd347e68f8d1d0ea538ae3aa8efd0f1a38aa8f6d007201147ae8f591ed0ee147f66ba8d6d1c6243cc4b851fb95d247e68bf8afb1c0d47de07a848d0ea93d3e7a7875ca3eb1d4c6da87e31cbd32e665c8ceca3e72fd45f989031202438407a875322c21d528f8c765166e2cf45a89013202a37ac8998dff1fba453e8a78ec2a3df1c5479d51ed953e091c55051eb9542091454f4d33953e1f245505031a06234ca7d4c7671e4a1f447d451c3a3861d628f4c0f309461d4a8f3c75503963bf285fcd9d217d47963ff8e86a3c71d744e08eed23c3272c4f051df817640da6bfc75311ae35fa865d17d21953ad675a8758a3bb1d943879156a3ab2f8410a802d23a9476e01682229dc3279c77089c113954766791879b1b95475e3908e66a3ab339c72c8f5c9cbb1d741b98e5ca3a7275c8bb89d8a3a31d5c0dc8f56a39f089c3dd8224a39b05ac0b68770a39701ec7b151c98132026c6734ef39dce3bcc67551c795da2d7c57f8b4f1abe47168be8b40a3870ce469a51c18f763daa8dfcf270f323ca28dec5971e6546ee14b87bd052938e63af90791c7146c662d8c5723621d7a8dcc5af1db946be8d78764a36f01fc14b51b58eca1c3434291aea36735840f7505f8b3210447c44dc59b8a417a8d4c757065246a28d8c59720f23e028d7cf930fee3cf28d6c52f0e461c1a8d5ccf7055e33aa8d4c0331e1d363e1048d8ea34f1c4479951a58bbe3e528d1c70f0e0d3d6e3ac8f5b0f1a3b4a8d0d197214d467e16d9094a0b742642e58f96984b309476f905aa327464c3ad519d8d0a1c843834c01980e30047aa519b9f06349c6ed51999f963d528cbc5970b3a3d5a8cac07f1e51464e2918eb89f973f2c3b251918ec60e146c84f5f95162aa453b9028a27f44fc0ba875c98373d8460d8f5ea2231d7c1c580ab2221463e3b381731b4139a62428e68986b3c3c61a8f56a31b1d5476787ed1e31462e0f4822aa31309340fb9054a30f1d5c3b284bf0d9a3cfa8c2c6cd04120c5a6bfcd731afa44b447550cd8ec6364c8674ebd99f633b26e8c7631ba21f1c76850c78ec21c448384e298ec238a47be4fc58eca3f145a89013229e431a7e1cfc51f863af45568abb154e43326b1cd6312e61d643ab895f21e635fc4bd898e9fab3f148634fdb9f8a3f6a803cfc3200d34ce75e8fc31a6535767e28d5c9c0f3f0c7034fe19ac63f82764d0d51d9135e686a8d78a26f358c89b8fd513f135de86a8d769fe343547f84d219ac634828c1cd631afd3f3689b8d631f993f8e6b18fe29a73358c86a91371a713b1689b8d6321aa3b12811cd63226e408a7e9cd63226e3f4a771d1371ac643547718ab69b0344dc6b18d809faf358c89b8fd6a30344dc6b18fd513e535b66b191371ad935d66b191371ae935f66b191371af935ce6b191371ae53f3e6b191371f9e27327f3cfe51fcd40567e290149a073f146814fdf9f8a) (ReplayFast.packedGroup 6 0x3f2c7b75373a61a33aa9b8c67d0cf237f29b1c0c926c54dbe83b8ceca6db43c4675936b95c60abc572536998ce31ac9ab5367a24644929b2cc6722494d8e0638f0ea4872d7c5a69243228146ae5718ae521e246ac723536198ca31a49ab535f8eca319463484bd22ad4bee3b285cd25f54d762e585dd1f29399e1bb836f1ccd33366669346a6b7345c6ed4f1d98d631a47348f1d0fca448a9acc7ef1e394d5e83186bb1c4217642628ceca6ab1314710535399f233b29a8c24b1b214d3e7d78fc9264f4c9c6da5175a4ae45d29a5d34b0ebd4d3691a8faea69706dc0e18f22a6933f2c7a953478c221f9430a4df98a3237e27fdc61b19d938f63af81b7038a373a762ce131581436e2b0855f21b618646764fdd9fba37fa990d3210ec5348e12f910e9ccb1d8c1738e64a6134c2469188d50ea61d5447591611d8949f693e8e3d1ff544ce71e9132a02738f480951fda612348c8fe4d37a4fa38f469b51f19c7a47c27e2ce3d1f893f0e93e8e3d1f8545269848d2322913f5671e8fd4a05749f481551379a464c2489b4ffda4fa3ff2704d27d1c113f366918fcca047348c98490229fa7348c9848fd29dc7348c93e93091dc536066918d809faf348c9848fd6a303348c98491809adb348c9848d6c9aeb348c6ba4d739a4635ca718d3091c613f3e9848d231f9d3f9e9848fe69fcb4c247f289a9137d37ae71e8dea9bff38f46ff5345a4fa2ae29a1d309134d4d0698489a4a67f49f455d52f9a5f208aa99ec4110b324ca46438f88a653166478393291f5d4cee7168f20a67319ec1ed860aa66f178435d53358ece3e943d98f24a667365498553319bde1e847c752f9a2364be2997c2eb016e375a861c55f21854cb60398f28a65710442cc84411cd236b478393299f924c9e88d8222a64b00bc7ae4cb599763a1c65a8cab25a14c8e7848dd6a6430b9c702531f8eaa110433d90b3224932ee6568cbb0d6d4c7616990949a734c2493e8d231a7240ac9888ee2a28338f47ef9140a637278c4d68fd0a6334c246918d811c6244e46b65025a04a49fa98bc7670e1e486a98ac2ed1de94c4e603814ea62334cc5454e3d9c7a2e943958ba69c7b38f43ae530f93a23b82689cd27034a3e0a91fd067247e344a86eccbb21b94c362b2819d0eb9376629c8f071f12321c6ec50e9878e43a2985cf331bb23e82984c99b227e2672983c329062945e63ae89c3139e45e2982c76301560b4c6f752e18ec23b6c7c787531a964b82976c76305a64bb2981c0311b1d4c061738754a5ff47145a752fd98d6319c8318764a3b70b6c8ed52fb8eca1b0479e5027a04e3b227e4cfc9006e1d5a810c07d04a2408268ec75f039634746e552f9806e3e22818d02d20614bde3b286c1235d4bd614c87970535347e3af838b1a3d4bce4eb819913b13e2e3b18f8d0f8e3e2a978d0630ec94a463af838b25214bbe3b182eb013e374a976c76305d64bae04f8f8ca5d31d8c1c4912ea5cf0cac18b52e586de3bc2936d11b1f1d347e3af80b7220935fe691875511d645846ba4d7d9a4635f46bf4d23917e23046918d1f0ea94a5e4db89cb252d44fe89f926d0ebd383e1b78e0ea50f01fc94352e3a2fe2a5a970c4111d114b7e04f8f8aa5bb339c96dc07d05254b6628f852119d14b5e3b1838524b935f66be8d7322c223b296ac329062d4b4e3b18f8f0f4a3e32968c6b7100e1ae2927c2c9249d3af6157866b1d793ece15180751f654b3e7e591e4a59b2a7c7428aa0a5972aac7558a9f15424a6453f861b23a64b2693f89e113ed4b1e54f92c5a4562a82961c24d19cd4b0661c8ceaa4bf43f48fc4d8b9b7e3ec414b807519d53626118822f044d4aee3b08411257549fe93f8d889a6f49fc7f689d11a6e27947f889fb1ff2362c704917f1ffe2a5c8f68aab201a2aec92f8fd49d9349fc76452bfa4fe362a7f7d27f1fdd4af693f8d369a7349fc69c4ec5a4fe3b12771d27f1dc54aee3b087111ca14ae63849128a56f0dcc9404e5d9cba05bc3ae52b586e601dc14a4ebd9d7a33aa959d2b322ee157c7a452b399da45dc2b08f48985f30c46178f52a56302fc6f75013969243545a78fc520262cf47ea8b391c922d7a90bc75b0822485a957c75f0392372a7aec0b5007e3d72956c35906b649a2683c35b1a0d4aae8398cbb19d94aa66078c111d75306614d8c1905254a9e1b583751e6d432e3b387110c523ce27fdca7f15323aac7f98abb1ff62b2c7ff8adb23da2bb4806920f21963f52899cac715ba40148f6900d202a37ac8998dff1fba3b0c5af8b4f238a483c5769035254b3bac5694c9b93ca3b847768c9aa54745dc3ad52a186563a2a94fc32906294a463af91530f364412949d293101e4a4294ec9850a2a261a94dd0e30eb54a6654f862515414a5e4f189ab1fa14a561958f309973322465c8f40a527192c3248f30a523192c3248e4ea51f1ac440786b2a51b1d6c20485291e6530ce3ae81cb1e9a30cc75d528b88223e1a92ac7610cc24952722c3291c894a269098752a50f072c75d52858a4e14a46744f51898e3d42941c7590392370a72fc7531cbe1f8c83b528180fe0b9c1494d018942340293fca05246a280a7f1cfe312e625ea93ecab524ae2aca93dc75b0e1e3cca86fccc721bd49e61c28255219d49de7989275901e393a846c7650e2e15842af9063211a33b2939c4930932)) (q (ReplayFast.packedGroup 6 0x37ac6c1533fa67e3ff2a24d33f15994d0e99f8aca9a4334849a14fe39fc64d0a95fc9fd257d4d064c89340a88f1cac1bb875ca177365485d4e2d9c5a1d529a7d34f0ea5376629b8dd89f3f097ca0453e5a7ca1d8a697cd2f1f3d48f691e8766a4ff49fc3b152dfa5be1d8a9fbd3f70ebd3c9e7938754a72f4e5c3a952218a4648829a8d3510ec54d76343935ca5cb4b943ae4e0f9c1e1d9a93cd2790ec54a4e9498764a5630e44958520798d2481a85fcc57217d51160e487589b9344fc6e45443a7d217daa13d4270ebd508ea1187629bf310146fc5331a6621d8a689d2331a2534063398d00985330ac614516ba2d61d62917d22f0ea938762958689098e38726a6ce5b1a9935467e58d509d8b3b1487e4ec9a38a47c2a15d42b1d914f5e5638add15da40bc9eb53eb938645e494b89fb13ee4afc9f55345898e46e26e0c9031202370487053e1a2fe3f449f051b98eba108c8dc52d18d86130c968532584224c929c1c75d0eaa0b9c03f93831dfe41429bdd37b2689510612f93e4a7071d541739382a87f16bc89553838eba1d540e9807f27064b92a1ec7550b5e4c7a8f7c67523dd46068c08ec8a5f34be43a94f918b4216546fe532d994a12f47bd51f78eaa47dc9964dd3897a14f26f4cd4b1bd2374a7fdcffb1f2150ee3b1825f25bd4be697c8226a87327848125421a8424a5aa1bcd4b044600bc6d8937e9f2336bc8318f9119d949fe12a8d3ea26f44dc93f505fa0be1d4aa1ac75508461ca48918f212256418c96886bb098a176c734543398ee33a29acc7551cd24d6473554319ffe2b6c8f68aed285f483c864cb490eca2cdc72490c8a85b38c47ec542b9356460277bd1c5167a2d3c5a68b5f16b63b0c77b4f918bb617347c84eb19d62357a7aacf530f0a3d526b1cd63268150a65549344a84f11042d793f6a84b19cc783542384be0e249e75421a83227826b0cd6106c148ae3ac897321e634e2873c76304960b2c7c6517da2fa35f487388d49bff240c07b8900a7df240c48093ef21c13bde6818d5d1bd63bdc6bd8dff1b193b8e53b902b1dc62a7c5508903120247cc249922aa83f073c0da5039883a40e2a0ec9031202126c24e8dfaa22b430c2a585492229506e8358fa319d9350e6a18754a8333bb44e14dc199fa49ca8ecc75f23b237040538d66a82f46fc3aa53a5a74a1d5266bc5d919ae1aea836c5d920d950564eb89d926e706649b951fd91aa1d4c4af87570eaa23ac8b091fca8271b042ec86baa0eb41d474552eb85ce4baaa08d207280a3f0a8dfc07f03a646faa07cc6d18ce31ac8b8540d93ae27648e9819d03323b9296fc2e725bd4d260a99348a81743545a75409a46611049808d2a9ab7396c6ad53cfa79e1d8aa03ca9f0c3e2a82a02ca9f15424a647fd4f5f87b246329c2d3851f114fb64af87570eb225cc87993ec9a4b1d7c72c8d249a674d146998f5ea8071d7c0558d24a8034af47f893bc999b2b8c57282ab05661dc266bccd719994ffe9078ebd15d94ff63b18f0926414fee4fd92bea7f30b9c05b8d3d1a554fde28b85991f0538b69b38e691c594fd64c79340a5bb34f496e53f38476462a96dc26725b54fc655393449a87074c6a153ef99f649ca69dcd3b20c54fb66c38e30a7d745fc93f927ca21b44343b153e984261d8a8e6cae315ca4db415982ab23993d6611d8f58a7cf045477853e585ce3c2469553d7a41e2ba49eb51cb9e12472a9f1ca971fe6382453b8ad314fe49f45498ae315ca3f0c33892c5153d4f86812927ca58b2a5c7f98e0914ee2b4c53f927d152643c49628fc2a7bf2b4c8b491ab27772aac7ff933f23da2b2c8068adb27754f7671889b6a7b701dc7a74d559ce60a4c2f18d54a7b31d5447591611f9d4f5e8fc9012a7ab38c47e853d384964f466df8e7c9d7b2b8c57290f11d794f3e17380b71a553c7620c8f1ca49f0acc92753cd9dee37fa9e5d029258e40aa9e4ca8115253af63388ebca78f092c96953c59fa2409a9e1cad727832a9c9a28ac6a77f418c35b53bd95a6273c64d89fb257e45fc4e589e11fee2a5c4fb8aab24fe4cfc53f8ffd15263f0a98dc9b726354eee8e38fd4a77333f4757531b9382478c4e5931a9cfb0a6c14b81f11cf94ede54989cb276b4b2453f53b393ee49fa9d8ce31136e272a9d7c8d50ea61d54475916120454eb603f8efea75708ac3c582289faf3f5c7644f27816201ec79350c9a01a47148648fd49bc7378c3b153a996ae1b145ac53a78ec6027c89e4ec595922b5c92c8ec515d14d260de8f56a07700fc04d903a9f3f3e847cf923526913afe75f83d2a74b01fc8df53a399d24e8620f9038a73f40a4815506d8c364d1a90dc7670e22486a7d5c19b1f553ade3ad87171d6d4c364eb930d13b130ee6e58c3b1c4948863af913f0a3648846e550bb8eb6168c85d906d19d94e769bf87cf1ba54e6e1e3916ca50f4a1c3ae5399953e429455053978792121c7d7539584be0b4c8405393818e088a9c3d361270d4e467e08dd2a71f02dc990538d999e3a22869c75f016e434a6d0c25f1b414e2e7348faea4cf14b49335389897e47926f0c0b71bc14da63fd9368a70f4da49b35385990e36d29c1c1431e4d4e063ad84111a35343e20887171a1d4dfe88d8deea6fb359c7d352678842499a9bdd169154d4de67e082e726cd374e88d8dd2a6ef3b2c8a053759a2e) (ReplayFast.packedGroup 6 0x1d8c4b983390eae43cc4af9309222223546be93ed0eba3bb43af93cf0eaa4f1494c941aa0570d246e553098eba3bb43ab90f312be25cc19c83350ebe073c3aa88eb20d635cca0293ed278b460c4bd93f50eba27047f189bb139e326c7f28fed13de4fec7f78a8b1ff24a5c9d99239152e2aac99f8ad315ee1d7c4d593c515022a4c9f8944915b6401481a920f24923454984902b202547f6545875d1382257c8c18fe31376273c64d8fe51fda27bc9fd8fef1ff21d6c4d589b523c64ecc91c8a9715564cfc57b8ad30ebe3f0c54993cf23fa2a02a3ec38b0ec5500e9958752a47b069c05e923ca1a31d7c3b1838921a2500aa3dc38726361d8aa3cce6d223947f68fe93c4a8ef0b4c9985475841e4e52a39cc631c8d48c61699230a8e333cc905546f936a478aa36c52f1e7151ae3b3851b219551a6173809f1f154f164e093c50eb93636107929e9bd737ac6c653e3a86e1d927fdce5b212d507e6b3941ea7af44fc2918fa6987730ec3ad545f9cda1c4499a52cf8eb6033496751d5a07636caa33c25f28cd362620e8f1aa8334094a0c91369d4f16646864ee18bc61784940546785ce34c29c7d38f0ec5507e04e941ea88b1d7c9058e1498f7083c983533da4722a5a7dcc1791f7130ee20885991965518e8049462a5f3512499f94309a630dbc8db51d19cda1c347d454378eae50dca328762a7cf1d741b7817727cd4796208859923c9512e7ec9420a59f033c2088599259e3c3aa32c20f263950dea1b94650eae0ca4369944b0ea61d8c107875b0e2e10442cc91d11a620bec17e935d0eb23e7c9fe932925f21d54243848520da33b425e91d90eba0dbc7998e87227e4b648bb8cef1e9e01f472b51d98a2e430c2a34d318eae512c3b1820f260d474619c8758a86f1d5c194944b0ebe50dc01991d11a624762a1bc75b0e2e1d5c3af89ef28ca2d9c1948a770da6512c4af91831fc63f943a988d5082235f46c2876315ee083c98d8d11253e49fc7e382fb05fa26ac724935d286e26e46ca8fed1af630ec3b1820f0ebe05cc1a48b9318a930ee61d8e25267a31ec3a982fd05f6104438b875f1c4a372c91a933d0eaa3a3c25b91e5288a1d7263dd2350eaa47f46bf8c7b1b6a4be4a3090772682121c73494672616418c67d84bd13a23b848f28e8727f61d744e18cad1d4e45fc6c486ef0d7134c66988758a3b31d7c0dc929f041a476409f8758a67b1d8c10793fc98f70ce43ac531b841e02ec05e8e57253d51963ab83290da6512c9f4875b0e2e51947e382fb0fae0bf498d834906820d1c3b1931d0ea6104463d85230b324cf47cf8762a67b4ca499e911b286e088c7c79331005e3f043aa8e57090e12146b8875d0eb214f425e8e6922e2504c68b86e91cee4aa299ec75327d24cf48ea4d718eaa1c8c9b485af26c24d9a99bc721266d31ee9f48763263a1d4c208871706521d7c905927f286e389495d8d95246a172c63d8db51f1231d46439285261531ee20893e918f64a1468d8e8f27fa1d526c1cd831ae14c6ea3287d71c922cdc5a482fd05f63f1c3ad871727d22d9c3ab832914ee512c4af91831fc63f945c9931b0ec62bdc98e875311aa35f46c2945f27d21d5c3b1931d0eb64c6c3a98599082251943eb82fd05f63f1c38b83290da6512c2f093d7223650dc9d592331e124ca43aa8487090a32d47fd53d78ea610443b1871727d24f5c7cf8762a7af417c99e93d6a8bf2b4ca2f93fd1f3e2a2c3aa91fd1afe4ca42429341090e26ec4db8fed13a23b847f891d5286e482c4f693fb22fe2a5c7f9875912e643cc9ec942125964ecc99f8a7f27c62a4c5608fc30c9a481ca0251d58ea610443b1871727d2417c9ebcfc918ea355c111901f059617ec72885cb28853b8e8cc8f329d4f178465d8ffb1d4e18346408c7f08c14da69b4940ea6372e4ca3282fd05f61d6c38b93e916ce1d5c194944b0ebe1d8c98e920b0ea649fc20894371b2a315470a875898ab27bc53b895f23063f8c7f2875705fa0bec3af8763241626ac4dc8fed1af623546be8d8524fe2b0457b87d71c922cdc5a4875d13823bb44e789e527f645fc3ac897327da315419c90f3204e2a2c9fa9029152e519c98d8ff313964ecc70492cb14fe4f8c9a18a931dd6508c800944d0eaa23ac8f68ee327ad34c63af82fd05f61d5c19480331cb234c48e8814123a94b6e8b481511a5d315646a8d7d27da26ac7e84d89a52e4ecc53b8a7f15323fcc755933f06de2b4c5c98b370fae2d241948d8915164f8c5498ac11f86383c13a835906b609cc127822323d600bc62a8e5700fa0a5a6c4c36f0652362411b823325b550be8f69035285d519e4d589b4a8cb4fa43ab944b260d4b6e96d802f1cad518e6af90c8a8c33edc9058762a8bf0ce43ac545da3c64eca939c90324e62402687c75b0a3e1664687541f8372507aa2dcd731b0d516620d8482a8af2a5ca2acaab2685514e12a945185964cc2a27c25f289d45468a8875e9ec300cc1698f60a113240c8448900a89f0dac7d3544da7e250a494c902923a6409a9e2c75b13563bb49e2544b870a1d8a815d1f920563b127fec7290bc24a3a6bbcadd15d93bfe7848efea4cf11149334e058ec60b8c7024de99bd21d8a78ecf1d0ea949263b1838b249147565f28be323a93fbe7f78d76a57b4af46bb4ff19fde3fc26bdd2bd1fe137ae6f58d7a9b07)))) (q (q (q (ReplayFast.packedGroup 6 0xce41c283131f8e0bec17e8da71b4a1d4c2088eb7230a52faa60cc891be152fe22087650e2e12fc72792950b964e2c1e392d8a97b1d942e692f6a977379c79554b99c123ffaa5bc6cb23dd3696171825f1b49520617e9480a96b044467554b3a13a37ba977d2ef0ec54a4e2048eb69a5343e494e8ceca52b1d9425d86c31d15420e3b290830e264a52a58c40f0a8d52ae7e59048a737074c78252efa5de4e6c3b388010ea6484c3b252ef843245f497794ab29624e6c3b38801043245f41698d2911d652a4a32895d23063f8c7f28d7321fe26ec7f6901314ee3f1c3b3925716ce2bdc5c883390eca2cdc38692151c9239c45699179049634f49248ff115820be44f6918516924bec3ad859726be12fc93992932292484c46b5293a7d62b949499192a5df1d5416992eea96308648be8339062552be481849b120152ae9cd8767100252ac3b2876724261d4aa56d0f927bd52ae8be821922194e6e9cd8755043245f470280b1016a395ca40539ba2fa0ce43b2918522fa097c8878753273608642cf8e0524664e5c3b282e31f1e446c72f8fc71be21c5c3ad51758c7218ec8d7539ba2fa097c88787530b3e1d6c85084111d6e1d92a42cd971f823e3a65bc7530882167c658938a9e831d6c25c8f41196e3eb2a52c4111d6d37c63b290631e8a4bec6f8538b8ea6167c9c554a984121d8ca54875505de010ca528fc7290a1d9c3ad85970a464e6c90d8e790eca18c43179175097e41e4a3e8d791f5a3cd46a1854b0eb952a63b182e3290a1d9c3ad85230b2e52947e3939b243618c431794a922e94e6ea428767294a3f1c84c917d0eb60ce43b284bf230a48ea8bac75b24ae47f48ba8f8f0ea648cc88d9217273642c2a54d07928fa47faa48c38b062d4c561b89314a94b52943b154a78ece148c3888f2ca9473b3c7298d3aa94b5294a5194850ece0b8ca5387552922010c03f87531a8642ac9198e410eb6148c38891b122da3cb2a53d4850ece529c291875aa94f5214a518767294e139c272916d1e5a1c443ad4f179e321fcc78b54a7a90a528c3b390d725b61d6aa4fc59f293d5296a52875ca4b7167c92d54a5a90a528c9848764a9470ce48be8312a9430e2c18f549fa2f63e02a4ec15f19d536a60e98da89c23349c0e48e109a5345f4977521f8ece148c90f53c3a3f24f0c57451d78ece18a48eb50cda13a4332708c59f08823792a42c209290a1f643ad909906721d9438b84bf06320cac727880f1e614a563b291af0d7e420a93ad275252952163ad9099067252147e387650e2e12fc8c28e4ea90b426419c94850eb5369684e82d3058d52163b294850e2e12fc93b4dbb8eaa3acc7548dbb1b4a33ac0978e11182634a29d1cd9d2745526e28b85af1e25526668b8d34a92f04440c95495a1fe524e89c93f4a9231d5402181d32905523e5b38ec2a91b4c8c3b14ec98eca12ec3618f46a2231d8c1c28c4105fa4442841c76521061b2c3b290830e2a393a762cac9166e3b1456b91f915de483c8048ec8a917418c8515489a30a393a69dc6bd0d7e34eaa43c59725b23e028f0d1e1276543fe6c290ff268135a62d78d68a34b36dc8d254858d9a0c72a41c75505de4e92a40c339062551fe6248e7c9def2b4c762903523f2357c77b500b80fe402c784532385d64c8a809c04120b94f1617182c6a22342746d952db8a46165c8ff51fda4ae4432a25c9ab136a512c3ad517d871a1d8a796cf2d10263caa8ffcf810fe63cd26bcc1a91af14e0e3aa8f09270547968f2875aa6131d9c3428f0a98ab278495f50d18ac23a72885cd731afa23b4a1388d6a59f4b3c88583850ec551ee35d87fb0d6d442e3b387630eba1b4c88592cf071a3c2c3428764a68b1d743949344a8af45fca2b4ebf9d7e356a737d461270d4b7e5c9942ea63b319425e91d89c0338043ae4e239c4645b286dcffd098e3672995c7550b5e4d9a967c75706521b4c885875d0eb6145c9678759066a1d5c3b287170ec651941078c7b0ea63f1c17d82fd18764da499594410ea9478e3b18c7b227a0bec17e909ca59f1d743ad8eed1382257c8c18fe3135626e44e789e51fca3fac3b387110da6442c2978b910eae1d64879833506720ca45a48a8b0e462d9c57b903d1e16432c79c87330e62495c3b28b371c924d849b492cf1b0a4fd44da91e3257e3fbc86d8763041e4f3c924875526561d4a86dc9ed21b61d8c107931ca1b71d4c20890db14ee4ef2967cd731afa23ac46b88d5259e4b7a885c759066a442aa17cb3715a62b6c802942ea217442c3af83870eae442c9f18e6f28f62e4c3b290d10ec61d6c5b387570eba31ec1078c54a8f7442c3ad876527c61d8c3ae851b0ebe1d5c63d947b26120d248ff510b8ebe51f43ae875b0ece146c88586291016495c5c887590eca2cdc3428e490eae43cc4af917d1b0a4fd43ae875b16921d7c5b3833926d20ca4924875323fa104496d4d1b95564cfa885c75d0ece1c8c3ad851b22121d9296dd29921864b6aa0dd0271dda1d6a86dc75b15424a64a0390db25b7447496d502b82a245a262acfc726d23152984c759066a2d9c3ae862f0d0a4da49848b910ec61d5c3af902b0eae1d643ae83350d0a4da488387230ec61d7c0e787552836442c924947b041e31ec3a98fb7069210447488e25246a346a815d47b205631ea984c629066a441c3ae872324ae) (ReplayFast.packedGroup 6 0x35b4a6d4f419e821d5aa4fd49f0ebd4c76636931ca34b317c8d2531b8f4a4c6aa20d4410ec53b36766919299ab33543b24e738e4239caa68d4d10eb1461692b9184a5b74b6c3af4d699ad21d527b0cf610ea5513ea278766a8a7514c3b14e038ece380c7d355258ece3cdc4068f2a9c1b38343b34fb984b63ee2751c2651d453c5e78b8754aa4716a4a5b4d79a2fa35e28ffd1ff0ebd499e3159266a74318ac9d0534b8ebe05cc9a555218ec60e141079452aa3f2fc45f69100aa3b2fdc5f99100aa37349c2d78ebaa75b4eb43aa551986e20d9c93455179b7e4bd2930c75500fe4982a8ad3170eb54cce9c29332aa271b0c73453759e8a4dd435c4f3b8d961c2c79d4f2d9e5a1d9a797c6851e5d518e59b9462aa231b24894550f8b2e1d6aa86c75b097e4a142d1927aa5731c2c95c54bba9761d9aa31cad3206a43f4a3152c19da653d4960550b9e5a1d9aa84d3e917f93cee2d48f3aa90f1d7c83c9486a47b02ec91e537796b62e449bb4e178ebe0e2c70b52438eca2cdc92155078b461d6aa82cc6b2a0550ce6549432982730746098f4aa98b1d8c1c082e91f1d38c646b875311d61d547189149130a261c87c94c51b81490e59e9242aa071d547348ced08363c62897c763071644baa80c5230e1e3cdaa7fc38b248a447a921cb491c92490aa7ec75b0e1e4472a7dc1cb21d6372aa7cc329239d53de3ac8339039252d671a8ed3007a52d2a7aced317fe34d27c6d2331f193dae1518f6aa9e7345c69a54f18eca12fc3879072a4233d9c6e292110eb553be29194ed8e1e3ce2a75c2fd1ad553a63ad85230eb612fc2cb8d6e9ef33de46734fb980ca3ee2a73cfc71ad551b63b3872328d9464e6e29192a9cb45f492e4cd5897e1c3c7a24ccb9996335430654e395ba40148f6900d202a37ac7ee8ec329c32d7c5a791c5241e537e7098aeca5274a4c3ad4c338ec209340f38f669b332fac5f28d9906de0a4a622c6cd0ec92ff61958314a8cf39b438793349f0b3ebc6d68f851b8a44d47cb532fa65e1d8a940c755016e0b9c12f875d03964a04a33807f17fa31146198cea9a4b0bec17e83491a495376a2387251f4d5086a10875aa9b741049d954d9a01a3bdaa6bcaeb23f153561c287629c8737147668f32a347148c8d14e399c721d4a8d3d1a70eb55336a66875a9817302c721530386522fb45f793029d671d6419a8fb11d663d6e3ac904719d6044c7ad54d3897e48eaa68c15129a1451e19c8209228d53460888ed2a99f308c67554cd8a46165c75c54cb9f9612fc7a9504b9a4e412aa5fc759067252faa64c335228d437685390dd19d94e6e3ac833900864e6a94fc387253d3a8e17d8ea29edb308460a8296a3831d848e08f6ca92b3f843ac897312f6525264dc9b522f2274464d54c797e62fb403a8dbf052d4e263ad85a3271153160af8758a987375c76d92370ea5306617181f91831306e3ab87530066306c84750419afa3f844bd93f5136e3f3ca10875a9f6b0be417b909ca6934d243ab54838ec6495c04f82d32309452e5af91419d864502798c38d070a39e297ccb3725f142be19a82f51df147263b28c650d8647248ae4dbb8eaa418c69d83d91d9d507e1988323062d47266558f92a8333f4ca0c4ed993864602991c67b0836197a7aacf550ead52a681b90bca93b1b7c36c86baa2833f7c8a08fdd22fa360a89ac2d7226944064c289870eb24404a4e54898eba04447784e738e46511c3ae807f1ce5410e12590429c9f1d8c84e82cf049637baa59d4b30ec552fe0aa803d1c6946163b182e71f15492e91980ab1bc94bbe10492eea5db41e496d51fd8ece1c348fe4d2d8eba046c69651fd998e3caa6d2d11b26613d466db8f50a933349ca4c52efa5de1d943ad8da50eaa47f43b3852324261d4c9768fc70672492c1958318a4971d943ad91fd0ece148c2cb91930e2e12fc977868524954bb63b287170ece148c795925725d9492e9258f2aa3fb1d943ad8717097e0ce48fe84e7230a148496c85cb20de52fc7275185a3fa1d943ad8717097e165c19c8eb7081241e42e591851f8e1f64a4451858eb6165c3b28eb7067247f427384090e2e41e42e584bf06320cac8378e4ea3fb1d9419c91fd0fb2461417e82fb0fb23f1c6d287550eca1d6c38b84bf1c9e172ca5492d919de4c8aa54c7650eb61c5c7e384bf05fa0bec3ec8da50eaa010c2cb92ef29520ce475b90a7082253043a9832920763b648e4941f04763cd46938dbaa6471d8c6d89322a3fb47f48578da50eaa010c3b2875b097e3cc428b85210eba074c8a58339228d452e837914b29061d4a798c7650eb61c5c25f8597214e3cc419c91469e6332247a08ced0b9a203c79850af867242bc1958318a3fb0ce41958318a15f36943aa80430eca1d6c38b84bf0672393c2e590af0a2e4b643ae81d3228e452ca418752a15f1d943ad8717097e41cc74585970672429c8a38cb89b4b1d943ad8717097e165c9778da5251a42bc8fe84e709ca41e48b68fb4a3fb1d6c97790af1b4a1d942cb919308221d4c96d94a728fa47f2857c75b0b2e1d9438b84bf1b4a4a3419c90af09ce1394a5f9154a15f1d6c3b285971b4a464c2088753081e1c5c25f92ef06724b6c1c3918523fa42bc7e382fb05fa0d246d38e8b1cb232e48d690410eb952fe19591850fb20c626d2c7630ece1d943ad84bf0b2e)) (q (ReplayFast.packedGroup 6 0x4744714555faabe1d740d492cb0eca35ac3698759066a13147fe5479a8f23c92aafc765259606a40d3955f1cda479c3618d6b0da63ea44089336aabf557c8f3d2cb03521d6419a8d6aaabf06a4965955f0eca1b0c6348c650e421a148ae93371956479c8ab555f8ec64b2c0d381a91b421d9aaaec75b0a463a6a8f7c1590a221d5a66dcf911bfa41dc66d91ee9e6b08ec79a52cba5961d6aaadce5b0da634d2aaccf3d0ff23d1a965d2cb0a461d9c17e82fb24161d8a965d2cb0ea602ac3b155579b4e1d8285ac9ab28314b2e9658fc70eca06a49198763017a02ec05b8755248a395c3b3870f0e42549479c85790e621ccc85a84851c9a428c18b86d3248142d605d80bd1cae1d9c31a80b70eaa37cc92280ab035248cc85a87650e1e16647e38c412aae0cac9af90a30d824c7aaabc317264e1b4c2059240a16b482c6798ce907b642d43aa52418eaa19ec6dd93369e1f02ac91981a32a4e4c9c7878c41248150460f493aaa597083c3b154f3a9e648129e9c2e327a54b069608f48a7d74bcc6e04ee5a5e63b948e951378da60c6a6a6c759022a3c14a7a8d4ca2d7396c8b553e1a57e4f829dcd1f321f24ee488054b5a47e52d2993d527264d4e4e16d9392a04b3f242808f0ea1ff45244d58fd11afa43fca25875b204a44dc98691d319fa44027b9c2e31f1d34ee104875906720c4a6cfd0991e7938c62f087270da21aea98cc9730eb21d4c46a9161263153063ad859725253dae3b080671ed5554e3ad8c65097a45746568e9aaa9f394c7678c8d19d945eea6a9534a4531d7408a92e49f5b42643b290630d0a3e4a610c07723753bf6aa69026a30b2a4ca26d3f1289a2a82930c9ab0eb6272c7ec89c32217442c9f6554da61a5532976d2ed0ebd452e5a7900f22953cd60f482289af325cc690949513764c3c8bc89b722b24fb2921cb4f24853c2e3aa867b1ad1446610a9118a8fb02dc6a055558c521d8c31792570c6212fc3429555071a0e14a3e875f0a46165c83c8f0b1af23cc48ff8f811e6a1d74a2387551a4e498403f82e7230a39cc77e8297184233ac7d68f4b1a2e48a48bd82d30ea555563b1862f2aaa44d416987530b461044aa787551baa0f1ca864fad83323eb2aa7c7632aaa0b4c3a984110b46083c89a86850c5e495c31884bf0e1e0b9c9e794c30ebe3e249c2852320f2553c1e390f721be32b4a5e8cecaaab1a14724862915a62bdc3b1862f24ae18c425f870f041e4cc46f78f8f0eaa23ac1718d7315163f847f18fe52aaa1d7c4f685230b2e41e4919952923fe415c78987310de62d9caa785af1722270c4b9949513763fb48bc93fb1fde554caaa875f0a46484aaa9c753166e29dc8bf8a971fe6554c7da8b4929821b2473d8e310e1e12fc3428d9f28ca13fc2819099240e46d48418ced1a7618747b94e3192ba361c71889b7252e4fac4e593b315824b2c53f8645267e2a4ca0854c1a98251c6a69909928c9554e18a9307188a5302aaad2570ec6083c99887551bde1a1425f870f249202fc3a985a3272e555462292752aa6455aaaad2490ec6495c1078def26621d5418a87530b461d8c05f8d9f2aaa0f1c904916d188251c2aaac753082237546d6863f240e39a2aa9c63f1cbd55469228314aa9f12fc2cb870f0a46429a98bc7670d0a4c5a93acc4524e9553677691d30eba33dc9798cea9e1b3c341894c1f8eb23b4c3c78dda982b305460f8f4aa6a743e49a991009acf359c1ab546f82e61d6c4d5946eaa970e1417e820f062955263b182e721cd4eb63ad871108223e8261ecc3d189a314c3b851e786561b4c18d4ef19de21d9aaa2ccc7262d551ea2387251c05550e1278f2aa3fb1d9c31791fc9de3331c38795249ec7018c0388f62a60b1d8c1079304a4e333f48234e0ba4661d8c7058de305ce0b3c9384db185fa36c2a44d489070e1d8c778923329120e1c89e4ef19f3e1d4a702c76304323812a44c7650ece160434294891de2550caa392570ec648cc0e481b52a8a05bc0b88755206e11046f782d30ea552263ae87231d4a1d6a778c7672a8e495c34287630afa48cc2c081b9033e06843a9875b08821c3c3aa8f372a4a511c3918ef129121d74173807f1852479c9d68f6d1dd1551e3b386850b024c5c3ad55458ec605bc0b8903705ce375aaa1c38b0ec5550619480331dcd54fe92b824b1ce21d82a9ec255070a519a65bcc5b0ea64c1c18a8757065641e41e38cb69fab54748b454e1958e2b7480291ed201a53847ea54d3a9a61d92a26d3f1289a186c54f553ba3f254e67098ae89dbb345c08d8edcaa6f511c1b5928e9e7f1d5c83c8f3e9ee70f647b95535866a0bd418d55338a46166473b52dd86e64b72a98d2d525de1d5aa97c2f906254cce9998f06aa5b48d40d18de4aa531b44a94552b841e4b5277ac3811de954a633e8d08a28b1d6419a9144a60348cc22093011f15549e7e48dac9f1b11049808f8c9deb0b9477a521b8ece45b490d4f1f8802105c78f519382ee05e47864d3d8ec634f49f250419eea326684c8222a25b31ac634912d24e61d52650cca119323c5a712d2350b323892690cd21130a3f8c8c1895f12ba1ebc4c34d579f92355a6acc753006a3562a60d4c10ead4ca69948752a96b52d43ac5419a8321d6a65bccb70ead44de6b69136a64f4c9c3a954fba9f61d7a6b6cd6d20813d4662c8f50a9b7) (ReplayFast.packedGroup 6 0x458484f90b524723f947f68fef017a412405d8e57172249145a48b670eca3924aaf8ad3166e06a40d381a503464bdc93e8765166e2d9c3a98b4915161d5ca95830d1ea63344291875a99a32a5c7f98a7714fe3aac99f8a930e1a2e447248ad315ee3f0c61d9168a4fb1d845618e1314ee2bdc93e4c2f95b6518a7a9cf53185e3d2297bc75903520ce4a95509f9aa21d5c3b180ab0ea641249228c031f8e1d940d492331ae21b4ca954d518ec602ac3a980bd209202ec72b92450eb2300caaf81a7034a48cc6a887552a523f1c3b287230a5e16bc6b88ffd0d9e427c710955b098a3b3c78d932b2572153497b8cd11e6e341439891289aa31d746a882e306724bbc3b0824b188634d4a7a8ed31e9208d461c95169aa31d8c05587532092491460187551f8e1d940d292331aa21c8c2d78d711ffa427c710955b1a1135465458c030eaa1d8c05587530b3e35444758d731fc23f8ca4a89bb263226dc98780bd209202ec72b8b91248a3f947f6875916ce3f1caaf8ad3166e1d940d481a72466270c94b92bf1fde083c3ad94e9299a148c38784bf08223a6c3b08ac31c26092c1658f19065629dc84d917f21ca2a5ca028ff3155638249a18fff15b62bb480490c915ee483a78cc7610eca12fc38785230eaa534ca78935f23ba4264734912519ee0f647b385791e3236fc6388d0b207d310e12582190eb20ce41718c2b0222482c62192f5053e0a8c6df94f7007a302c11c4d098aa63c6a741c7611ece3a0c6df4d518ec602ac3a99049248a300c3aa87651f8e48cc6e28d510da60c341888d091ae2480ca1e87651b8a02ac3a9875524661b0c3608e691b3a02ac3a987550eca1b043618e691b8a02ec9198f0f0eaa1b043618e690d7e1af42b585950b423e446dd8efb214a3dc2787cf0f272e4d3c8318c4104f2311c67c8d532366353a6cecd9d1e1e16643ad543daa2a37dca238d17299a069460987650e1a02ac3ac8311061a37143a981a30eae50f478784870eb6148c29e930b24e2532a901cdc50eca53343b1955f0ec2384c5619233035241247e38b6718061d5447580ab248a02f405d8e571aa21b4c3ac87650ea635c44e18d731fc23f8c7f2949513763fb498c89b7261e4a5c95f8fef22c22e445a488d512e639245698b370eae257c87990b5247229dc57b927ca87b16643ad4d9d8ea6167c8fa9527226a08926a8cdc50ec61d940d4952b299a1d5a6b2c33904124b52601c0b70ec5398e10492d4a0cf0a8414f829d0546419c91f8c0b1b7e398c16c8c03044954567e386d3060a1aea84fcfc71a2e0c2c35a518daa36463484f549da0c651ea790cce9082e3c82a51d4a30ea94f86088951a9eb336fc0f48f58aa371d547678f191a16546a943c723250d3efe7df9246a09341243ac544b9356512c9f050498352412419c8d6a9f331d9c8c787d11c0531c6a23836f1e6d54de0888151183d513ea5e929527154126824875301561d8a7d3c59f0eb64b6425f84051e6541263b281a924661d8c05b90491f4e513c3b181a9041e42f2a27d2cb0da635aa7fec6c11ff93e9e8248763016e1d540d481a70ece097c7d394470eca513c7d48e6d246616bc6b58c7b041e1b4c5fe93872a6e1a1c3ab859f0eaa16bc3ad93890a2e12fc2028e9b20de3cfc2a68c70a0931d8c0d481a70eba35343b19049066a1b4c0d48c7b041e2ff47cc87570eca1a146328c690d8612ec35d9157293a1b7436d95149f331d8c05b81a918f64124369820f062a1d5c3b292331f32522a6a6cda10ecd30de83b9246a9171a143ad94e90e1e522a824c75d016e02f40d481a7034a0c4c18d91df022a41247a48c371da6353409580491aca3542a56d51d29593ff63619366a5971a146b8555faabe02dc3b1555faabe4b2c3b281a924661d543b180ab0ea619ec7fe8d9d0d0a1c84a1e916f23ce4cdc6a2931f0ade15ac2bc920326b2467463c876301561d4c965875921ae557c3b28ffd1b3a1c840d4943d22de479c98f85790ade1a149ac95250bc21d5433d923326363e6263cd50318f2377465290dca6b31d947fe870f0eb5480e7fe8d9d0e421d8c96587592abe1d940d4943d22de479c3aa83130bc219ec84b83d919da31eca748756a87b083c3b14d9da5961d643b181a9041e42f27fecffd0eba1d9c96587630352069c6d04f998eaa0f64aa3860d0ae615ac6458c8f1f31551e3aa8c6707b2553c3064f53986e30e47a94ffd8ec63ff439480b70eaa16bcaa380ab0ea6557c96587650352069c9198d9d287a1a2426392029ffb48cc0d381a90eca4b2caaf9547016e02ac3a98ffd26b202ec0d2916b29521d629acc7550b5e1d849ac91d124a93ff605b92331e163ff405b8755034e06a496595470ec218b43148fa729ba46e42d780ab0ea602f4aaf8765034a48ccaad8d9d07b633cc6cd90daa373345c0c291b8aa8f1d8c91981a703524b2c7fe95472aca02dc0d287551e16396c3ac85af08463b7419a8d34aacb55943b295610d121a1cab1875524663c2c1ed8ce9034e06a496586850ece1d8c12a8f250eb639b420293891b1a1d5aab2c75301561d8aab1c0b70ec555860d492cb2ac21b4c6b55561834e06a496595472ac2178435d55618eca1b04a1e8762990b321430a543daabe02ac05b943d0ea5479e34294129ffb145c3ad4d9d8eaa108c3b08f0b1c5a0f6c2e686611b3a))) (q (q (ReplayFast.packedGroup 6 0x4a1a71fcdfd1c7d3b3e3b182191d9e06a4a9887589d9f06a492e87609a47348c3b14e1f8d0a468a7fbc2cf29653fce7f98ff726222a5a9bac9ab19353c3619c8f0c9b330bbc03f81f51b31361e6be8d869ef30ca4a9a531d8b32104438b931ca1af0ca418c53bba2fe3fe454b8e09277551dea3b87629ae325ec9fa4d898eaa49ac6c48ce8a2cb1d8c8b2952385a652caa37d3fb257e51bc4f65559aab21d927accb9306922e426d0c3851b4142061079080a3b708548ed51e5a3321d6c38b91e497e32fdc5f88f58a9fb05cc8a84ef795a62b0c5638add29be402487e8d5f238a403c77b523d816e48843ad5277a4ee1d9289dc7650d0e44eaa34d4690ec5300e1c58d10a8fb0e2ca3e50498ece0e148288da09bc337843af4c23939e2792760cec12459305e60b8c23052d4c6698c875320921764601923d0eba14bc3b292330ec602dca7e932aa63302ac3b1523da47a1d8a9a9d29d26a548f63b28c030d0a48f482488050bc606a40d380bd01764c64386820f2a4615fc6b890d70d5e1aa435691b52212426412f8e571ef22ff49ba50d79ae2300ca9187310af215fc3b2923d2092201491980b70eaa02ac98c820f0ea6167c9cb90d72a52177470f8ecf246602dc3aa80ab0eca1a1410787530b3e4e5ca9481a9090a3934923832b0d9255447178e209d9f3ebc76783c70c0617fc6748f211f7e101c8da832b21324d3a6b8cc032a461cc42bc8765247a412491980b70eaa02ac98c820f0ea6167c9cb81a51ae254a42ec81a9034e18c46828e1f22da0f6c65b922f210a3b3c7298e6b248a3d92a91c76518061a1491e9049246602dc3aa80ab2632083c0d287531ae254a42cf80bb017a17742ec87590352069ca918e670c6241e492d8c03263248cc0d281a7035241243ac923d017a02ec05580b70eca1d4c6b88e670c62548c3428755041e167c9cb870d2a5217742ec856f1bce1bac1ed8cb71d9e394c73594a3248a491c8ae91750d9232b490c525ba4b616b46828e1f22da0f1c65b8faf2716395c24592951cf21b246fd4d05a72e1d9438687530d0a345c35486ad1e9246d48ba92a30c7e190c6828c372a2247d2733c7650eaa083c3a9859f272e176473394ab0eca1c3434285dd07b6379ca5d87071cae1ab45fe8e1f1f7e33a2a55d22f295615bc8428f1b1d9e394c7358d2d1d263d92a55c7650d0a083c38685e31e5a1c1c12f8e570d4a46d484c83151ef252ac95053198eca300c98c870f0eb54c664b98c03247a41242ec8765015602dc3aa88eb263223546be9495246606943a98d7115ee17743ac9315066a3b2405b875501561d4c79d8e689d933b241ed83d90ec2092c05d81a91d760adc60190490bba02dc3aa8ec907b6379c2ff86030eca1a1491e88052466069405587531ae2435c3b0824b252e46bc84c92110eca02ac3a981a7034a458c68b8e1f1f4e33a275dcf3b19da3aec1ff8ce919e640dc9284ebba3ea44d410792d29e431d5435486c31d42393470f8f20a52f1b0ca748ea09d931d643b28c030d0a48f482488052466069405b80ab0ea635c498a83350bc62bdcaaf8761049625cc46a8d7d292a1d5447593190bb2069c764856f0af23cec7348f171a164a5c6388ebb052a04446df8e9319ee53a48b84ec9a45e1d8412587552a52167c3b2868526ca42147678e531cd6418c25d8f651a2e32b410782cb25a6458c76486c925725572764c76509763b2476a8f44a52f1d94387875a9e772d243b286850d863cec3b2929b16ce557c3b08e13158634847f289bb1fda26dc98789c3252e4afc7f780bb017a39245698b37035229dc1078bfd1cae2e44a254f3b99aa1d6a76ad0991cda3b527b2c7650976418c24595290d0a4574a238f4d25463d942878dfb25721cc479d8cdd1e8935c63aa8685100a17643ac8d710b5e4cac35586af1b86451425d91ef1eca396c2a78f1aa62b1d8410782cb015602dc3aa9049180648f42ee876104961d4c2cf85d903525244969832b2a564c542b7857b0a66379c1ed83c719623a4298ac7610596092c05587530eca1a143ac93150ec202ec0d381a522c6044408a8dbf19ee40dc3b2948b29214c56908909929a61d6a86bd049247a178caaf82e30eb206a40d290d70672086497793150ec2092c62192f51f1e307c166923ea47b48f405b8762a7b3395c86b53eda58e4fc291ecaf70ec602ac3a99049100a300c3b286850bc648cc91e92451ae225cc69087590eae43cc4af918312f64fd44dd88eb1ae64fb44db930f015623543a993d928424afc3aa9161138642d491c9245169202ec05e8e5717223f947f68fef0eca1a14724955f15a62cdc0d481a7034a068c5b392f715162a5c7f983291ea629dc53f8eab15264cfc7e18a9f154245a47428c69253643c403b92c525f22b0456194290496488c3869029052a51e47eb94470c8a53bc4d65479a536481c4d68fd6a6cb318c9b2523d8eae1d8c0d48c7a9807300c3a980ab0ec5300e3b390490352069c9198c030ec602f405d80b7247a395c1b7875d0eca1764a3c932a9aa310442305479a31e1d74a3c90a10eb5300e3b3825f0ec52fee90e8bfb1b853a9e3ad85231d4d41268248c030ece0bf417d920b0ec54d9663293649807300c4758d731fc23f8ca4a89bb0eaa1d8c0559319136e4c3c46a8d5112be1d4c4b987590eae43cc9ec9421257e) (ReplayFast.packedGroup 6 0x47c2a5ac2a3053e52d2885c2e3040e439a6d1d3d522723f428cac75503a6465270fd44915ba53629e9c15502a24f4a8d6c70d283646b2934d047054e0ab49344ce58ec21c5c7be51c38eb2073c8e151bd8eae3e967d2875b1cda12fc8de4cdfa0ce45e2670c7570eba4e263ad84110e2e4e226e6cce919521d646e6952aa3c329dca2a934322d22a4ca8e92f314fe4f748f04ce38e66338c6708cdf19ca37ec70f4d739ae64d044b9945aa1d343cca2d93dc9b2736149ee8d9312b93f9e7f390e898e73f648338fed22f231ca77bcef70ec1336e66d8752a9e71a24a794fbf8c623efa7e6d5351f994d0e5569342a8932ab4a24533f955a4cfa7f9caab289148e691c8ff29af348e454c517fa2fe3fca85ad17f15314afe4f192bea767278c9d94d219a4226ea7f2cd211fc93f8e7f189b8a0cf3f8c4dd4fd99fc63f928a4d1491fb13f468a48fd09b0b45244db4d7d9afa36127f0cd7d1fc135ce6b98d84986330c48334d6d9ada42d293ad2750ec9472663491c89db30bf476c4ff79fee1d8aaa3cc652a8d3e9e62b8fa6a83335b4a0c51b1a3621d7aa52d4a50eb5375e6eb876297cf2f9c3b14c37986e1d6291ec38b24793cbe79787669b4336843b354fda9fa1d7a840c24b210140967e59024aa0354043b3553f84be54fa8fecc5f23f953bea778766a6774cec3aa51a598b646927adcf5b0eb1371e6e3876697e307c45f8552da46654b2733cc651ccd47563b1820f070a4752a3ac38528e9344e53b8d12a363111c8d84e178d0a51b2a4ad25728d21d544758d7312e63484a4a8e1713da35e463952bd92e634846b18e1713da4af49fd8da3221634928dfc2e7237d43a67f690e8aa27495c9184c73a7f64af2874d0e92579368e4dd91789a27344c4b98d209a273f944d589b91fda35ec92489ecaaa749244f655359ae63f82692c9bb136e4c3a772c2f5223d308e3ae89c11dda308aa8fd30d2a3e4a747724f518a2e317427284b31ea1385e7f289bb1fd947368e6816702d23332794d0991d1131c63428c709edb1d5403a8f6d1e51506ea0d94d50ec60ca470b82fb043a0c5270bd41b29aa0ca470b87550ec6552ca204e1790161bcc70b92570df21bdc376941b1a4a45b43ac94d50652478c3b2875329aa54d46778ec90ec64864a95820f0692395c36991e72aa61d4c2cc875aaaa7554c3a98ec90176344c8ff8e3b1b4631cc68b8faf2a263882aa9cde326fe365caa9875b1cd23c1a692ce1728363494a6a91e29a4b1d4c68787649c2f1d8c1078e1728361be419487630ebe0e2418a8cf30ebe0e2417d920b0eb634941a487530eca38949c04e6fa7e250a48b4951d2855385ea0d8e170ec6300c3af4e17a8361d7c70b875d0ec60e2437686f70c5e0ca47378d2505f60d2417e87530eca482c7478dcb1a4e083c9c74e6f8ec6083c3af876307120c529c7c76307124e3c84d8e6e9c2f45b4a0d86f91016385c3b151518eb610448d34e179c2e1d4c3af817319de0e243ac9151220a48d405d875b1cae10447998fcb1dbe477c19483149ec31d4c6e281b91ec1506ea6a941b293e1d5c90b92490ea5506e3ab86f90de61d8c318862f28361d5471c8fbca8374bb43ad4e398ebe027c9198e38a93f1d5c37c949f24921d4c9098764a93f45b43ab86f90de618c4317875f20f2527c3a9913d246646c43ad4fd39fa6506a6adca8b152634ca6e6c6d3066a37325f4c24b2811514e9f494529a9335245f44f639ec633aa80dc4292036356a76cd4d505f60d1c8b2541ba8363b62849c343068e37ba918d2310ec549e63b1825f24f2424ca5d4ec99d921d5422087532466535489e4ed18ec60b9c7684f9f9f3e1d8a92cd02f24b13cee3868764a1030b3c8404ec98ec65354919820f26414c5673087569a871d540218d429a5b3f2c86e543fa9aa45f4a534c9d8ec21c342e58c9ca4d71d54935943e9e374264a325029866a4b5269fc76305c637428d2cc611bba46929f5cad321f94a6e3b2871722754df69be8766a303409c8c0929b27d554e65618761205e54e28d0c75b23324682642cc850c1541ae3ae85170b5e41aa6c9d0f30eb134ce69993f097c31d9c12f83851f4938ae3aa80751eda38aa900c76704be48025f3cbe717c2364c69f50498ece146caaa8e7097d72fac5f18be70ece395c8245429a7e250a49889028a41b0b7c0df920c990f431c3ad4d959e0e417c6ca8599190e4c2aa5dc21d206e42740328e4aa9571c84a774fc5966e2cf48f8917d1f8954461078385063d472e7e092d29ff71d646ed8ffb1da52fa65f48be7239530de0218dec9eb72fdc5f98bef066a3d6a90cc38518f545d67dc8e569bcf511c3908e02a4b7360c1c78dea9807083c60151e9920624048f991e9258d431619583290eca1d5c2d190c49ccf31b49514f6595c619a45724e6b9f8e3e4a8e1c7590086470a74cc75b0b463a6290fc7670c52487a8a5d1c52295490e5a4900d248532de3b093e321323942682c6850ec9375e173825d1bad4d3e019832905a6083c77350e999364fea955d2ab1d153cb62bb85790ade10442cc87670e223cb4317863124ae4c149bf905f21d2469aa9bd5370eb14c8e3319322a72b083c9ca4dc79cea1f646e351479aca1f648a34f219cda1c3c7d44c178eba01dc60b8f4c9c5f54dc3ac4ecf9d9e0ce43ac55518b2a16843b95287a88e)) (q (ReplayFast.packedGroup 6 0x33aa655d0631f5a1aec6fb8f3d19561c6c7bd8cd91d2e405caa884ed09d24962a5bc7630eb217743058b67197e18349ae875d24f21d4c8b0952119ea5354a228ec9041e52dc67c84852316546c0888e84a96f5484475953526ba33d43b182552322482c4f687590eba49e446a8fcd1a4a31cc53b906722f24fec8bf8ac31c122d246ba8b3715164b8c94c89c315ee392434885dd20c64cdc35d8df715a61ba436e8e1312e63e4c7ff94db285632ac53f8ec71a6650148f094b6a39f1d84a0d85cb0e1a473c7e0876325220b9c65052918ec61d6438685cb25324d743ae86910bba53548319507236a3e4c665875719da3de46558df6a39f38a4a258752a96f4e7c77b52598dd21bbc8ff52f5a9aa389a94cd35d13861d7457b8e490ec61d64a6a8a8b19ea31946318c6725324bd43698b6712e6541c3b08ac304aa421c93c875311aa3abc7f0820f25aa54848c88b370eae2574475920b253a35f46b689ed20ce45e463993fb28563fe499e8a811c12515454993f1158e2b74a6f9005241e40248e2900f14ee4e7c92c91f9167a2d445af8ec31a06360c9e68d5d16b62d347138b48a10f1b4ca6a94eaa4f333d484e9278aa0f1b4436994d519ea172c8f793e929d64b543ab91b5288a541c66e834722dd541e3a995070ea63b248438731296d4bd63b185dd29aa4bd49f48cc5197e473c94891cf0ec24bd49ae87630bba53546468c810c1a310c3a984870eaa097c3ae8c6729aa37847648dd8a5234a4463f8c8b0c1a3f04621875307921d5c90c83471f1e44d495d875aa523473c3b0935d0eba1d8c3ac94d525221d8c8e7876119ea3b2499d87590ec64d743ae92f5239e1d84a6785dd29aa303c1698c430c1a0f64a1d8754a6771d5c19492192a960d1c66e87531f5e16643ad52918ebe05cc9484c43a7d23f0412f8edaa99f32fc34886210c3a3b6419583290eae534c3ad4c0f8ea6541c7d74ed9a7d21a442ee94d519ea552c18a8349068e0bd466e9291269a54e43aa5291a52244129a6c7531d9254a47d785952699473e97a8cbf27d24d743ae87630eb21a442ee94d519ea0954a9082cb23221d547c783d91f821834310861d191632348e78ed90656552c18a8cdd24160bd43a9875f246e48bca94934d1f5d3b66386869119ea316c62f8c6122aa3cf47e58ed9069248643ad8d1f0ead3b66a6a825505963e3c7e091912a424a44764907f1db2166c3ad4ed99f5e3fdc0528ed91dbd473e2ee92f527d253543b1825505963e3c7e095210eaa0f643068625191a1d6465f8cf726ba1a4467a918b06560ca43ab94d30eb54d362d08e3ea5231d7c9489153017e4d328c5d4d504aa0b2c7c78fc1232254843ae954b062a462c8e78cdd24160cf41a4834117f21d4c3af8e57246e3034607951b23823d3c08894cea5eb1d8c2ee94d5190a3f0410791ef0ec20954926501d89d24074277535da6ba506c3b0925719821d8c3ac869129aa083c9a8952105963e3c7e092f505fa39845fe8c430ead4bd61078cf5241633743af92f50ea54d763ac935d0ebe1d8c10787230d221774a6a8e2726760bf4730817b22de2ff43ab90d30d62345c7b78fcb22621d8412a82cb24fe4ba48e580bf0ea64e1c9298d271f763a7c791533ba9aa4d743af8763041e33d4905927f0ec2512c3a985cb273a4aec3ad535d8ec6083c39187590d221774a6a8cf51d924d747648763041e1c8c3ac86910bba535467a952104aa0b2c93f87551f1e54a42d78fc126324bd43a98cdd05fa45bcaa3933b041e398299dc75722b21cc4713947b26ae1af435f933aa6bb1d842e5935d235a1c343998731262a512c3a98e291a921d4c386859f236a1af472690871f5e3bec64f85ab1f3535263ab8329243254aca0f8f7921360d241a08347066e50dca8a8d490eaa16bc3aa872326c2504c92093fd1e3949069208ffd1c5a3f049b88d0b1f1e33fc92782969a93083c784932526fe352472b5315841e535417e9509262a310ea69875aa6771064889933aa5eb1d542d78ec90d221774a6a8ffd25ea3b243aa85af1ffa1c8c34885dd22b21b8c71391af0d6a172462152f58eae0ca484d947b05ea447a621c4c526cd494e92993869ff748d43ad870f190a182c72d8dc319621a5c68f8df721461d5c68b8223025a3fea748d0a3213532c63ad870f1ade3a6c8728cec99bb1d8c10782d319b937663a9875b0b32148c3b19151275a37641078da4a3df506c9ae553999ea4fa49fe50438596410a92cd2592a714b0e12892c299bb1d8c1c294b2a8971d8c84e913ca5730ca4a8852519a364c4499f510ba2161d8a944d35327a94d0ea2a934326234c445494f5d9fa2409a6e7cac10c9e2b0a72fc7530882397a6eac3c91ba9347e25f8764a6830bbc12f824b04ba098c3b3876106721d6c9a0875d00fe347c3ab8dcf2a5650fc3b04dcf86721d7c1c58e629a3f074c10c804325de1d7c68f80b7071643ac89f8dcf01da1d947ae80cb25114d0612f87670eb6146c125876104c639c43b24d7d9afa4d044b98d86a52f1d7c05b81cf1b9552ee4d594bb0eb53aee63490f521c64b1c69b54bba5924ecc77689c327a9465e8cb8ee29ceb39b43878e749c73511c1b686baa93f1a141c28766a3bf1d6419c82e303ea0a6ca5ad4b50eb14e3e3ac8043039e3aa2712c75511d645846c04d25a7ea44e46b951f1a1aa) (ReplayFast.packedGroup 6 0x55143b3525f9a2a497c8f854818432520285aca7f216935462cc8d50a3831d8c1c28e04a7d31d943438f92a3df3ee49f38ce6982f48cc6f751518eb6148c8a852818eba05cc3aa928103960b9c60b535da6ba1d9293cd0272a3e50aa9aec7630eb233d49ae92790eaa47bc93c95210ea947be8f793e71e1147be3b091ef27d253549905279a4f247047ca5279a4f2542417e82f5068e3b7ca948ec9268e4a643b186910bba535467a8c5b18c2506c38691ef22624bec79e90b727d233b466e86bd0ea639a42068e5121263e3c9058fc1239e17f43028d0119b63e449a685ad1bca13cc80e8d569ca344d41658e50a4f3542417a834725324d743ae87630eb21a442ee94d524f21d84a0d91ef27d254e4a83950924f21d843868691268e0bd4a9c91c919ea0d1c17e941b19ba1d4c8f793e91dbe54a4764929926ba1d8c3ac94d51f82473c2fe86051986504c98c8ced26fe3272a83cf8f226a327483195070d7554e667a9509068e0bf493c876128361a4466e88d51fc23f643a9916123de2d9c9f48a7715820bd45a48edf1d924d1c94c935d13862bdc3b1875929aa2a2c37486ef2a7223ac7e68d2520ce45e47f68ff11c3e44d495d875a9c3f424c7c7920b1f82473c4f6897327f64b8c2fe872115a62cdc5508ff91c12515470f8adb200a47b293cd509166e0bd45a482fd068e3b7ca948ec9268e4a649ae89c30eba2bdc3b187590d2253545458cf524f21d4c46a91611fc23e549f491c128a62d9c53b88eb059646447e68f8f241634947e091cf13da419c8bc85fd0c0a31cc9fd897315423fe49718e131a36330c377872115a63ffc8f686e91c3f1c8455089ed22c22cdc7248e1f0e1a46bc78a86c90d96418c2d68d011bf5387e3ab895f21e650ac6b68a811d8e34cc9cf8ac91c3d330e386832b0eba1a442ee8c5b18c2330c8e494130d763dec6768e690d7a1a542668d011db234646ab908309ea415aa84d5091f2b4d1c2ee86911f2a495c8f787610ec65354843820f2499542676f929929aa4fa418a832929161d5a8e0d3e9268e1d8ca6a876104aa0b2c8438f8e9dbf4d1c9ae875d0ec61d64a6a8cf518b6317c630875f288a05cc17e8edf1f9647049f4950922aa1d8412a908705964b4a8e0ccf529aa1d643b1935d0eba51149a386910bba3e5437291c0a68f4d743ae87630eb21774a6a8cf5213232fc2e58761041e09541659191268e1d8c94c935d0eb23da43ae81c90ebe172c3b082cb04aa3de419e905b1b8a53327b4c763041e53542e5876104aa0b2c7c791cf1cb646442e4909925324d743ae875919ea3da437486ef05ca556c614944524f2482c764950f1ef21d4c78a833d2422119c7c28c3124120c3471a555b8eb21d8c9ae9299213232fc2e585c91ed21bbc10794d50ec209541658f8f1f8246443ae86910bba556c8d282cb041e42643ae94d502e64c647fd9152a34b1d7c8d28f7924f20cf41a491630ea54d1e3ab83292136088c9a38bf920ca0cf472b8c0d20b54196832935d0eba33d43b185cb0ec209548c8820f05964264194822317f241449d5824729aa359c3ac83290ec6544419b94d5041e447c2e5876104aa0b2c7c790992756312ca32875321363f042e48cbf25324d743ae86910bba0d6c1ac92ad0eb6416429185991ff6532c6584d6786de0d5a832c75f288a53f409890649ed3396c3ae8dc3041e53543b0825505963e3c7e091910d22177467a82e105ca3da43ae836f02e64c6490580bd22a60bf408a954b1ace3d241908c3c9ed31d7c8d292790ea63de419e834922c63da468b8c311b7a1ac27bcc20f29aa522c18a51a5a916552a843cac312e63f94a9088eb2a6a1d644bd8d2520ce3fb453b935d22f23fc43b182552322083c94c89c30eba2bdc72486910bba53545458cf5210e4694843935d0eba1d8c3ac8f7905fa05dc76f954b24323f2c93a87569ef31d6494c9087239e18143b185fd154209548c8952126ba1d7457b86910bba33d493c8ac3151629dc475953512e625ec692906722f2482c4f693fb25c651543a9916111aa3f947f68ff11ff2382459b8b6713863924a6a8e1320023de43ae875329aa511476482cb041e4bf436190631cd23a9a7bcd1af0eae257c87992192a563de4a158d6d2a2a2d2499b8a811d8e34cc9cf86e91ded46967ca91a50dda2b4c70991c1288a49e4905875311aa27b48b08d8127f645fc9718e091ffe2d9c7138b37169247248f691e1201a2b6c576920f238a2d3c5af8ec31a06360c9e68d5d16b62d3459e91f927d652dc8d794e920c552de53b89c30eae257c879942b1cde35b497aca811d8d47069ae875d0ec6083c3ac94d505fa05dc76f8fcb17fa49da753ccf90ea61d6ca7485230b32102c3ab952706523b9c8239196a2c73d248b192a31d4e470273fcd171a4e3d248b192a323823a9e6e28ea6a10f1c3c3ad51cf9f824d743ae87590d221774a6a91cf05fa05dc76f90871f96182c65f950924761d6a8e7d35d0eba1d8c3ac94d519ea51148e78cf529aa1d643b1935d0eba5114a948ec91f82083c94c86910bba316c63082552a420b2c8c8927924161d4c73f94d50ec6083c36992d50eae4a64a4583169cff18343058cc5197e39fc107869125ea53a483186bb0dba46ba73fc75712be43cc19492192a563de473f8349068252dc38693e303d232ac67c848527c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe2c3b391ff0e1e13e493b909928c94c163b18761049616643b284bf0ec6519410793052a0e478c84c91ff0ece13e491d4f479e8e0e141c58767262e47fc38784f709f249dc6d68cc1080a4bb27a3c76304961d9425f8599041e0b2c7b6950726320f641ed91ff09ee13e46d68dc50816101483194871e8e3d14736905aa06f1d946938f270b5e1d7472d8dc31c922d2459b89731fca11d4475953512f634946908fed19be45843f98b6715ee1d8c3ab895d28b640843b08ac31c2640dc46a8d851f0a3fbc53b949522fe0e141c5949f1c121d9c5c89317203a27b48d88e411bba1c6c5698fff23da40348a08b5f169e47149078aed15b61d943878ac3097e349c79385af0eba396c6e1847511d625cca9a897b1a4a270c2d685b10b320f649d28a8b0672182430394990d6e503c86e54959e4e11d447595350b5e25cc4bd8d2519be3f946908fed0eae2574a2d9161206e23546c28f851fde16c42d687f308ce11cc3ae8d271cb6370c81087611c262b0c5a48b370eca270c5b38af70b3229dc92e8f6d22fe2a2c98c8e0907b20f6c4f691ff09ca52544f6945b2a6a25ec6928cdf22c223546c28f8515164b8c5618fe51a423fb47f7917f1c121d947248b3713862d9c7b487650e1e4d747d392ec9ed32e4c4d590ff1fa229fc8c28f68a92b1d9c5c89317203a377438d8ad3274a50c281bcf270b6216b43f985af0eba349c72d875720422b0c3b0897308ea23ac4ae945b0eca54d44bd8d2519be270c5b38763059e40dc1c2838b06fa0e043b38b91262e40744f691b10e1e39046388ddd292a1c6c9fd8ad31c261d946e18e4916922cdc57b8a7722fe38247ff91ed201a45045af8b4f238a483c5768adb24622a2c9d250379e4e16c42d687f308ce16bc3ae8d271cb6370c3ab90210ec22b0c4b9847511d62574a2d953512f6349466f89c307b20f6c3b1824b221e2a2c7098b370eca2d9c57b859914ee4c14689905d1eda27b48ff80a527f613948bf92e31c12414c3b38b91262e40743878ddd0e362b4c7ff91ed2192483c576903715b548c63b1824b067248c48ef8f04a74b29dc3b2870f25c640dea2a91e127321b2c9af5053849612fc1b78e571ef2414a810c7650b325292a87c9ab2182543a834d12f20d240840b790369e0b3c1484e53bd95a64f7c9798d369edb3db49a887609edb1d8c107913d273a3c1a70fc76722da529a796c763070a4c82793c7631cb6349c3aa82e71e4e2d9c1078f2d0eae387c99283291cca2d247b6917d1aca0c5c54594510ec21d548be9451158225cc476953512f63494690895f28b61d5c87993dd261e3f947f6857913da4fec7f787651c922cdc2ba8b910ece2bdc3b18599242a29dc9de841112e623b4a9a897b1a4a34843aa82e71a4e396c9d291951e0630249b68ebaa77b1d744e092cf1dda54fc9de933104422a7a7b6c7631cb6349c3aa82e71e4e083c7968757264a399470f8767065216643b2870f262e1a1480e92572a4a511c3918e731eda1d7482391951e06376c71b8ee119d6345c6fb8cf71802503c6965451a8a21d8a75dd30f27f629dc97189731fca3fb47f7917f15a610443b28e490e1e2cdc72d8e0927be31949af8ebb1d7e47dc6d64e65a43a5322796c7551e5a1d5473292090eaa349c2cc8e5b2362328c8738f810eca1c3c8fe8c5f1f4d47f63878763041e0b9c83c95451de2331c67a91fd24ae3cdc3b094472a920b2c7848f8f18520df41c08ddb0e4648fc8db875c9e5b16643b395210ec21d942088eb69ccb1d8c10794231cca0e2c05b82cb1e5a1d82904c763041e1d548be8765241216642088eb6a4131d84a28c24b28a1471e80691c6986318c4a5350e78ec6083c3aa82e72466111487387610eca5554aa24ca38ec6083c17385992a42535484994750ec23e7c88d87650822506c3888d5120be3e0425f8ca30a8e13d434292aa9f0b270c4e5875d18aa4afca8f921193564f52a87d4bb2ab7547c9644f69a68653863b08ac329c14fa666093e8a0a71664a338fa5214e1014831906f1ad6493410a9052a49b519c8518314a10f1b2466a547b92ba35cc6fd54e78c12181c19c94e728f5411610782cb2089408e53b88ed0eaa25743ab93f1289a2a7c55091e92046420e121861b26a53b664d589b49bf726ac4da53b594ee23b46b987552686515453f91e91b0a5172871cb9314ee2cdc3b08e1315861d744e18cdf27f626ac8bf92e3136a38244e58fff23da43249078aed15b647849a190e32769514e17a8ed6a5772ff48464e1f870a387a75fcc6f0a063afa6a8cc811aa1387e3aa82e7264a3c9c72b8c7a9aa331fc6a84c9d91aa360294cd00d28aa4a62661cc7f1d7d515e5508a8b28ad541e7e39306aa7331fc6d65053841a0c44829501d8ece1a14a80534da79a2d9c6ae4f91a132534a75fcebf1aad48163449204a96327bc76789ec99471d8465194b09a030ca41079465264d473e7e8902714ee4e7c7ea8d38a127097ca6a8f8ea6131a343b251ad8d0a46b498450b7aa6a25cc4bd4e799cf2506c3834f3d8ea623548b08fcca77f0bd49df876498c34e7c62dd2f3261a4b3294ccadb238f471c8a05347939652ea76fcadb20022bb48a5d1ed241e452a9d2c75505ce4e92a84ceeb15a62b5a930c9ed0eb21d5c8798d6327ba4984a5d4da99b521d727cac2590ec547c6764950aaa8b) (ReplayFast.packedGroup 6 0x148c5c987670eba44fc3b28b3713561d8c6d08beb260a0e148798e5b1a4e0bec6ad91610ec2270caad89732a6a25ec69289b5139639246398cdf27f629dc8bf8ac31c122d2496b8a8b15ee512c46a8d8127aa2d9c81b53059e4e1d8428b85230ece1d943ab8b672ab625cca9a897b1a4a15bc4f6895d28b6543c5618cdf27f629dc53f93050ec60e1472489ab166e31cc8bf8e0916922e4c4e192d715162bdc994d20529c14fae56987651c9226ac59b8ac329764f5453f9305230a2b6c9f59035265139bea2d93b91cde37a64e594f29aa310442cc8d512a72027c6f4535ba6b64efa93dce9d19d936969f89448a8af1804304945699772d24806914116be2d3c8e2920f15da2b6ca2493f122d212f465d5477a8ee3692908c9c31396484495f54f3a592547ca5d550f9386543c3ae520594ee48127c4ca7f26094d0e4e1875d14ee4b8c8f0934321f252ec53f4da59b4a3e2286fcd8127b94ee69ee93b91b0948167ea918521f24f527eaca77152646149f88fd527a94a2e1ed93a2a53325cc7f28d211fda35ec7fc8e091ffe47b43ae8cdf1b864fec5a492e31c924a629a3d3dd268d36ce9ee942c98ff0bf417d820f190231fc1ec8755264a54847848db11b661d849bf928a9cff19047834cbb9976151a7bcc9cb1ef154e66409538aa630ce4a98555b91da11d44754f79a7aa40daa26c7571dc600cca935187a2363c1a6adc75505ce1d749f38f0921d94ca690791f9238a490a81bcac3297629fc982918529c1330e6378cc299071d8c3b082cb049600cc0629363014a032461391651eae41346194f279a4e3c9c2d7875d1cb6320c6e18b4921e61d943f98467206e45f42b88e490ec64ca43b0824b158611d4475953512e625ec6928cdf0af227b49fd8c73166e270c238916116ce2bdc53b820f2a56359463d82cb22fe3e3c3698e0907b20f6c6ad8f27190640dc8be8d6507b24ca456185af08ea23ac4b9953512f634942bc89ed18e6337c9fd8a7722fe382454587630fe6119c7b68d270eba396c6e18b4921e61d942b88e49166e270c8b08b6715ee461c46a8d8127ba272ca5d8a7f15264c14a268f270b5e1d7481b857913da320c879847511d645844b98e5b1a4e1d8c3b2917d0ae24ca43f984671aca0f643b0824b0596083c7c78f6d230e23546c089c32a6a25ec69293dd139652ec66f93fb158629dc53f930515162a4c1ed8c7322fe3824a9586d32a0e370c5a48e49166e11c42d685b116ce2bdc3988f79172253849f88a9f1542501c311955aa89b2e4ca7089ab2899356e4af8f4711aa35b4a158a7f1ab64c14a708b9317223d6437486f326ba0cf48f390b919d239fc902544da7aa5132aadc5ff1c7d320e3b28e5b1a4e3c9c3f984670b5e40dc8be85711c921d8c994876104962b0c23a88eb2a6a25cc4bd8d2519be15e44f693fb18e62cdc4e1875d08e245845b38af70b321d5c4ae8c8314ee083c7b682cb24ba45fc7c78a8b1c120f6c8c388d51b0a272caad90df169239bc5c98f791721437e3ae8335023634d27bccd270eba370c25f8761049615c437486f326ba3de485c8ce921be0cf41a494f31cfe1b4c8f3555baab635b2737cac314fe2a4c98294e11a6639bc87c942aa30f083c25f876104961d742cc905d014a461c06387610596083c387927b0816114c7d69020a30f1d9c1b78e57062a3e942299186a043461c1115329a06e45f43b28f270b5e1d7423387f30b5a16c43b18d270b32396c208871726523c0c6e190211e4e4ca481b917d08ce1fcc7a387650b325292810cf071f5e549c88d86730cea31bc63f8d011bfa083c194950721323e4c8d791991aae3bcc1e98cf9265b405c99653298eca1664a528756a5431d9425f8685236a4a8484c9328a06f2cdc3b289731fca3c9c23a88eb2a6a25ec6928d211fda16bc66f89c30eba11cc23391610fe616b42d88b6715ee1d8c6938e5b1b862d24724903721e640844af945b27ba272c91d88d5275e35b495f8fef247245c43b08ac31c1247fc1c2838b0ece2e4480e89ed0e1e31c4390942b15024c14a718ac71ab64f4c6f651ff92e640dc8798f270b5e1d748b0847511d616c42d687f308ce11cc6938e5b1b8640844af89c3247623546b6953512f6349466f945b27ba272c9d792bf1fca34847f68fef24721d8c8b88ac31c121d947248b49166e2d9c3b08e1315862bdc3b1859914ee49747b68a7f15164c6498283db152627b48ff9001289a47b456394e1201a2b74a6f8b931722483c9ae91c5169e2d7c7618d031bd64f346ae8b5b169a2cf48fc93eb1be637328b8c7650b32104438b8f071f5e549c88d86730cea31bc63f8d571a0237f41e9820f0652426480b8ee31dce411c67c932d070a0e2ca4f8e1f23fe329c7c9532d86521d94a83909b1f26481c9969170a4773c9c2d7903708ea23ac4b9953512f634943f9846708e61d746938e5b1b8640844af945b0eca39245a48b3719be2d9c57b87630b3248ec1c2838b0ece2e4480e89ed23fe498495e872127f631dc91c8ad320b61d946878e1ea0b71d845618e131c123ffc8f6900d22822d7c5a791c5241e2bb456d930514ee29fa91dcf27206e1fcc233847320423d1a982cd79268541a63b1824b20d13d1e3b1946506523db463d8c4126c6309ca2550218eca1d8c2cc84bf20421d847a38765097e1d8c2cc9305070a)) (q (ReplayFast.packedGroup 6 0x4fec8bf92e319761664a078521088a370c3b1930521d24d44165820f04963e3c7e093191e263e0c4f694510eaa49744b9916107b223ac5458b670eba101462b8cf115ee396c3b28d0d0eba0dbca28875507b2101462b8cf1207a1bcc37486e321723c7c640915d20c6493485182fd05f60d2418b91651d264c9c70d813f1b3e13d4a264d0d9a1a325c87188d523c641748298756a1c72e4c3b28a772a6a25ec692906722f24fec9718c7322fe2b4c29085991b02438c949871718765014a5b8d1b225532ee3b38b91207a54a439887651c921c3c59b947119761c3c1ec8e1315a611142908c57097e37ec74a8e8d1f7e32048318fad188a4e4c9504cbb8eae43cc96a832927ba1b4c4e594bb14fe49445498fff1f8647b454f8aa1280e17fc3118cbb1c7e0544244944ca8e3516ca38895ea2573fcca1750e98b32370c3b1940f0a42111498290e9281e11146e18763041e1d7462f8cf1059609548c89521070a1d94aaf87551f1e27b46f993a1083e3f0489590b312e6418c5fc8fc72a0e54f47d3875697f32b0ca9088eb2a6a25ec6928c7314ee419c8bc93fb22fe38245c9875522c21d947248f8f166e46445b389c30eba2bdc5a4924d05fa0bec72b916517f223546c0928f045a0ce411492e718ed4a3e545928f21e64f744d58f78a1d31d9c6f990e90ea94c168be838b1f0543a61079450a51f4a3c3ab4c77a1325562a07c7630596370ca07820f18ee1d9c391824b2602388481e94510eaa3c741ec87650e1e4d5c8318e909c4345f41c593f698ef1d8c1078b67281e145c77682cb15ee29dc5a48dc30b320954a90838523221d9459b875511d63e3c9198e492a6a3f047ec9319224627b49fb8f1318ee41bc4b9897b1a4a419c96b8a8b194e0f647fe8b931c422b4c709943326d252749bc85ff0bba4c74550907915861d5c4af90e91a6d50cea9a897312f634948338fd90eca392459b8385041e2d9c5a4860121362a84851871715863b6469b4e218eca3ff463b906f22461ca4a1a8e210da61314a1992e7260a449293dd0c324f5503e3b18dc30b32083ca0787670a463d1c8be838b1f0648cc22095490ea93d1e3b18be90ec6503c92e8a8b0ece148c5c8820f16ce270c1658af714ee2d246e18599207a092c709935128a23e3c3aa88eb1f8254a4a9a931912e625ec4f68de51f063494639873120ce45e49fd917f25c63d1c2cc940f0ece370c9a887630596083c1258f8f1f824c646f294510eaa0f6481e872121661d94a77915d0c6a50ca7a3cad30eca392459b8f4711d654d46398a7720ce45e49fd917f0eaa54a48b085230b3212fc83c94711bf6345c6a38c971b753d1e3ab895f21e64b54a2d93dd0da6272ca5d8a7f24a22a4c7ff8fc323da2a7c5509407219217fc311920f1c7e2bb42448adb1e8e51249d791849bf72cdc4e18ac31c123ffc8f690c9241e2bb456d93431bf6272aa38d45b1b02257446a84f928e1383ea8a8316a81f1d8c1078b6713861d741658af714ee370c72d82552a420e146c8875511d61d947c7923322c254d47e0931913da0f641ed897320de25ec692906722f231cc9fd917f06de4b5c17082e51516503c89f852321424b647078e7517262fac17d944b11aa36049d5835b06b217744b9875522c21d944758385041e42cc8318e6f0eae4b54a0f92ad0da641649ad53ab95a6438c2e58277240e4eac9038765097e52f493a9402a7571d5c96a832927561b4ca1b9403198a41b2a07ca770ec60e1412a8d910596083c7c78fc1263227b4a9088eb2a6a1d544b9897b1a4a419c8bc93fb25ae2a2c9718c7322fe4584919876516ce270c3ae8af71b8616647c18f13281e16643b1838504aa3644165820f1f1e3f0498c92331b863c4c53b89ed2a4223aca9a875512e625ec692906722f24fec96b8a8b25c631cc8bf876507b641bc1ec8e4922c22cdc5b389c30eba2bdc5a485e12166418c9268e1905fa0bec5c9944b135623544da8d81277e26ac59b89c314ee41e468b950f158629fc7049328a77f1d5c4af90f325aa43fc3698a7f277e32a4928943309d23de427687170b964cb2a07cad3194e2e4c5f589ab136a272ca07953518e61d9457b859920f2529467a90e328963272a07c75712be43cc8f1945b275e52eca074ca78eaa0f6c1ec935d0e1e1ba4a198ce922ba329c64b8e9ca6533e249944e6f9b021d941c2953512f634947248b3716ce2d2468b8ac31c1239bc4ae90f327ba26ac7bc4d178eca1c5c2e591aea51f25747374e19a6ba50cc70c540f94fe49445499185289250ba968d0c31a1932a62f0820f0ece0e14a8382550b32147c6538ca925a2503c98f932520a24a3a71cd3bf1c72345a640cc8108ca325480d8f769ab73b64a005497853e36fc9b99496a2eb40ec8ba4c258eca429c6124da9a2d24a6268bcd171b514a3e94794471bce39d47e390a7277d309683190a2a60b1724aac5211a7ba48426e1ce5b1a4e3c9c28b875d1b863c9c29187670a2e1d742b6851f227e349c2cc8e5b260a10441b78c251b8e39b43b183851b42083c5f58fc705f61d946ad85b10b5a119c1ec83db25b217742e5920719ba36d47d786730cea37f48d790a31aae0f4c84d90171ef61ada714c20f070a1d94a8387170c4e172c90c8e29240e31fc6d7528b8822147c2cc92d9251631bca3b8754a60b3c9c28b856f13da) (ReplayFast.packedGroup 6 0x3ffc971945515b6518c57693f120122a4c8648a7f241e43fc57a947511d54ca64e1950f14fe4ca28c0c8d71b0e1d4c9ea9180a82f418c7074ff78ec21d4c3b1825524323fdca954e0f9c1e0c52746c33505ea4ae2982c36506ad3fde17d82fd06223fdaa59c20f29653a562b384b91d0d30c6a298dc2a1971d9c39090caa37f46fc3aa514b95b6401481a914a98ff1d9c3428ddd2955315e1079450a78b0b3c84e821927893d8ea1694ba9f733ee46d5538fa71e3d8a714d429158d503e3ae87291f45370e5a48dc30b3229dc3b18af7281e1d84560841116ce083c71487671722148c3888c5718fe111461886311d2a4c1439887332a6240f4545946d0eca2cdc7248e8d0eca38a43b3940f0ec231fc31887110b32148c222903d28da5294a0b4e8d8eaa23ac3f28e8d08ca54d44b98dbb1eda25ec85193191a4a27b466f8c7327f64b8c8bf8e091a021c44851820f254246bc16980c7193134063ab944d1a02054484c920727bd31fe3b1940f0ec238a43b387110a46396c63f92330882111c3aa8db705ce43b43ae872328da3cc47de4c7f8ec6503c3b08e290ece1c44291820f0822370c2cc9305207a31fca3692570eca412498e875725aa1b4c9b493791f1e3b6c88d8db520be39a46614c7f8ec6083ca0787610b32370c71487670a464c14a988a8b18ae1c445c88b6708222b0457b8a771692396c3ae8765166e392463f875712be43cc19491831fb2505c3aa88eb07b235cc4b9906719be516c7f68ff127ba4844971917f1c123c0c3888cb29e07391c9ef8f0302a20724a2689ed090a50149de541792be460c3ab8329166e1d943ae8763041e503c3b085991b8638a43b38523260a54c4545903d18ae2b4c3888b9116ce10445608af714ee396c0e9941707b211a46b18f031eda3404a2680b7213205544f692071d7a36a2a0bc75d0ec6503c3b08e2918ae01fc0e982e723060ca48798b370eca083c2cc8dc30ece148c982953115162b4c5c88b6708222b0457b8a771692396c4769417232a42ac6b988d52a7230244f690671d7a4a644b98f031d7647a486f4c7f8eca1d9c2918599294934f69928d3c98af1d9c29192150ec938a63b1820f281e1d846e18599070a1d94714931d18ae111463f8765263a145c38b8385041e10442cc84bf1aa2151c3aa8f1d07b233b48468da717f9315e3b18765281e1d84714931d041e0e146e185991f3e31fc7cf8765263a1c5c6a8875507b61f9483794bd265531fe3ab92192a0e4b5463f82fb05fa1b4ca2093691e3a33b26a8c7650e2e166428b8411097e151c7cf825f28460b9ca3b8f131aa213d48464c5d8da64d5a714c763041e503c3b083852a622a2c3b2871716ce10445608af714ee370c2cc8e5b1386097c7cf8e2918ba33c462b85211fea14843b093a10c5642fc3aa865d1eea4cc27facff521e64864a8392d523c631fc17d82fd1cae23549c1944122323f848b087e511d625cc98c8f3d1b0227b47898d251f0a31cc9a3917f14fe3e24704944f12be13a49d784eb230a3464a178d571726386c74a4ff58eca52943ab4e298ec60e147cf825f13861d74107940f0ec254c454587650e2e2cdc5b3841115822bdc53b85991c522b4c7fa852321422e4c5f58fc705f65104a25875511d62354a9c916107b654d479e92d912e63f6469285cb1b02419c66f92071f0a3fb47f88e4725c645fc7048fff23da43249078aed15b651548f0940513da365c9454ff58ec6503c71483851f3e270c3ae820f0ec254c454587651c922cdc5b38ac115ee29dc5a48dc30b32396c7fa87650b3252927fac75712be43cc90c92d523c6460c17d82fd270623547ec944122c21f946be90e911d625cc8338cdf25c64ebc6b68fed1fe23fd453f8f891c12329c3ab87610e2e0e141078411158207249058f03273a32cc9ef907128362e4a838c7570ec21c5ca1b8cb720e23d82653c9ed1e263e0c8c28ca725bd513e27b84f9289d4a2e9058de29c530e147cf825f0eba083c3b087650e2e10442cc8e290a4642849458beb1f8e0bec2e586272896481c67295391b5d38a610783851c521d843b28599294938a63ab921925aa0bec17e938307b61d943b085991c52343c9d150ed8eaa074c876534793864d1a710cd8522724f729dccd7d13861d749dc8de8a1d323ac6b9875522c235fc7c2d53519be4844879875712ba36147c253bb99be31cc9fd93baa81f1d8c6e182cb281e1114874820f1c423ff46e1876321d2503c2228e210a42083c5b38eed080a317c62e82cb15ee29dc5a4859904aa4644a908f8f0eca2cdc3aa88eb1f8239246fc841d2a6a4c64891926b1fb227b49fb86f3172625cc4bd8d2520ce3fb4a199521281e14842228dc30ec609548c882cb21d238841078f8f1f824c643aa8df927ee1bcc3b28c5d083a317c935840524ce0a2c14794351f8e541c8de54358eca448c831820f286a1b4c84d92e721463b54aac5433a4ba2a2ca198fc72a0e1d5c7d2944706de27047d194051ab550ce7098ad317261d9483185211dda50cc9b492d09ffb1d9c81e824b26a251447c787551f8237e498c93f70dc21d949658ffd1d2143a6a078445080a14843b182cb15ee29dc5a48dc30b32270c5b3820f260a43a4569824b1c264974a2893511f1e2a2c3aa88eb1f824584a9a931912e627b47c18f1312f63494833917918e6))) (q (q (ReplayFast.packedGroup 6 0x51547c4945726c245a4a79941324e654747e74ef18ece55543b08e130a462e4477894e715a637ea70bc335232543263a991bf11ae25cc6c38d7d0ece1c3c7f0931721921d9c398873315ee2d9c46b8d870ea635f4387852317223f8472486851c2e485488489c319be2b4c38d9553066a464aaa9cb4914ee344caa9913d166e52f49fd809f23a645fc97188eb200a2b04a57951d228643e46e093991c42346c9db8fc2a1931a1470b94ef19be1c8456994ad8ec2384c57b8b67172229dc689955327f645fc6fd8335232552be7f08d7d19be4fec9718b3716922b4c4e18d87268e29fc9288a9328623f0ca249399285252bca155005a5c62cdc5a48ad31c124014a569346a00b4b8c7c48a7f15b62a4c80290c89e57359472d91d50ea61d8c8df8feb0ece0f64795912d22da1b9c3a9870f0a464d3a8b6c75323aa396c7f58763237e0f6c795912d22da1d8483489ed210223ac46b8fe112e625eca4990f30ece148c5c88ef129ce337c63993fb1f3a083c9a38e0b1b0e36044af890308ce3c529a7c6852a561b4ca09832900664d3ca329099239233b467c904729d246828b6c7530ece45b4679941da8ca31ec620944aa25b1d4c88f87629de31d9c31b8ef09e57235c7f08e5b23aa1d4c3b191bf12e625eca4983d921e63fac3b3870f17223cac398912d0ea6447c3b1512d8d0a385ca778cdf0e4244b43428e490e1e148c3a98f1b283a165c25f91b4a83b25cc46b8fe112f6524c66f8fd920ce3fb4879895f1b0e48447f7872115a6270c5b38af715161d4caa99207268e48e499e8fd4a25b1d84840906911d627b463993fb1f3a4d1c6c38d8112be44b4a0e84bf20c61b247a24f9d8ec22b0c5b38af724723824a1894c194ee3e228dad4bd21ba46d27eace4714ee29fc9288a931ffe43244d58adb1faa5122795cfeb0ece1c3c29186851e5547567f5876723aa1d5ca6083d9097e1d8c3ae8f9d0ec61d4c19a91929f3b41ac342872326ae1b4c10792e723b9464e6b58fb5227947563a9876323aa53041ec875d0b5e3fac3b3852323261b9c3788f9d18b9464e7f587670e1e51b43ae4e179c2e1d9aa36c7670d0a51b262ed52b223e31728eac75d1fd6539a88fc329041e44f47da911ea9831d4c3b18755013e44f2a73c7670e4640727f5cfeb29ce53048ea8e5b1c920ce48c98b3702f205dc7868e571eb2389c5a488d71fc226ac7f1817313da2d9c3a98a771a263bbca988d6520ba40ec016876115861d5c4ae8af511d60b6c6be8f35193651bc4b98e3322fe361c4e1950f1c1229fc7c494e127e23b1c8c0951d2a3e43847ae5431966e2b4c7099430a983396ca7391d51fd60f641ed897328a6530454581770ea636ac1a282fb19b936ae56188d71fc226ac7f1817313da25eca498fe7193651bc53b917f1c124b8c3a9876105b605e40bb8dab16ce44fc6b59307062a0cc419b875712ba522c1928597097e2e4c3b1953d20ba09547219275214e414499a909920aa0d647b39089051a2b0c3b088d70ea62b4c9ca8e13247e0a8c7ff88eb130a4b1c7e9941928aa2a047639429185d4ca653b8ac313564ca2a60c17702f244fc3a98dab29820d1417d8cdca9831c5c98383150eae165c25f94c120de30927f5d4e70ea61d8c7f5833904325204189834505f6548a7f5d1d528a61d7477688d71fc225cc4bd949320ce539c7ec89c11fd60f6c1ec87531cb63daca1d929b0eb950ee54587530ec61d84167943b11d61d748358255226e2e4c77688d71fc225eca49906726ea3f644e08feb1c023fbc2d7913f281e50147fc8ac31c124d147248b4915ee2d9c89e91e32492083c82e8c110eae257459b89ed1db639b44d58e5705ca0a3c1908325136a2f84a2e8a7706b242248414f6ba0d60f645a4875d151627047b5929b0eb93dae89b8b930ec6097c7248af71dda2d9c8f192490eae2cdc4f689ab0b2e12fc4da8f6b280144de83183490e1e1a143919357214644da94dd1e32535524ea498d7c9cdb1d7484d83151f8e430a7b5c76105b644fc96394051ed6157c7368e9aa3ab1d4c3b191d51cb646fa8eac75329ce1d543ae8763013e4754a90820f185a1d84983929aa1072b0c7c48a7f152653849f88d33153e2a8484191169f2f0cfc7668f96a80329dca0050318ec22b0c7099030a22f26ac7eb549d9dce411a700d06726ea51ba8f9d3d523e63602888c9ab2455539e3a98e5b29ce1d8c82e91110eae4a6c70083d90eba1d8c10782d31bc6029472b831529163682700c75329ce396c3b1905d22224a6c8df875ca5371d5c25f85970ec6083c72d905d05a61c5c28b8e1d25361d8c169943aa5371d541ec83db1bc6029472b8bfd2536423467484090a8d44463b1820f18f64444a3250c3a6d2430c2d7851720d63804a4e841d222d432659b8b491f8647b454f8aa1219209249ff5531841254c27fbd4bd23a5539e3b094e70ea60b6c1ec943b0ea9539ea7387610ec609547fb87570ea6396c107905d1b22029472b831529163532a73c75d0a2e1d843b182551fee1d5c25f895d0ea60b6c6898a771cb65484107905d1b221d547c780a520d616bc72b897320c6514c5fe94e723ba2a2c701828f0ec22cdc5c9875d1dda235c7f08d7d20ce308c4e08e1315a62d9c56187531c063ea46b5944706d20d8c1ad83311f4626ac8449405136a3fe44e58e0918aa) (ReplayFast.packedGroup 6 0x25eca498cdf27f61d5c879895f1b0e4d1c639917f14fe35e49288ee323da148c38887650d0a1d746388e4913861d4c8b08763041e2b4ca9093d111d64ebc545942b230a4c4456d8b6725aa53649f1939f213207a45f69207282a26ac6a1533395823e2456d933311d650ac7638d33228e4b54a6c8a8b196e4e7c33a9398a94f2e44a53914116be2d3c8e2920f206a4db43a99161088223543228e7f240e11ac47594b6a6db2b047c4913315b652fc717936d15d94e067cf875308221d949c094cd13da3e7c3b291ad11aa3f844af8d7d18e629dc66f93fb22fe1d5c19490f30ea61d7493787550ec60b9c7a585230e221a1473c8e73288e3924208820f16922bdc2cc89731b0e4d1c53f8d7924a24ccc5c88b6720160b9c3ae807f052e0b2ca638271180a2fdc675500b958244cc9cd900aa703148c34285991d92111c9c0921aa6671d8c17387110ea6104410785230b32506c849952122364cca6f4cfe112f6524c6c08e211bd14f4612582e3297e38bc9e851279afa4f744b98d869f3f1d8c3b383851f3e083c83d4f9f91aa3e7c3aa88eb1e7a524c3b18767070a2e4c57b8fe113da2b4c5a491270eba270c66f8c7327f61d9459b8e4916ce37c45b387651c921d8c46a8fe10eaa23ac79e949319be4fec3ae8beb18e6270c3a98dc308821d9c1c28b9315ee1664a988a8b1cbe4e5c53b917f25c640143a9875508821d9425f8763070a1c5c208820f0eba0dbc12f859906524864a8382fb1b4e3a2c28190b12716446c9039099044600bc8288ce700fa3a52802c95d1afe4ee48028a7f15824944a1889ab240a4c4272fca8b0eca392446a8fe10eaa23ac79e949319be4fec63989c316921d4c8b08b930eae257c8798d7f268e48e499e8a77238e29fc5609251286226ac9888fd1230937c63b08ac325ae384c76f8a8b135626d44e592c91cce4bcc8b48a7727753a5674a8f4e9d171d9425f87530eaa11042cc8717272e3a2c6f88e5f290a19cc2d885ad19b552163aa8763290a394a97dc7650e2e4bec8319074a24f2d2446a8fe11fb23e7c3aa88eb1e7a524c8338fed0ea645843b18767070a2e4c57b89ed15a63bb45b3820f0eca2cdc724912712e63604710930f27f63fbc84587611586384c76f9043259243cc4ae93b4a24f1d8c3b387651c922cdc10787530eaa11046e185af224e2d9c5a488d51fc23f644758f3d2926419c7f69161070a097c57b859915a61d5c4af90f30652541c6bf8d8521224c3c9b493fb1fde410c208931d19da4de49369384a1171d9425f87530882166420893970e2e4764a5e85cd24ea422a821cb930ec22b0c70990431dbd3e7e3a98f9f0ec61d9c1c282f504be0dac9eb95211d1a1d843ab84111f4a1d927cfc76305ce1d9c1c2825f1f3e44fc28b90a125ca48a43ae82fb0f5a366403f836f1a623c247a68d551b8e3e2c62781fd04de31447604f9f8ea61d8c1738767070a097c2cc8d2b1f3e548410780b501621d849988e570822446c9c28db528be1d4c3b1876704be0e147cf820f0b3254843b0841105ce34ac05a80b11cae4cc488d9385291a1d9425f87170a8e0c54622908ca8bf1d74698945f261619ac97085cd0ec9523690c87569b331d8c1c2825f04323664a4653b593564522611cfe11fb235f48338fed14ee35ec61193fb22fe4b8c704943128aa4ed48359404a4bf483c92f554b9c2623547f0897312f6524c83390f31b0e4f749878fd91fda4fec7f7917f158638247ff8a8b268e530456d8aed20120ca48bd8b49201a2d9c53f875d13861d4caa5875511d64ebc8b09185285643f46af91c5169e2d7c7618d031bd64f346ae8b5b169a2cf4703902d273e2fb4632940d2221552e194954aa08726ac7b1554b870a083caa5921905f6410a754c3390eaa010c17781d31d5237b48ca8c0727a140d65699034983f38bc60f815524d239f28b3c95f11aa35f44d589b4a06b40d49888ada9dc72b4c8018fff15b6384c5608f88a9a335d46d153119fe64c44a244fa1920612a44804edfa47253047048edea3eb1d8c998846b226a47d2a99ce6725e64f7a75ecebd2775471e5458a7f15262b4c8bf92e32982382456d93a9966e2b4c80191ed27523f0a9f8c9c315162b4c9a393d514fe4614549944915b640d2899cb3715162b4c53f94c115262b6c899900327e247b49d4cb370eca2fb463293a9238d3bfe3aa807f05ce3bfa975c2d325d5350e54591cea38f3af48e351bb80ee0a8c8dd500b8eaa402c6a1526f83a649bca994f4b84be098ca534bf797ee04447a593731f414bae9758762a097412ca684d8b81c2362a856d0eb215952763ab949d1dc5550e7ca9542a07318c481c4c1b95022a4c6994f578eae3d5c0ab87532692423c60d807722ce0ae414b50ffa1fe35b2733c9d91cce275a5facbf717ea4b32632cc6318ca5012636cc6b18da50125f6cbed17de4b3287fd29d21fd52ae3b3868529553cae3b187531e561d5c8df92ef0ec2092c88751bf9cb61d4c7f5876723aa1d8c7958757237e0f644ae8a8b07b64324aaa87611d9a0b3c92b820f1db6385c63f828b19e630cc7274e179fd61d9c72d91d50ec63cac3ab895d15161d4c8df83d907b6432446b8d7d12e6361c5b395550ec22bdc70b924913da3f84833908111d651ec98793fb1a2629dc8bf8ef10dce2b0c70492e30d0a2e445699431295a)) (q (ReplayFast.packedGroup 6 0x3e9a8d8d3811f3e509c3a98f5b25da4c243b2870f23623304a6991af065645ec3539500a84f23544af8d7d0eae43cc3b1824b1c261d4c7ad916127020cd47cf8af71fc227b456994270eba270c66f8c7306e6046c9fd8a771d1a45fc5c88fb124de25cc75a8d3529ea3bd476993d11b0e362c6df815315162d9ca95934711d64ebc971837d14fe50ac92891851ffe4c4456d8ec5273e4b348f58077182a304c7d54fb1a2fa54aaa13c7570ec61d4c7ad9381066a509c8be952a9eb73e7c29187530b321d947ad8fb1294a1d828d8c52323625514a6a94529f633d6c7cf87650e1e1d8c3aa82e727020cd4291875304963ec43aa8fb322fa315a7d8c75d06e6046c0e9807f1d323ec48af937300764c4c8ca4c5798ae1d8a7d9c7550eca5484a734f5ba7020cd43b187571eb645f4a954f5b8eae1d943b193811f3e1d4c7ad87630ea6092c7d982cb26013d6e3b08f5b088e11146638e8d1a1e486a7adcf9f0eca1c3c3b1875505ce4e0429187530b323e0c7ad8d27041e4c94a648e651f8e0be4130807b01624a9c7158ee89f671d543b1824b05ce4e047d987571f3e1d9438783350a461d4c2cc8f831a4e3acc9538fc706523be29c0cf9f15ee1d8c46a8fe11fb21d4c4f68ad31692083c9c087330e6245f45b3908b0ec22b0c709824b059653945f494511f1e2a2c3aa88eb1f82458479e949320ce3fb46ff89731b02388498793fb1fde1d9459b8e4925961d744e18de9247253047048adb1ffe2bb48f6920f201a47145a78b5f1d86340c6c193cd1aba2d6c5a68b3d23f243f453b8a7f13564812965c7650e1e1a143aa8dc30b5e4b2ca5190a3212137fe46a8fe11fb21d8c107938122fa422c3b094510eaa23ac79e949320ce3fb43a9916104960b2c7c78fc11f3e53945458be91c262b0c5b38b4915ee27b4569875712be43cc1948d7f1b0a426c98793fb1fde1d9459b8e492596270c9a392392982382456d8fff15da47b4907900d238a2d3c5af8ec31a06360c9e68d5d16b62d3459e91f921fa306c4b9942aa1173e7c84585230ea61664a528764a117422c4e1875313da3e7c9c08dff22fa54c45458b6716922bdc46a8fe115a61d5c4af90f31afa337c63993fb0eca392453b917f25c64ea44f688d51fc2422c4af8d7d19be4fec9c0917d2a622a2c53b92e318e645fc3b28e49166e1d8c3ab8c7b041e270c3ae8b6716922bdca288ac11c124f945c89533238e4b244e589ab13694ea66bf934714fe494454993a90eca1d8c107917d0eae0ca484d8d0518f64b5422087110822370c291859904be506c374834927c6479c84c92071ca239a47c7944d1f8204f48c653a997224ea456d9311230a25cc9d753e58ec6097c9f382fb27c9422e4f68f9f270237fc8be8763041e422c9c0917d1f3e1d8c107875313da37fc22085230b5e40f43ab832921361d9498e953f26d24de473491871f1d37fe8be87530ec6083c5a4852315ee16643aa945115821d946ff87110eca39243428b370ec6083c8be875528a22b04173953115161d4c2088b670e621ccc5a4852315ee23547f08fd90b322b4c776931d2a7e3c04a049331016a02c4a3b911b1f924e147838e471c9a428c18a8e57172241243ab895f1ac643cc53b9067224e47948158d369bff52943b28e49166e23b43aa917d2a622a2c5b3820f11aa3f843a98ad30eae257c87992d518f635f453b8cdf18e64fec6ff875527ce0bec9c14dff9722471c9a38d751bfe3e848f48ebca7031d8c107875316923e7c2918af711aa3f847ec859913da2b4c53b93810ec22b0c709824b05963e347c189731a4e25eca4990671fda35ec7c091611c761d744e18cdf27f645fc7048fff0eca2cdc3878e4918e247b4806924316ce531c4758de91f122b6c576920f238a2d3c5af914117224b5c9ae8fa725d9490e57b87611c262b4c56188d51fc23f644b9897b2926419c7f68d7b19be4fec8bf8e091ffe2cdc8f6875d0eca1c3c2918c711c92270c3b1875712be43cc9e88d87268e2a2c53f8f8915b62bb490791c524861d843ab90f315ee54845c89022a4874ebc8c290fd23f2490caa58b90a98f1d747c18d270ec6092c709820f15ee27b456982e72a425144aa4807f298e2e441c0837d01be0a5c91f8c3723362a2c08892cd25313e064f68a7711aa3f847ec8f9f0a461d4c2cc8763041e4e043b0824b05963e344b9897b2926419c7f68d7b1f02384c5618b4915ee2b4c3aa88ed05ce54845c88765166e1a143878e4929ce40743ae89c319be511c73993fb1d52531c8bf8a8b220238247ff902316ce3b7c9dc8de909f2240c4808fa126be53c47565023966e1d847098ad315863f847ec897312f6524c8338fed1af6337c9fd87651c922d244af8d87268e2d9c76f53b9938623b43b08e13158629dc569895d1b0e4ee453f8f8915262b6c8118aed24bd4e063a98b491f3e148c2cc89ed08224e042208e3b209e3e0c3b294cd0e221d943428e49166e23547f0897312f6524c6398a7719be4fec8bf85b11a4e1d7457b8ad30eae257c8798d87268e29fc6bc92511dc647b48068b67294e2d9c3b28e4915ee2cdc46a8fe112e625eca498cdf27f629dc3ab90f312be361c9a38c7322fe29fc6bc92511dc647b429187110d0a39e438d89c30ea6458422087630822083c56994d528364ccca0d94d515ee2cdc46a8fe112e6) (ReplayFast.packedGroup 6 0x148c3b2870f0d0a550c8878fb90eca1c3c29191b118e2387c3b086852a8646ec8c18f9f1d9a12fc6e8948322b2165c73b820906720b6c3b18d3f298a404c1be80a5296a477c673830f022a30b49f992c09c3f460c7dc8dd125b6139c27292ef1c3e3b249ae9487081253343b251839f3e344c5a489ed15a61d5c4af90f323061d9472491ad0ec22b0c7098d8f22fa2bdc5b391e3274e2e444758b371ae6419c7b1895f12e6516a7b1d3dd261e4fec76f89ab1ec5363e6c78a8b14ee257c8c18fb90a46358c83387650e1e1a148d687612a863e7c16d8e1315861d5c8798d1313da2b4c59b8af728d223ac4d589b519364fec8bf8e091ffe47b48258af7235a1d847cf8757166e384c5698ac31a2629dc4f6895f23063ee42918d6320ce1d9438786852a8626ac64d93fb22fe38247ff91ed136a0b6ca3488eb1b1e2a2c87994d523de2e444e189cb12e6516c9f5504ba0963e7c8f18756a0972e44a7389c313964fac4b9945a9b1f3ee43b2870f0a461a148d687612a8646c46388f9f05b61d5c019832906720824a4191bb1b1e412c84751ad8eca39247dc86850e1e257c8c18757065243cc7cf8d13169227b459b8a77235a45f43b18af716ce478c63d941d1aca4e9c89e8f1b1722309c54588eb240e26ac8d48f5526c635cc7f18c9b0186054446b93fb120245a44b98fd322fe4b8ca6d8d1b18363fca8d6c9ed1f72358c4af918320ce1d948d6917927f629dc9a48a8b25c63e7c689917f13862cdc72486850e1e1d5c8798b4915a61d8c57b820f1e363d2c90392eb11d63f543b18f9f041e3d2c97588eb1f721d94342870f0eae3c6c90382d315ee27b42918d6312be460c83391ad22f24fec53b934915164b8c689917f236231c459b8e4900660ca48798b4929aa50fc5c8897328b64d1c53f925115263b8c8f6900d1eae2d9c8a0913316be2b045a78647238a52749078bf326f640d27eacfd50eae478c7cf4fd5972225cca2d934714fe49445498b671f8631947ea4f5786fa0e047ab53499f721d9438785231f3e4d24919951323e14d2610487651f721c3c29191b118e21d5c7cf832900664d243b182d328ca3d2c171822526064434a62823d06fa30d491a8e771c5e51fa61ac757186a4d2484a908f189230827abd2350b323d5aa41d2331a7d37467cf87550ec6027c1738dd10ec24e9ca41943ea2eb3ee438785230d0a550c7cf82db1d9a12fc2cb91b100fe074ca6a8ec926ba45d481d93e7290e079c92694e9251a3a6c7cb8f6720c633dca4b51b19f3e46c419a876320d645f48c9506ba0d61d94a73875ca0d741ac3b091b1066a3e7ca6a918929d6512a835d1b1066a3e7c83591930ec541ae835875d1f7245f4a6a911f2072456496d92ed089a1394984921aa23f3e7c3aa9483287d41ae3ab91b11f3e41ac88f8762a0d71d743b291efa2fa5354a7351b18eba3ee42918f9f0e4646c48f785af20d6441c2cb8f510ec644f49d3820f2466492c8ac84e70e661cc481e87650e1e54fc76d8fc1259636ec8ea90a3235e383c65e8d88a20f3ee4291875d23de16bc88391b11f3e27b43ab895f065251b43b08ac319061d5c8d891e31f3d320e5c8876315ee44f492e8b6718f62a2c64188d7184551b63ab8fb90a461d748f785af220e41ac8d887231f3e1c44a9895290eca1a148d687310ec644f48f193a7041e31eca95953f28da31749198edb259e319c1ec8fc11882553c6dd8db92896388c61391a918fa54b28f7d1b11f3e4e9c3aa51b18eba45f4a6a94e70ec93ee63b38fb928a61d9c1c287629f733ee43b38f9f0eca46c48f7836f19ea1d8412782db0ec6083c5f594b31db60bec82a90a11f4a0a146e28c3299eb47bc8d88fb90eca12fc2cb87671f3e1c5c3b1913d04be083c5f580a9014a427472b8cf521424a4c853907923c60c54195927519123d048a651efa3de46c43b28fb90b2e1d9c7cf875d0a2e16bc70e929b0ec2093c3b18d23227a548410792330152029476d8f131cae3f048a584e722de362434385dd2a8e430a94dcfb90eca38748f785af0a2e46c425f85970ece3e7c38b8763227a097ca3a820f246602a40528edb1e26395c94d8fc117fa139c89d8d88a3df3e7c3aa876728ea1d8a81dc75d207647baa5ac76106720824a5a83191ece426493a51b18ece0e143b15205938626ac9025289a512409a768c763013e3b427dcc7571f3e3ee48f187669f731d9c1c28762a7cf4f9c7dc4bf197e250528a5cc311e553fce5698ff322953e7e7cf85230ea616648d8876108223d6c75c87649eb723547f08fd912be35f48338fed0eae43cc8d88ac10ea63d6c2209381066a3e7c2918af70ec616644f68ad314ee083c7d88e8d1af63e0c71d8b9112e6349c3ae89c319be2d9ca9590d71b0e45149fd8b3707020df48309347239a45fc92b8a7f1f12382456d8fff15da47b490791c51f8a47e45748ad7158e461408d837305c6306460f5185951646149d78309256d46c68d8917d1eb63e7ca1387530ec6092c9c0820f059651446c88f8f1c223d6c7cf8753284e1d8c9c083352362083c8be94510eca12fc387824b05963e3c7e084410b5e448c9b292e722ad38463ae811b06e61d9425f870f22fa110419a85230b3235ac97383170d0a428ca788e111f8215c49b290dc9c233844954d2a917f546c67cf94270ea646c462f87650e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d84a5e8411272e5294743856f041e4a8c7db90851e9d381646a8fe11fb21d4c2cc876726561d741b78f1b02e607244e18fb90fb20bec17e875712be52246be906719be3fb43b18af71c0a097c905920122ce4a040da89ab18a6272c8b08e4b0ec22b042088a7727ca083c7f888eb21d24e74a6893851b8e4cac3ae8fb90ece1f643b28e4917262d24890940d28722d9c8e34dc799ce01f46e38f4e9c973c6c7dc87d905fa0bec3b1920b26a1371e3b3836f1b8e392c60e8c4d245a3584913532b9e363ee43b387d905f60bf43b1920b227a3c6c7dc876705fa0bec3b1920b04be4cac3b284bf0fb21d4ca1187550b5e11046c895571a554cae7dc87670eca0bec17e87d91f8e3c6c3ab94890ec6097c90583292492508c1078d9121361d4c3aa8fb70ec24da498e932a9f731d8c7dc8f1b1f6202ac89e4fb18eca3ec4a0485230ea642849098760a143083c78d8fb90596092c8e593191b2150267dc8f1b281202ac89e5409841e3ee43b3825f0ea6502478d918f0eba42843b28fb1097e165c84680b7034e4c643aa8f2123960b2c3b08411272e4aec2a3508d841e3ee43b3825f0ea6502478d918f0eba42843b28fb1097e165c5fe942326a21d543b093970e2e10448468546aaab0b2c8e593189baf1d8c10e8dd69f631d8c3ab8fb91b1934ae3b18d2b26a24de498e87609c0b3b3c7024fb99e360e2c3b15119807e446278dcf1b0ec23ee47d887652aaa50fc6e883351f3e464c3b14f1b9ba20cd47cf8f1b22fa464c3b14f1b9f623ee478d8765097e1a143878dd1066a3e7c3b1919329aa4c5c80e86a727d23e4c85192ed21323be467891db24393c6e7d88fb90eca3e7c3aa8f1b23623e7c16d87551f721d94342870f0a46550ca3451b18ec25554a1f93a69e3745f49d34fb18ec61d5c6e883351f621d5c6e883352a563e7c78d8761059e092c3ab8fb90eca1c3c6e88335236253543e3901d0d4e5194194803321ae42641848e6b2332054482692b51de53c6e3ab8dd1066a3ec43ab8f9f0eca3c6c7dc86850e1e46c46e88373066a148c73c8f4b0d4e3e4caac8fcb096e0cac7aa815502a2055c0a98ef9215e0be417b8309243633bc90e92dd00fa0b9414a9465283a0df46244dd1a3623ee42918f9f13da2b4c5a48dd11a26460c2cb8b6725b61cc48be876315ee4e9c89e82d3041e23ac919953512e61d9459b897b0e1e1a147248d2520ce4bbc3b08ac31c2653941258a8b1f1e3f0478992db22fa3e7c7dc876305a6083c977876104963e3c7e0913d015202943b28685230612fc91993a70e621ccc2cb91b123c6395c18a924d29d20cac360948519713c4e5c890931e2645f43b182d3041e1d841258f8f1f82539454587651d9a384c5618e490d0a1c3c59b93a711d654d47ec913d24662bdc39887330ae2394ca5191af19aa426427c8a771d0633ec979940528f634da789cf130b5e45e49fd8a77277645fc55094071bf641fca2d91af12ba42648cf50939b863caa977cf9f25b645f47dc93a711d654d48c18dd1227a48cc4b9897b1a4a419c3b187651c921a1459b8af70e621ccc5b38d13169227b456992ef2aaa2a2c53b909317224124a7791790e364fec7b28f9f1a26460c96d8fb922fa44f453b89ed274e23aca9a85970a463744919897312f634948338765212641248bc93fb22fe4bbc54592e32aaa1a14a77871b288e2e447248b3715ee1cc43998b67169246c4569905725b645f47cf8fb90ec60b4c107824b1f1e3f046899183227a29dc4f693a711d654d42918dd1246625cc4bd8d2520ce1d94849904922f24fec8bf92ef15164b8caaa868529de1c6c5c88e49097e2cdc57b87310e662d9c5a48ad309ca139c7c8895d28b63efc9a394af14fe235c9288a931b8648bc9cc8fc2a0af3c4c82b8d272732346c7e18a9314fe45043b182d3041e092c7c782e105ca1a1425f870f283e4c1c8cf9541283a3c6c13b8115185a46d49068cf71d0145064ae945b2a1d3d9656091c71eca1d943878685297a392425f852309ca139c8a08fbf26d64d1c9f794709ecb415c9cc93bb1eca39ec6fe90869f7f261c94e84f11f7e4552849d1831f724b6c7cf876322fa44f405480a50eca1c3c34294bd097e48cc10782d3274e1cc439985972362148c8f1909304be395c7e08315249a0caca428cb9081e14f2a42c76304be45f42cb8571229652146dd52db9ba23ee48c18b671f3e344c5a489ed15a64b6c70f87611586384c8878a8b0eca1a1472491ef166e3b7c3b189ed23063ee46e88ec922b2387c3b092db09ce1d943878523236231c4887917511d654d485b8d2520ce45e49fd89c3166e47bc72486851516384c561897316ce3e7c6898b4915a6083c53b917f1c123ffc7c8895d28b63b644e594f3268629fc56d920515da43f48048d5f201a47145a78b5f1d86340c6c193cd1aba2d6c5a68b3d15ee47e276fcb9129ce1d8c57b93a711d654d485b8d2520ce45e48a093fb1dbd3e4627c8f91233d47be7dc87650d0a148c70f87610e1e550c7249183221e2a2c7cf82db1c262b0c6e892db16ce344c5a489ed15a653548f78b910ec62bdca3488eb2a6a42dc692906722f24fec59b8edf22832cdca9a906722f24fec4b98a7725c645fc7048fff23da40348a08b5f169e47149078aed15b651546368bf527de4d4ca389346a21f3e7c70f87611f72) (ReplayFast.packedGroup 6 0x51963ab875921e625cc3a9875522c223ac4af89ef11aa26ac7e94f7f88323dfa69cd54d1a713d0e7a1875ea69f2b4c70990d89fa323543a9875511d645847e84da392e61d643a9875522c2368a818cad3206153e63b387210d0a1c343148e0ca9b72fd463693529ebf3d7c3aa52458ebe49148824fcd9f9a4f744f794bb29b653e44ae5093a1e61d5aa7cd0f329f13dfe20584851efd4f6605e80bb27b153e64d5942c9d632b4c7098eb09e873c6c3ac4d079c921d9272ac3850ee2395416681bb1a0d4c161ac9304aa7748dc2209104a05f40bca9d53a79c2635da744c7610cc63a229aac6c326a93abe7338eae9d1310347444da391aa23ac7128da2a65f1d4c220859f272d3d7e2438f5ea78f0b2c9e353418ec64d04997514f9fc63f6269cc8d50ea61d544758d389c4b23547128752a21b2a2c9fd92e3298251549648e6722d1306e60d8ac698f72cf463d910d202a360c8a78fdca08b092c1c59044aaab1d8c125838b2aa934e68b08d389a772cfc63d4c8d991a36b29e2ca771a71443672491c4a13b1d8c107927ea79747eca6b90f1279640b29bbcb5f167a2d348e293769cf31c4428d87231cf14a26aa692889ae335c46be54a186625282647cc8b191d3b4676887649d872d9c7614d71a27235c26b9cd7322723f3290acfdd1b05549659e9524a01f29dc8bf4ec3a01a4bfc80a8b5f1b063b0c7ee5033a0662d7286ad0d5201d31ee86a8b50a38b47148075525a38a2d429facadd15dd400e56d90029fdb2b6c5774fd99fb23fb27f2cfe51fd940565c890149fbf2e447ef4fdd97223f7266bcb9320293bfe5c98fdca71f02bc9c751f588de47d25f2cbe51dfd543ea87875aa29345246c2cd7d1b0932166428cd719d93f367e693f4a93f382480053eda7da2b1a768c7631da23c6c1c287670a460e34387949f2a493b467688c7b1e361d9c291921498f731ec3b182fb05fa427489e4ed18ec63c6c7688219221a31ec17d876305fa1d8412a93c51da14436a55925722193b467688d3b1e3617849d387550cf61d843b1803306523d0ca7c909b21261834312934f1a761d843b1946503ce31ec17e825519b94d3e3b385230e1e1c849a74ed1841e1d8a69dcd3b0ec231ec3b18ed11cb6424c82e82f705f24332768d3a711d625746b98c7b0ec634ec78d8ed10ec20b3ca5592571bde3ed45a48757182e44bc4b9945b16ce2a2c78589ed2a6a337c9fd8e4915ee2e4459b8ac31a2629dc8bf8e0926513b463b1876118f60bec17e825519b934ee107876298f71d8c63d8d3b0a463b443b1913f1a9934ee78d93a71a761d543b1820f1e821d5c25f859727421c5c89d927720f217346444d3b8ec631ec3b08763041e4e9c3aa8f1b0eae165c25f8f411a761d9c291870f29561a1431b863524ae54947a2907320f2364476d87330e621af435f8cb924963f04889841b1e2e3c9c7954d3b9a76514c8494d3b9a761d843b18ed12a7a083c3ab8f41097e49dc2cb9097197e3a6c29092d89d371d8c76887612a7a083c3ab8f41097e49dc12a9097197e3c6c9d387550cf617842cb8e9b1e66429c18a8c750da6183466790a9244a31f483c85d71922324c80f907d19da37d47d38d5898eb1d8c1078312a12f3c6c9d387550cf617843b1820f212e0c4a7a0c32b0629322664490a71e8233b296cd2d918ea3cfa7a1c20f20513b463b1875d1da23d0c1c294e69e873c6c3ae8ed11e8648cca3a8c311fd548ce3b38725243d51d6a3a87629e871d8c3b08ed10eba3c6ca738c311e863c2c91992489e871d743b18ed128ea539a768c75d0a2e1d8c78d838d1da23d0c3b18f1b0eba3b441c6824b1f721d8c125838d066a083c8678fb506253ee68498f0b246636427a1c761242a30c47f5cf0b246644f2768ced10eba3c6c28b921528ea1d8a768c763071a3b443b04c3198623faa83fce9720fd473e87c91ce9f4f3e9c18a4c8f991e3d0a7d3c59728ce3e9c83c90a8a9ab45f4a6a901ca493083c93f541185965042915c973245650ac4eb89d91cce4e7c2b494049e373c6c9248fb926561d9472c82f50ece148c78d87530ec649141c5935124261d8272cc7571e361d8c601932b9e3649249958e590ec21d4c2088765299a1d947248b3711aa3f847ec8e590ec21d4c20885991e361d8c1c58af726561c44560852316923ee47e3875712be52246be90671fda29dc10783291bae1d544758d7f22c238849878ff120be3b3c0d181a72632069405d80bd15163f0472b909b17223d4c3a98763263a54fc9b492d31cd2461a7a9cf5321d245fc9718e0916ce374c9ef505f9e363ee499585231cb21d8438887572912375c3aa83290ec6083c3a984110b320e2c7e3939d1bc6417c783938520ee0b241688fc925f6465c0aa95190eca3c6c7dc932b0a4639643b087112912375c3aa87530b321d8c1c5820f273a41dc208938520c60ca439185af2a7e383c6648d2aaa331d74a8c9151275a4c2c8128cfd0342411c9b993da9baf1d8c1c58fc7016e375c69e8fbd284630ac61692871e71332e3068ccb27195556aaa87629cb33c6c3b1838b049655566c8820f2aa94cae7dc8f1b0ece1f6417e82fb2656396489e532b8ece4cac3ae836f1e3605cc7dc87d90eca452c17d82fd1f8e1d4c2cc8e05097e1d8c12f920b250239d422094a51e363ee43ec82fd05f61d8c9059350a94b)) (q (ReplayFast.packedGroup 6 0x47eca6b8ae315ca43c49b5910120594ddea058765166e39249bb5003a0063f7c6c18fdd1d962cdc8194ff78652426a9cbca8b267a1d4c2d194c1218a2b0c81393971fed395697f944899bb530466e910c9b5b1d4c1e48daca50b4d749425307a60e39543ad91c10ebe3c6c3ac51c18ec64b5c8e0820f070a097c17194c30ec23dcc6a590c70ea602ec05e8e57231e1d74722875727121d92722c3851c89431e3a987610eb6104437186f50de6431c7518d950ea6482c17e876524264f8a6cacd950ebd4f8e3ab93e325714c1e3ac93071e361d6a983c7590ebe4c1c3b1838504be1d4c6e582fb05fa511490587650eba36449c487609b9727bc46a8fe10ea61d8c12f83850ebe4f3c3aa916111d635cc83389ab19364fec922875b1b964c1c545918f28c21d744e08eed21824b2499e930f26fa1d926e5c7591b963c6c3ad4f87841e1d4c24383c9272e3e1c6a592b09b97395437a8759260e372c3a992130ec9372e3b08ac31b961d927f2cfe51ae23482983c7570ec6083c1c293071caa1d643ad8f1b25aa1d7c3b1838505f60bf49058765213a361296ac75f0eb61d5c3b1820f070a1d4c37986e325aa4c6c84e8de30ec244d42088cb69cab39543ac8f1b0eb539563b1875f0eb239549ec91c09cab39543af88d51fc2508c47587530eaa45846b9906713de1d8c12f820f070a2a2c79d935117ce02f472b875b1356326c92293fb29423cec72a87591f5e2b0c6e58764a943463c3ae89c11dda4304964933d261e1d949bec763070a083c5f39351017a395c12f918f0eba4df45a4875315ee39249c48ac329824d3c59b942c9b971d8c3af820f070a2f9c9a880bd1cae1d6c68f87530b46097ca1182cb239648dc5fe8dcb1c921d8c1c2875f041e2f9c9a880bd1cae52849e382e105ca097ca1187550ea6384c46a8fe111d645846b9906713de2bdc569817306de4d2c8a9930506ae2cdc3ad89ab12ba314c64d92451afe45243b893fb297253cc61f91ed298226149a7920f238a389c5a492ff28923f6c92d934d16b643bc8fd8ad7183625cc7e94dcb8eba3d7c8684f3b9caa1d643a98763070a1d847d7946105f60bf4a22876527121d72a30c7610ebe1d4c3b1825f070a463c3ae93890ec93ebe3af94230eaa1d8c10783850ea64d7481e941b1f5e0bec17e82f50692482ca3094450eca3cec6e5875d297a349c391870726aa14c474793669f5f1d943b1875f070a083c81e94230eaa1d4c5fe870d297a4a54734875b0ec60e143af903d28461d543a98e790b4610443ae81732a763ebc1e3950ca943083c19094a09cab1d8c3ab875f070a395498d93509cab1d6472a87650ec2506c3ab875f0ec6083c1c287532a564c6ca1b939d190d39566c28764a6971d7c1c2817326964c1472a4d8595a623547f0875f284623ac3a9875522c235cc8338fd912be36144f793fb1fde2b043b183850eae35fc89c90f3297653047048e8d1692083c57b8e492a56507c98d83371bc638f459b942d05a2333486c4feda1b23fb45718ae521e22b5c33893ec9b5b121c6d64fff9b6652ea987cad31c264c3c7778ffea8e72b04a394c6398c65412726c7531c9a50946fe542b93861d5c4af90f32855424e6b989c30eba37a484993469ee71d8c12f8f72aa7354e43068c8b19194e3e0fa81f1271e339a987ca8b261e29dc87d50c595164f248624d2f9a5e1d4a89cd0f3135636ca9eecfe11ae6419c9ee91391b0934be8b4940502a2102c69750d18eca1d4c28d870f21a2477262dcc5b204d536e4e18da529b64312630cc612a3e473a6b7cd6f21ba323c7504fe98ea6168c6f98e8f1fd233a297ad2f51c51400680092a5267d4a5e3b1875f0eaa2f8c94b816f27f1440e3b1875f0ea602dc9ce9103255d4a5e3b192970ea953ee3af8763016e4f3c992825d29f551cea398c692795306e5458c1aa5671d8c1038de31ee609743af81c9017a482c875811525663a1aa39cac10ec247eca3993cb95164f2a665c5d919953dce3b182071ee53bf65fa8c6d1df935d66ba8d73268e35b44f78f1b12e137563a98dd52175431653b9428a01f384c800542da41e34548068cd724b64bfca248efe9ae33f846b887589fbf2d847ef548f96c2523a765cb611d9551265af948ea0072cfc5a64d79950235e266bcb6719ad40565b390149fb72d9c7ed4d1b9a36400a99fd33f2005382670490029fff346c7ff530fa67e3ffa800d33f200136166c2930ea7bb4f749875429a85251226c9d42915912f967e38314a7f34fe43b15173a2e61d6a9e3d3c70ec52f8e5f18be49b0335cc4b98d811b2650b43ac4fef9fde403a922d3fb1fce403aa16d42d227245229bec2f506d6093c8c4937ca16342c43a95491a27e3ada9e2cac3205d4e8e94e90f92a05473e54591cea9b7536ca154d179a2e4e8a630ca8b285631849e24d6b8eb61d7c3b2870f097e0cd46b5868503921d4c2d1820f2922491497390a3227e53c486e83c9218a14548a251cfa39e4f125f3c76301762f9aa76c7670a3653b2820d0411ef950564e1875d282a33ac8f99026a2b7495c8ad50b1878e42c26b9cd730eb1440633591011a7144660599118aa5f1d8c107838b2a5e4d448c4920aa2631d4c89892ab1d1e4e5a885d13f1d6d42b6856875ca4bb1d8c92e87a5221545ce205917299bb4bcc9644c7ba41e34545b38b3718f5) (ReplayFast.packedGroup 6 0x383a944cc1b27822fd463692889a0f341c86a4c6194ee3182aaacc5712ba4a5c3ab9555261e2a2c46a8fe113563f8c62b895d1afa326c94b955513de4fec3ad87570eba1d4c3b190451afe270c86094f3267a1d548b0924511d60e2c57b93070ece29dc87d875912e6536c9a7920f1ad64e5a987cac30eb61d743a988d50ec641146bf89ab1afa270c86089ef29e63f847f18c9b27f653049a7924515164cf49878af7241e34543aa91611fa223ac1c58e13260e1d9c569940b23f62b5c60d927912e235ac5a48ec2a72f2d249cb540b8ec60e2c983940b169254bc1818b3716ae337294bc761252e315c3ab875327121d92757c8d50ea649e47579026a52f1d743ac875b1e364c1c3b387610e221d4c2088c570eae168c3b1820f07164a5c704947d220602dc9108dd49c13315c3ab875b0eb23c6c3ae876307164a5c53b875322c22bdc56988d51fc226ac7f1895d1afa326c4f7924515824fec4b98d872a1e530470489c3260e1d9c4758da324f235ac5a4900698af1d6c62b8ea51a0a49743b04c578ebe3c6c3ac4ea59a0a1d84752917d18ae3a948be8d0515862b4c3b08e1311aa3f844d58fe312e635c464d875b0eb23c6c4f7924529724fec8798a77151638947ff94c1269e1d944d588d512e635c43ad87591e3627bc8798e251ffe43ec3af93070ece359428d87231a0a1d847098ac306522b4c3a986850e1e4474a76876315ee4d4492b820f0596483c91b94ff21364f1c8e58d1516924da49bc8f5f222a34bc74c93c128ca2b5c9cf91fb206234ea752d3070ece3a9434287649d4b1d6c98387671aca1c8c752876499bb549486a4d659aca1d6c3ac8f1b0ebe0dfc1c1875d1a0a1d8466e95370eb233746b2875b1e361d7c1c5875d297e2bd459b8d0515862b4c3b08e1311aa3f844d58fe312e635c464d89ef27f63f9c53b917f297247b44e190c122fa0ca46d18bf0aa6f1d640e49537297e36fc19c807f186e470c9cd911905de4b0c788829903024e3a66ecb370eca39246b2875b0eb23c6c3af838b15ea34145618ad30ec2384c46a8fe113563f8c4b98d71193627bc9fd8fe714ee45fca5c91ed0eba270c8608cdd269e483c8e2930722fa4ecc88c9188a7672cdc3b28e491aca1d6c3ac8f1b0ebe0e2c57a8d0515862b4c3b08e1311aa3f844d58fe312e635c464d89ef27f63f9c53b917f297247b43ae89c3218233749a7920f238a2a2c0e490f3260e45f44758da3276643ec80a8deb1fba512497f9525169247ec941914515ae2ffc0a88c1b27822fd4a0a4bf184121d947248b371c264c1c56993b31f124d3c90791c5202a37ac7ee944925fe54945a491fb06662b5c18c92f506022fc48135189a02a37ac7ee944923124bfa66ed3fb19b946265a49189215935963ad8d651e8534ee69d9011200535963b28e49166e270c3ae8d050ec2384c56188d51fc226ac7f1875b260e2b4c3ac89731e3635c44f78c9b21824fec6b29245297252ec8228e5d15ea2d248f6900d202a360c7ee944925fe483c86c94c125924bcc88654bb9a0a2b0c56987611c261d6c3ac8f1b13de23547f089ab1fc625cc6b88c9b1aca4914a5c8a8b27f6270c86090f3166e1d943ae93071c4a368ca5d94c1269e402463d87591aca2a2c78d89ef260e1d947248b3718062d2480690151b063f74a2492ff1d62306c8138e6725e645a49e08a7721f531ee57a8c7b14ee47ec87d8ad72782316c60d510d94ee443286ad0d524293416682917d28e653ec3b293070ece1d6c28d8e7124ae4f3c3af8f1b0eb139763ae875f039601fc6888e5d042a08348758d1ca9f71d74a398d0522fa1d6c3ac8f1b29f551ce3ad94730ebe3c6c3ac54738ec651cc3ac8d0522fa35948798329041e300c7fb93070ece1c8c3ad851b0e2245f41078be51e72495c57b8753169223547f089ab229e3f8c475875522c235cc64d8f1b13de4fec7f787652426257c6bf914929764cfc165863d2562472c7bf9356a67f1d947248b37260e45f45698ac114ee4cfa9abcf5f26ad51cea398762a72f2a2c971930715a61d9459b8e49267e4bfc5609449261e3f748f68d83201a4052a39d4730496083c68282cb2562384c6018b49260e1d9c8be832917ca1d644d588d511d61d4c3aa91611ae6270c8608fe1229e3f8c64d875b1e3627bc9fd8d651fde2a2c3888ad31b464ecc99e8ec321b243149cb9464a8e7300c5a48d0522fa1d646b28af715821d947248b371356235447587530eaa45846b989c321823f848a78fe319361d6c78d89ef27f63fbc9838ad314ee4cfc6d193b2a00f2b0460d8ad727ea483c80394732817502c80890151b063f74a478b3721dd4cfe54592e321f6530499f91ed201a40546c18fdd28924bfc7f6920e9a0b1d6c98387670e2234143ac8f1b0ebe48f43b14e559caa3f7291ec767041e48f4a3e950a9a0b1d6c983876711aa1d4c3aa88eb22c235cc3b187591e3643cc3af838b1a0a39e453b8d651b6625cc7124db391aa3f844d58fe31936484454592e30ec6300c5a4914f1fe245fc6d989c327aa1d743ad89ef29764fc47618af7241e2a2c87d89ef15a62b04a608e091a2a4c343b18c0316924c1c9bb4ec395ee483c3b1838b260e4c3c68a8765166e3924761530da8e6409c73392f3261a4b348d593c2a8e72b0460d8ad728e5485680a94492429535e4d5875b15a6))) (q (q (ReplayFast.packedGroup 6 0x409c0998ee72a993ce687988d51fc226ac8a78fe311d61d4c3aa91611ae6326c7f789731c4a3c6c33d8cb7041e1d9c3b286850eb61c3c7248b370bc22a2c3908be715863ce48ad955f13de3f34a60933d1caa409c8e9954d07b25044312860c9d5f1d5c4ae90ffa1fe530499e8e551d5e27bc80e8579263d39565458c1b27924e9c8078e54a4431d8c8eb87670d0a1d6c3878f1b0e4232dc05b915b24423ce276bced7060a54bc65b4ed79dae475c3b387650d0a1d6c3878f1b0e422f9c65b8763041e36343ab84bf062a45bc5fe90a324ea4d7c9448f1b0e42479c34285e10d621d6c3ab84bf0ea6168c387867b190a1d6c3ab84bf0e1e32fc91285d32032405c2fc8c591ef532166428d6f2672102c20d85271bba377c74352898eaa02dc91092889daf3b5c3ac5289a2b63ce26b4cf1b0ea6370c6b44f0b9e361d4c6e18f0aa9e72a2ca7990fb25113fe67fc917f17ea31b49a99210a3af32dc96b8cb70eb6475c68f87530b463c6c84e955f13de23547f089ab1fc65484475875522c235cc64d93fb0ec60b2c107825525a63f0405e80bb1cae48dc57b87651c922cdc5f38ac3151649147cc875d13823bb47af87592182368ca1c9027267a53045fe93c91836434480793a7217a2d24a164f99996e42743b180bd0176395c0b98f99253e1d8c65b909d017a02ec72b8f1b02e6379c3b2875b04aa519c2f091d71a3e1d4c2d182cb041e4b4c7e092372a421d545f3868526ba1d6485e831517fa45bc8f386b10d7649d49af92250ba6406480b85f918b23dec7af911c98b31d6c62c8527288635ba94fc763196e427405e80bb1cae083c94f51d78ec632dc84e80bd0176395c3ab820f253d2f9e78d8be7070e0e3c8eb876497cf32dc3ad876317ce548405b903c97cf3c6c5f387670e4218a43aa85e126464c6c3a992170eb61c442d1876308221d9479784bf0d0a3a1c8988c451e361c8431485e126461d4c3ad85a3041e104465b8bfd062e5454831824b1f0d2f9e65b92d7196e1d8c1078be724fe02f472b931b271232dc3b1820f17ce49fc05e8e5726361d6c3a992371a3e168c2088711234e4a14858864d24ea0c529c4c7530eb632dc2d184110eca4e2475b875d227e3e6298dccb724ba3c6c3aa875726361d9c390875b06521d8c1078be528d61d74865913f0c521c4470687530822178433d909b26461d646e4910529fe54ec91a93372a724bc298dccb70ec6083c98d927e9cab47b472a4cb78eb632dca11876127221d8c05b903d8ece3c6c81e922121954e461c58762a847508c65b53859e3617843a99385272254e265bc7610eb61d543ac8cb70ece36b4731838b0ec5398e19c82090eb61c443a984111e36398c81e92e70eae1d94a5e9295242e534c73485cb1fd136b678d87610ece18a43908753082217849918763041e0e2c6d687630716300c1948f1b0ece1c843b086290bc24c8c33d87110ea61044107903d1fee383c865946b1a8a44fc6e4875d195e54ec91a95391b5e33b46698f7c9b5b40f43ab90cb28d6168c89f875d2a7636b43b2924720c62ff4a8a92e6996f0e1c3ac87610ea61d8c65b8765228e4f646704cb78ec6083c1c387530eb61d842088f1b196e202431687650e2e54ac3a98f1b0eb61d643b187610eaa32dc3b28a771c920e1c1078e2716922cdc31686290cf62a2c4b98e2515ee23547f089ab1fc645844758d7319363bac2088ac1229e05cca9d949f0ea61d641c3875502e654ec3b0875b0eca1c5c1078e271e36178433d841126363fdca7e95071c2a4dfca9c8cb51b86332c9b7549f8eae25749c485a31b5a369c87489c323a63fbc87f94c121f6527ca168d772512306c4f78fd71b864e8aa95c75d27121d5ca95931b259e4dfc7944cb78ec6083c1c387530eb61d8420887650e2e32dc3a98f1b0ec21d6c3ac87630eca1c5c92a8e49070e083c7138b49166e25cc57b88d51fc226ac7f1875522c223ac6b98c9b1dd61044560914f02e654ec772875712ba4e242d18dad097e43a44e191d31d0e3fbc87f91772982527c7ba8c6921f232b47eb8c1b1aee50b4390915c9eeb05cc3b187611b5e0dbc7ba8f4f04be0a449694cb78eba4e2412f87572a564c6c65b4ee58ea63c6c3b0875b0e2e49541c38ff72a0e1d6419483871dca3c6c2f087550cf61d4c3ad8761082205cca9d94fd2a7232d43b08f1b0ea639a4a9354fda46a1664a7e53d9a7b254c470a4da7897e1c5c2e68da724ea0c52a93d527208132de9bf8cb6a08336bc8204e55a01a395278dc75b1e36555492e8c569e371d7c78d87589fa323544758fd124f1315e3b0955518ae1d5c3a98d7f27121d926bfc763071608246bf875d0ec60e2c3ad93070ece1d84388875308222b0410487570b4625743ac89731e3640f49a08765297a35f425f910b253a34a4a9d8d97256535fe3aa93410eb135f6569875b14ee23547f089ab1fc635f464d87531afe48448b088eb1aea42d48a78ff124723bbc7c48d1b13861d8c1c58af711d61d6c53b875322c210444d593070ece2b4c46a8765166e53348f689ef1fa64bd456b93f529ae483ca928d06aaab1d6caaa875f1e361d6272ad015241e395492d5555aaaa315c3ab9297260e1d9c3a98763041e0e2c12582cb208a4d448e592371ebe1d9488ed03d0eb6146c39187530b461c3c88e84bf22e649ec83185d92146) (ReplayFast.packedGroup 6 0x17846b893251e12395c828938520c638e26b8cdeb15163c6c3a9909d14ee23547f08d7119be4fec9718fe51fde1d8c59b8e491b862d243b0841115820e142cc820f15ee17843aa88eb1c4a458433d9093245e54e487d94c120c64bec8008e0f266e38c48f6871d201a335c6c18eff28924bfc9078d7718364f04a1586cb2731361e4b98d8721d21d4c2cc909d0ec210443ab9491299a1d8c1c2820f26422f8c9978da0a63b1d743948f0b263a0ca47fb9507243239849928e0f26d20bec7848db1270a4dfc8ec90630d2e3a2298ec753213a1d8498e85170e2e10443b183850b32083c3ab84bf1b4e49ec1e4825f28ed318e78d87550cf6318a997c0b11cad361e87488d512ba361c3a98599213a1d8420887570ec60e141078da7097e35c47f28a770e2e370c5608deb15163f8499791d919be3fc47fc8c6b1a522f9c4f64c6b9e3619ec3a984110ec60e141078c6b04be47d2694cdeb151623547f087170ea6104425f85990ec60e141078da723b2337c9fd92e313862cdc5a48af71a5233b49a393b122ba43eca60900123da43d49078d77135653ca874c8d512ba361c3a9909d0ec21d5c3b18385041e369c59b8fe51e3629dc6e18b4915822bdc6f58a8b0eaa23ac78590e922c219ec99793dd13863fbc97193a318c633b46b690fb298240048f6915d21ea483c6bb92f517ce27b28aec4bf1e361d4c390852322ba32b487b509d8eb21d943b1820f070a41ec78d8763070a4274aaf89ed11aa1d4ca90875522c223ac4b98e2527ba4fec6f58a8b041e095416592651ad2424c99e93a11fee29dc87d8fe11ae6419c7ec8fef138626ac6d18da5201e541c8798b491c922bdc59b91ed201a338c91587631e361d4c6e18deb0bc254843aa8a77041e09541c282cb24ca35a43ae8c631692392446a8fe111d645846b990671fb24f7484e955f13da4fec7f7859915ee4d74a87522b92be50ac9158d93274e483c97f94491fb64d346c18b5b1dfe43bca0d93c499c739245a48f1b0ec60e1484e955f13da23543a995210eaa458447589731c4a4f749fd8deb1516083c12a82cb24ca35a4849933d1b864e847fb8a7721f63f846b990671fb23fbc4e189ab1b4636948078af7166e47b4806950721e648bc67187631e361d4c6e18deb0bc254843aa8a77041e09541c282cb24ca35a43ae8c631692392446a8fe111d645846b990671fb24f7484e955f13da4fec7f7859915ee347ca878f1b1bd617843068c630ea61664390870f2346557499b873121ca41fa671c95f285648ac6c993a7241e4bfca248fdb269a360c5ad8eff21de1c848d18ce3266e40bc3988e4d1585543ea878ac308224cbc38b8da7196a540a9aecdeb1e361d4c9ae8df30de64bb29d0c8d52a4238943a9875522c223ac78d8763070a4274aaf89ed041e095416592651ad2424c4e1875d1b86318c5a493a11e361d8c1c2909d2abe27b446a87532a421d548b088eb1c4a4f749fd8deb15164cf44ae875713563f448628fe11ae6419c7ec8fef2792403c68f8e490b322bdc59b91ed201a31845618dcf08221934997915106de52448318e031f8e46ba9d0cf1b0ec60e1484e955f13da23543a995210eaa45844758e2527ba4fec6f58a8b041e095416592651ad2424c99e875d12ba270c3ab89ab1fa243147f08d7320ce3f647f793c9201e370c6318b491c922bdc59b91ed201a318456193a1265e42c4687906f20c6345a630cb3712ba1d5c57b8deb11aa306c9d3920f25fe51249a68b5b21de3184817550f95164b8c4e18b371356543c86094f321f653049d3900f28aa402490790f528094bd66f58a8b21f625743ab93c125ea2fd46369353275d37ae6f5925d0ebd37ae6f587590ec60e14a9892d70ec15156a2a93c11df931ae6358c691e361d4c734945898c73c6c3a98c6918c537ae78d87670e4237aca1f94e5203a1d92a1fd25d0ebd37ae78d87670ec218a46f5943f2a621d626f5d25d0ebd43d63b28b3721ea37aa77ed00f274e3bf2730c2fd1cc144f689e875f1da21d6277ed1ed241e37ae80692ff19ae37aa9a6cfdb269a360a6f5d4491dfe360e6c1917d1bd536966d28efd28514bd69e08efd25e944f63b1838b015644f26bbcd772a124fd292ed25d07161d8a954c75d02360c1c9544be797ce475c65b875b1e3627bca58915b295549765f3925d196d2f9e78d91d70ece1c845f38ac3196e23547f089ab1fc61d6c3a98765166e39243428ed71dda53b492b915b0ec62bdc91b955f041e02dc4f7875912e6498c3aa88eb1c4a35c47af916127ba44746c0924527f61d5ca3292c91a2235e48628b491ca93b5e76b8b4913861d748eb87670eca1a143ad870f1c922cdc5458f1b0e422f9c5618cb711aa3f844d5914f1fc61d4c3b18af7041e48843aa88eb22c235cc64d90c112e6368c95f8fef23ce1b4c7fb92e70eae25749af94f121fd479e46a8fe11356453c7f187650eba488447587530eaa45846b98c9b138643048eb875b0ece3b5c59b8af71b464afc7f7897316921a147248f1b0bc22a2c3908be7158632dc35891e7266e32bc757876523ae1d9c76b8f1b0e42479c46a8fe11356453c7f1922111d61d4c3aa91611ae6326c4e190c10eb62cdc57b87591b464afc7f789731c4a32dc3b182cb041e2d247248a8b17ce2b0c19490f31e72148c6e489ef1f9a530499e8e5528ca)) (q (ReplayFast.packedGroup 4 0x4d4283dd07b24ba1d7a83dcf1b20f64cc4a7c8764a66341ec3b38f1b0e424cc4a6a8764a6631d8483d933128a240a43a98f1b20f61d9c3aa8df328a21d842cc8763041e1d94a5592570c6a364483c955f1bca526c6938759066a4aa418950298eae1d8c10790290eb14cc63b182cb1e36083c9988f9529561d92a28d07b0ece3c6c390945129aa1d92a28d4510eba3c2ca9487609e173c2c3ac5451a0f61d9c78d872128a253543b25451a8a245843ab8deb0ec951463b08763041e5142a94c763041e51426f5c3290ea63c6c83d87670eaa37aca94867b0e421d8c10785e1203a1cc43ac8dc31fee318c9178e0f0c1a1b0c74b8dfca2c323ac46a87530eaa45846b98f1b20f61d9c6f98deb16922b0c3b087210b321d8c1078af70bc22a2c7f08765166e3924a5592570c6a364483c955f13da526c3ac89731386337c6398dc31bd24fec631923929824cf453b90fb201e47b480690151b063f74a2492ff241e4e9c97a93c106523194a0b507b8eb21d8c1c2820f20f61d9484e87610e2e1d4c2088763070a16641078f1b1bd6178498e89730ec60e141078d872432398417d950728823c2aa83c76324320bec1c2820f1cc21d4c6e195072882318aa83c76324320bec1c2925d13da083c73095071bd63fdc1948753213a1d8420885991e36) (q (ReplayFast.packedGroup 2 0x552478d8d410ea641ec91b8763041e3cb4aa44f1ba6a21d843b18f1b22fa0e2c1c2875f0ece1c8490f4d418ece3504388925d1e361d9c3908753088a111c6db525da4ba1d7a6dbcdb71c1955263a9907b0eaa110492e875ea6a31d4c83d93510ec6083c91b9548a6a31d4c83d92370ec61d54220875f0716) (ReplayFast.packedGroup 0 0xeb644f43a98763041e41ec91b93510ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48004009000000040000000000000000810008020000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48004009000000040000000000000000810008020000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48004009000000040000000000000000810008020000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 77, 87, 100, 107, 174, 204, 207, 218, 231, 234] 0x48004009000000040000000000000000810008020000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
