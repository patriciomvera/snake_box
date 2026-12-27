import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722a453889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd85a9248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x12622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xb956b236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x85)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf05d9256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de39c578a7)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xff5f725e)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0x110619430))) (.fork (.fork (leaf 0x107145) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762bc5588b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12689c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x15623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e88c)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xf85e925a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f636c6985b)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb155b2b4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x129822)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x340580a012223846010) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd159b244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x105603262)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c2c857)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11d80a)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x5d03a)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xf45e1258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63746d89b)) (.fork (leaf 0xf21dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8c5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762744d81b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe65c5250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da39462865)) (.fork (leaf 0x16224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c62cc51883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1025fd3f8)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1358ba))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3945686d)) (.fork (leaf 0x1722644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe0dba24c)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11f88e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c)) (leaf 0x1181cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1021e43a859) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12a8a4)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc49883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd4da2246)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x108e0a264)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611421803) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a452889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a815) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x18624c41803) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbc5712e0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x4f01e)) (.fork (leaf 0x14227c4d897) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xf25dd256)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x108175) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe45c1380)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0x15e27c4780f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x130830)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d239464869)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12e8ac)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1422744d895) (leaf 0x1478de))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xea5cd252)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c53867)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd2d9e33a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x106e06262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x134838))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b45582b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e27c4b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdcdb2362)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x11e23445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc05792f0)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x72064)) (.fork (leaf 0x13e25c4781f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d82a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0xee1cc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be36c678cb)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe75c7250)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcf597242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1035ff3fc)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2d4568a5)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc758730c)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12f82e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12263d272))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11b806)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xd65a5348)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x153876))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a452889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd95ab248)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xba56d236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x87)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf15db256)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f23646a859)) (.fork (leaf 0x1ea1d432855) (leaf 0x13683c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe3dc037e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xffdf83ee)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1d439853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1da2f4568ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10d197) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19626c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc357f23c)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf95eb25a)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb255d2b8)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13625449883) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd1d9c336)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xee19c1b827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x105e04406)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc568ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbf57723a)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x6a054)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf55e3258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0x13783e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de39c678c7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe6dc6250)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xce595242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x10613d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec4f89b)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722844c889) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12781e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x11718d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc6d8623e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfc5f13e0)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021f43a86d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xed5d3254)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce38c63867)) (.fork (leaf 0x13a2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd5da4246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xba15426845)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x10960b414)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d22c454889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13e2644b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xbd5732e4)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x5a034)) (.fork (leaf 0x17e2844f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x12c8a8)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1288a0)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x121812)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16629c51883) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1da2b45288d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe05b924c)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x202384688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x109151) (leaf 0xc4d82302)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfb5ef25c)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x106a0b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x1422744a88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xeb5cf252)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x123896)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x132834)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b897)) (.fork (leaf 0x10a16f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1762b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xdd5b3364)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19623445883) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc157b2f4)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7506a)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf75e725a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f636c698cb)) (.fork (leaf 0xee1cc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d239c728e3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe7dc8250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a228448889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x122894)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x150870))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x131832)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3945a8a5)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc8589310)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfedf625e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x124898)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10a60d418)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d22a453889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd8daa248)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746a89d)) (.fork (leaf 0x14622c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb9d6c236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf0dda256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646a899)) (.fork (leaf 0x1ea1d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea394718c5)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1c22844e899) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xff5f73ec)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be35c69857)) (.fork (leaf 0x1021c437851) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc5582b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23a472869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb1d5c2b6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1298a2)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3a473867)) (.fork (leaf 0x12e25449883) (leaf 0x140850))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x105e04262)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xca15422843) (leaf 0x20238440861)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d88a)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6704e)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63746d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe65c5388)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xcdd94242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ce394718a3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xc658523e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1021e43a839) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1422744681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xecdd2254)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xd55a3246)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x20230440841)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10960b264)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x142854))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1181dd)) (.fork (leaf 0x18628c41803) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xbcd722e2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x5602c)) (.fork (leaf 0x14227c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c828)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x10c175) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x128820)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227448821) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 15 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239454869)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdfdb836e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023846c8a1)) (.fork (leaf 0x15a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc4581300)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xfadee25c)) (leaf 0x3943a86d0cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11a804)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de39c718c7)) (.fork (leaf 0x16625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x123816)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x107607262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b857)) (.fork (leaf 0x108a0f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762b4558a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdd5b324a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x73066)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d8aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f637c6d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ba36c6a8d3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe75c738c)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16228448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x122814)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x103e003fe)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da394568a5)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de39c678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc7d8830e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfe5f525e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb7d68236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xeedd63aa)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce31c53867)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124818)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac3382f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a452889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd9dac248)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbbd702de)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x4e01c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf1ddc256)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1b23544c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17a2ec568ab)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe45c124e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1005f93f0)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1d439833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622b45288d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdf5b736c)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x116a2b)) (.fork (leaf 0x1962ac45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc357f2fc)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12e82c)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1a625449883) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd259d338)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b452825) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x106605262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e440879)) (.fork (leaf 0x15e2b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6d05a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf5de4258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe6dc638a)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xced96242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1035ff260)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d89b)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12789e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x10d1e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfcdf225c)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10aa13) (leaf 0xeddd4254)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce38c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd5da4346)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x109e0c264)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 48 1 0 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22e454889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e2644b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15224444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbdd742e6)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x5b036)) (.fork (leaf 0x17e2844f81f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf3de0258)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf21dc39857) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe5dc4250)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14224447889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121892)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1c629c51883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1025fd260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13583a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11f80e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xfb5ef3dc)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1161fb)) (.fork (leaf 0x1422744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12a824)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd45a1246)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1328b4)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0x110619268))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12681c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11e80c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf7de825a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc838e)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a22c448889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1318b2)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2dc578a7)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d88b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfedf63ea)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb8d6a236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149862))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd7da8248)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622a453889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10ae0e264)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ec561421f956a087e122821f843e2a9a192c24515450c064c2878c826f260c09b42e986920ba643f8996843b0874174c76d13310b9e4cb82e790d60b9e52c886e858b2624162c073058b0db406e42c384960fa215cc34106650ab632c82ad9446195a155c2c303b90a76202829d88220a764cd829b8bde195a14ac993052b101414ac231051d0a4632e82918bbe18da144c1f9051313fc144c7f109e50a06070898884fb323c13ecc9104671e2c119c233132509e66388279800231ca138cb6f04e3179c5b8424380b60162013c26f004f009c13b423d95b608f656e82378a122632113cb61044f07ec5b1422196fa08865bf85fa842f2e6410bcb9b042b18644c5420b9716082e0ff8b8c81571544055c0ab132103565a680d59696035658f80d593be2c82068cb3501a3034459b400b801603565a380d5966a035659b80d58412035600580d5847e035612080d5968e035606a820b95ea082e582820b962e082e005820b8482082e112820b968e082e06a820b9692082e596820b965e082e58f820b9642082e589820b9606082e1388af284132c24104c9dd1615035659b80d5966a035657580d5939a2bb2005c27900170354005c24100172c1c005c23f00172be4005c23d00172ba4005c23900172b64005c2150017082c005c21700170884005c22700170824005c00b046f38c411bce2f14d1002e0058a76841308245424227844e2a3a110c2211539085e10b8aac8417082c55e4215846e2b2a06ac24101ab08fc06ac22501ab08e406ac23b01ab2c6c06acb1d01ab2c2406acb0b01ab2c1406acaf501ab2bdc06acaeb01ab2bb406acae501ab2b4c06acac501ab035410ac21f042b0854121caa504872a9c121caa104872a54121c0bd1525035655a80d5955e035655880d581aa090a13cc24104f308fc13cc22504f32cc413ccb3304f32c7c13ccb2104f3095413ccb1704f32c1413ccaf704e32b8c138cadb04e3271c56e42559642095658f8255961209564eb8b0a848b091412aca9104ab07d45494245842a2a52121c5911311090657d824183fa2bf211fc225047f08f45734225847e08961208225844a090e10f8243842a090e55b82439572090e5588243954a090e55382439542090e54a824381722a4a120c23b158d08fe11c8ad4847b08f411fc23b047f08dc564423d84722b5a11dcabf0477000c5604239959a08e60fc8ace846f082c11bc2251575082e10b820b84162aaa10bc221042f085c54d4221844e08861108a8c844f089c11bc237047338bc11cce2d14cd08de0058a74844f082454142258416089610f8aa88417085c105c20b1531085e1108217842e2a2a110c221044b0894113ce2d044f38ac5324225801629ca110c2091501087e105821f842a2a5a105c2170417082c5444217842e087e10f82219c5608867148a62843f002c5384217841229fa10ac20b042b2a1c10ac215042f085c10fce27043f389452f4217801629b210ac20914f5082e1058215842a085e71482179c4e298210ac00b14dd082e53e8209930629e2005c97f14d50026004800b9436002a103c009040f286400542058012081650b800a84070024101ca150015080600482019426002a003c009000f27cc0054005800a001e4dd800683ff00140ffc9b9000d07f600281fd936e001a001c005000726d400340018002000e4d9800283f700040fdc9b1000507e600081f9935e000a0fac00103eb26b400141f3930a07ce4c089a683cf260c0f3c97f1349077e4c081df930a268a0eec97f03bb260c4d041a7915a002a0d2c8a90015068e3d0800683431e7c003419d8f3a001a0cdc79b000d06663cc8006832f1e5c00341958f2a001a0c9c793000d06463c88006831f1d7c001418d8eba000a0c5c75b000505fe3ac800282ef1d5400141758ea6000a0b9c74d001505c6307800682df1834003416d8c16001a0b1c607000d057e302800682bb180c00341598c02001a0abc5ff000d050e29c8006828314dc003413f8a6a001a09ec533000d04ee2988006826b14bc003412d8a5a001a095c52b000d049629480068247149c003412189e2000a08fc4ed000504762758002822b139c001411389c6000a088c4df000d043e26e80068213136c003410389b2001a07ec4d7000d03ee26a800681f3134c00340f789a2001a07ac4cf000d036e266800681b3129c00140d7894a000a069c4a1000502fe24e8002817b126c00140b98932000a05bc007016f125c00240b5800e02d624a80048167001c059c4930009021e003808789220012042c007010b123c0024083800e020e24680048103000c040c48b000101fe001807f8912000203ec00300fb121c000407b800601ee242800080f3000c03cc483000101de001807789020002036c471001101ae237800880cf0df4004405f8486001202bc2410009015611f800480a70824000405184020022027c1fd001101360fc8008809705040024049827a0012023c115000101160408004807301f4002402b80f20012014c0570001009e0288004804b0134002402380920012010c0290001007e0128000803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x2624301cab10c0713245574601955e18060218ab08bff318c2ffc00718c917f664e85fd800a327a2f4ccab0bd332b42f4c5e90bfb095c4cb45e9995617a61328cac8bb7176c2f4c9890bd335a42f4c3731acd176e6b385db86de35a22eac98b0bab17542edc9990bb737242edc9311b9517566e485d587ea372a220c99f088337cc220c4411be1174670985d1840e38521a2ce1b068b002470e433f86520cfe58c833f868a0cfe2e5833f847e2bd2194c33f06531744194c23d065117462e58af2847b2b6c11ec98d047b2b7411ec23d0ba301844c3427d992209f613e85d19336174611a8c8e8b9f179434f45cd8bf2173639c86cc8b972bac2e5c07515d917165a585c5969a17162e585c58b8a07ca2e4ccdd0b9333c42e4ccf30b93338c2e4cce50b93335c2e4ca051999171e4ca85c78562171e10782e48b8712b42be45bd83e616ee0fe81e68b6f08a42dbc25d041916d625786388b6317bc32a45af933216be0cb85af8322234a2c7c4410865093e000824f849e163a2cdc7e1135516564c985958f9216563e98595897a16562c2859583e616563ec89aa8b23264c2c8c7d30b231f342c8c1970b2312f40f945858fae16122c7c21104191636352898c8b17179435245858fba07ca1e6cdad079b0f346d745838ca6160e0ab8583822207ca2c0c9990b0323642c0ca5111b515e64c48579825a15e60a0859e8aeb20344ca45738d3a26320abc64f02af055c3294571855215c615181e68adb1d142b6c5f30c9d15ae69a856b9a6e15ae26e856b908a2652155c2bf05550b0e4ce82c3880a0b0a220c4410ad714e44cc45679312159e2ae85518e7a167229fc633131514f64b289aa8a771fcc29dc2d1132d14e64a7898c8a6f262429bc5a10a6f049429ac5ad03e50cd64cb833581520cd61b3833480af09dc02bc02700af266402bc39d00af0e5402bc0570a6b012c0f345338b06261a1e2c08f13110f0e1e183c5878a079a298c0930a63025c0ee4265933a09963d4826584ca264a297c9950a5f204c297ca51102904964c481258b420496092859c8a5b203c4ca452b91aa2662294c86f132d149e6d68527922636ba292c4250a4b0c24291c8410a47211c0f94521932e14864388521946e21ca1fac3f5133914464ce851187ce144650183e0885b0acc21644cb911e132e44c89aa8087010c265c4cb132514362fc899a8a132f3c5f144f59442169a072c0e5131113c64c884f18c2a1c4a277c99d09df101427244ed902e2652275c99d09d7101c27241c383862642274c90109d3295448244e78bb6174a14ec40f053913961ef899c89c7048c271c1350b45080e6ee82038406377a270c9ed0385137e4c484df83c6039a26ecd3509bb0c6c69b44db9b5a136e6d784db923a136e48f81f289b3265c26cc33509b32824198407580ea1366290898889af341c68e44d59ae613561008d74899b37f426640e1931203860f480e089a7226c268c99709a30b0419844cf941610c2102c2051c0d13361028e04896b243425ac90b13550dbe452836f86de264a259c43f0865129e481899a894b168c252ca1f0b49128e36a86ce8943262c250c6330943057c318449f8a7a13ca216c43f085912762f081f286670ccc4cb449b8d02174a247c95b091d126630a84998e62126632f8656892f197c24bc66313550f1e6d683c7878e36ba24ac94107bd124e3e9849394461f42102ce01040b0814701448d891a2622248c4051335122e4c4848b898e122a247c5f90d8912362ce848d9462167a245c98909171cf4245c5410b3911f623e89868913283419944879322121e0be81c0890b04fc242c16303e5120e3278483948a1942240c331132d11f62be847d946215ea119c233133511ee19a899688f305040f94477931611de3188477948a18ba23ac7830f9111ce0e28990885f10bc4ca41c183822642238c62508e318a415642938526264a126c24d08e3091c0ee406180c211c62858994883f096420f4189830e06260be8189830a06260c4847183ba11c64ad84718d8a11c600084718bee077a18ac319062b0c540f3446f931a11be2ec846f8d3e11ae392846b8e5626aa231c7cd08c729543e84461932211860c2846182a2070222fc581130d115e22d84288893259c221442590561092221c87b088721dc4d54435932e10d61a3843586660b3e16682cf859e0772217c19b085f204c212c82f03e5108e2c289868843194c210c41d0843266c210c40907d1107e12881dc80bb017434f441d8cb21076520865281db03ac076c0ed03cd106e4a884308833117421444138ed6104e48788d687f71fa41fdc7eb03bd0f4621483cf85920f3e16381dc87971f3c4c9419b932a066e407819b8336204a1e4c4430d3d0ef64cb83bd84a60ae21dcc98707730d4c1dcc06101850ede15e83b7857607721d8c7e710dd0a6614c83b1853e079a1d1ce231c6509e613c8c7c874309e463d439b84f231e21cbc27918ed0e3e13c8c748417082c5cb438984162e521c3c20b17250e161058b908703082c5c7422184422e221bec221170d0dee1108b8486f308845c1437784422e02113c22716d90dd61138b6a86d7089c5b44365844e2d9a1a8c22716c90d260058b5c868b0904582433f84822c0a19cc24116010cae1208afe86530894571423984722b4a193c23915a108ee11d8ac4848b)) (q (ReplayFast.packedGroup 6 0x267c097c45d07a1045e0fd8117828e045e09781168c0f34d4303cd370c0f15ac30344f9800213e63d284f98f0a1d8a279c1f909e713e427945b18cba16c23a7c99b0e9f1abc3a7c6ab11f90eee4cd83bb88b20eea2dbc0010b6d16d64c585b58cc216d2219c99f086710fc21944e7933e139e15984e7887e10ca216c42d133d01c60fd84e680b307e402cc07100b10836000820d84220832269c36f09a5127e0fc849e85230a444c542cb933e0b2e165841888af115c4cf43df87be2672353c5630d4f1a0c144457f861e15fe4e5830a8847261c211c57f0847289c21141c79322071e0e181c793ce071a352c98d0d4b1a9c352ca290d491d36219899e89c7138c4c444938926264a218c431133d1d2e214899e8e9310cc4cf43b38766266a351c6a313191a86350898c8e831a9c4c64007800e1d4231cc63913150b7616e89948e7f00043b1473791ae2662399c8ff13351cc6483899a8e4724044cd471b800a1e8a38cc8fd13351c4e482899a8e231f244c940c7818e261a19dc33b132d0cde19b89968afb15f44c3457b8af6261a387c57f130d1c2e38589908e1b20544ca47099022265209bc5fb026d1bee000820c8df3204c4ca4201840222ba231c46313251bbe3e989928ddb1f2c4c946eb8f9a264a373c873132d1b8e43589968dc321b44cb4395872a266235fc1fb022d0b7e16f899485c30b844ca42e585ca26521bfc20106fd0b8e17189948c2307fc30846bd83f20162060c0c1130d032e06589868187030c4c340c5818a261a064c0c9130d1ac60fa802c8d3b21c44cb439d873a26621ccc39913310f9e1f3899c87c30f844ce43e587ca26721f1c3e31339174e0fd85d28d3721a44cb43e987d2267234cc8d913311a5e46d89988c6b18d44c5462f8c5e262a31bc637131518c6318898a8d2b23744cc4207840e25d2147c28f13250026004897a8d271c444c846918d3e2632347c8d31331037e06f898881bb03744c4468d8856267a343c1c7132107260e48990838b07144c845a38b462622319c1f909e5169e2d389888b3b16744c445a58b4a26222cfc59f13111686389899086d716844c4423b8e122642104c36b0413082411dcb5504772d5c11dcb4d04772d2c11dc0d5047718cc11dc20904772d5411dc0d504772d2c11dcb4d04772d5c11dc5b30477262411dcb3704772cec11dcb25047708ec343cb090d0f02ac5854633930e18ce0798633931218ce59a8633967618ce592863384760ce658483399616027e2b0809f813e265a104c63304130ce4104cb3704132cd4104c2090d0f0ce4343cb350d0f1a34343c6330d0f1a1c347c23b0d1f2c9c347cb0d0d1f0cac347c5cb0d1f08f4347c3270d1f0914347c6010d1f0c94347ca9f0d1f26fc550468d86721a3659a868d8c661a364c3868d96421a36592868d8d0e08ea104cb1f04132c94104c20904751a1e584868781222c2a342c9910d0b1c2c342ca490e1d19de4cb867790fa19de2a782e68ce70974339c26303b91996053866581460772324c9870c931c7c324c50708bd191e5e486478cca2f2a23fc00908fd038e07189888537197414d4641883a19060ab86418cc207ca31fc83b0c7f210c4d546018c022aca19cc339167d11062208df68c7711046fa463386722d0211ec23d15bd172e2e58aee8c572634315c5050c532634314c6d70d45189667186258542339230ccc190c331b6c60d460f931a183e36a860f8bbe1a9a306cd350c1b20c469b460b98ae182e0f78c548c13309c304cc190c13306c4f84607907a26aa208c075082301c43624331932e0cc6198841193aa0cea204c4110813264c204c93d081310244cd43bb84620eea302c2770c0b26f41394603933a162620383de8ad326542b4c2af0ad30d04172450b866e142e4fe833087bf0f9c1efc9ff07bd12a641684a9905226aa1dac457133d0da628383698a160da64c3836981960da64de80c6869326641a4c219069310fc1ca41ef8e8207be4c881ef83de0d263a48988867f061c19fc18503b90ca61b3832986d20ca64c483178a3e167212ac5f90c9d09064cc824187e60e5211fc3b51335089e0fa84a8844b2634112c6a7044b28f435142218bba1a7a105c5f104171b5436440e78fe2039e3f781de81a32624068c28101a3272c07340cf862e033e18989a88163265c058c86d0163296c434400b8c06002e302800b8416002e110800b8472002e5bd800b844e002e19f800b8652002e00580b1844a02c611f80b1848202c65ae80b1969602c65af80b1961202c612a80b1819e02c658580b1961202c65a680b1969602c656d80b195ba02c605880d18ad2261a067cae3019f2bdc067c0d1019f2c2c067cb09019f2d34067cb4b019f2bac067caed019f033c1a4c5891311034658280d195e6034658180d19632034659680d181a22d0a194c32906932c4c1a4c3490c0f0354594433f86920cfe06a833f867e181e5968607968a181e0058b5e8c0b085c5d24603974e2eda1bac217174508e61ba82398c0608e619c8239968a08e611c8605867e2cba301cb5b0c070ce4301cb3f0c072cd4301cb370c072d64301cb4d0c0727845a5433984720ce6595833996520ce612a823b843e2c3a11cc21f04730ca458a421f8672087e301821f8c0a087e11c821f8476087e300821e8c0b08f457046038b962bc2300c6010c07) (q (ReplayFast.packedGroup 6 0x21ce2f886cc90e31c74438c6150e2921be204886f880a1c42436c15110db054c155486b8ed61a3a085c10d0217042c4d445a98a2616a62d585a890d324ec12a485f8c42217e30f81de90b7188c1f0485986c62166047833c89d313a44cd45838e22160e37585838326160a30dc61d0c37186c0ef45398cca14e2038c61b00e1214e4c388538a06214e2d5845e894717c4251484f8bc607ca0cec697033b0674295484d8bc61a82422c8b1108b22cc0ef4843932a210e28288438d46210e0a186f89077052c41dc98b10771c7441dc2150b4120de1f98816906b144c41ac6d710671b3c419ca430d9513e645884f89063243c418c91103e508de11b89869033094c40cc0990fb913e63b484f8902f0f8440bc9e907d1205610786fa902708bc37d44b38966267a408c99f10231174408c74b101f060c407c18103b9203610986fa8fc302a429cc3630679111629c8445888a26623eec0310fbb053435847d58aaa18ca3e9c2670fa709a40ee47d190fe1f461aa89948f9f35043e7cd430f9f13743e7cd290f9f342c68a478f93221e3e30a878f8e3a1a4a11dc9910477188411dc5650475032e1f982c2818b261c062c0cb018b271406243e587e60f9612583e48eeb36346d147619b1a367a1cbcd81072f357c1cb475f9a7235323aec38f1a551d6e6888d2a8eb33444692475799d233fa13ec27d19a51d5665e8cd28bff32f466c45e98bfe17a23a9cc1f18691d4660f8c3a8c170e04604460197e630222fecbf3181d0dde1bb8be2842f085c5e145f5975a2f0a2eac217177917465d68bbc8b7b126c2dec7611a75126e1c7849b8ebe349a1c7c38f09371d74689438f86f20e3e3ad8d0086f30c9c1bcc60b19d50c9e13e83278bfa335213ec27d064f0c9c1bcc379071f0e3c643427d84fa32fa193c49b064f0c9c2dec7591899126e24d85bd8eae30da24dc46d09371d54610446d870211b63a98c0a87030e04236c75117e90e061bb83818c022f921bbc2a906ef0e045e842a9842e0aa61bb8bbe848707e4121c01304870edc121421786a2085e10b8bae805b003c016c00d005b07d4016c03d005b093401642a385520a8e3ed82a38fca0a8e15185bc8883187c220c8b3088307ec220c5f50883177424d4389914e1dd20fbc96d0f1d04e60fb813880cb11b4032421f843e0e22122c21f048b2cec122c245088317545a94351843e0d461a884418ba22cf2101c2030881176e2ed84408edb080c3b647cd8bb61db23e5cdab1b751f266d48dba8f7b36ac6dc47b19b5236e23d5cd871b311ea66c38d968f47355c1d047a19a66351a3cfcd311a8d1e766998d448f3734c46a247999a0e347a3cbcd091a391e5666f8cf48f27338467a479199c233da3c6c387199109e662082788f17310c13c4783982e30aa3bccc1518551dde60b8c2c8ee72fac5ff400b80162f6a1c4cb3b06a1087e1c4821f843e2c421c4cb0d164d0d16705834486fb38241a243759c16383a192ce091c1d08261048bc480170824005c00b178d08e61928bb084131dcc104c37504130e24104c37d0413082411cc23916f11dce1928bb48edf0c945d943459c1a0d12102cdff040911066f784408edb37b4220463b9bd618ea3b1cde90c75080e6e382028bb7371410145cb9b82172a2cdcdbf0b350e866b283a08737358c1cd44d59ac2135626a85db8bb635b226ac4d51af11d86691875f9a1e1d7667e875b99ce182e66885fd84fa32ea1c3cc8d070d0e16645838486f732241bd45e9990a0de213ec38f04fb17a413ec5fd04fb320c13ec27d192517f62fe8ca08bd317a4657427998a609e21b2cc5106c90cae627832a8bff312c193438f8eb20e3e1c785ff8bfe182e624860b8c1631622ffc5ff18cd1d666198757983a1d56603875397e21d465f08601979a0e065dd8377842e2eaa1a8cb510489085e2ea8217842e0d461c0835186ee0d465b98351969e0d4210bc2171739175659c85d1961a2c8a11ecaa104790e8e54f823c868b0e8c1a2c3450ba3174470c4345868a38821d1c3a30bab1754300c5d11c2d17561a28e1e8407080c2eacddb0bab17546e84203840637922e5c5cb0c033764300c5d51b9d172e1018de28b37166c2e5cdd70b9717546e6459b840637821d0c3a10b37176c6b843a189aa35f21cdc39b0743176c6b7439b89aa35ea1cbc3970737176c6b5439789aa35da1c3c387072f0e5c1cdc27d19350e5e2fe8ca8870f17a465b4385870a0e1e1c3839784fa32621c3c5fd194d0e162f48cb486f70dec1c2c385070f09f464b43858bfa32921bdc5e919650de61bc837b86f60e1613e8c9486f717f465143798bd232c213cc27906f30de41bdc60b18c10de62ff8c6e86cb0e841b2c36506f3182c62f43658bfe31b2195c39b06570cac1b2c60b18b90cae2ff8c6a864f0e5c193c3270657182c62d43278bfe31a2192c325064f0e1c193c209064f2ddc1bd4325842e2e82122c245064b0e14192c379064b0d945ba4245842e2e7a11ec32b047b172c11ec23d048b0c9c122c245064b0c9430044b18962166e01a89868b2b374c2cac4091ba90dce6ae83739ab60dce1b985959ab616561aa8d5c86e70ba44ca436f86de0dce1b989888b0b1b4c2c2c9930b0b1b5c2c2c6d90b0b1b542c2c5950b0b1dfc2c2c1f30b0b12f42c2c7cd0b0b16142cd43d1933e0f4622c83d0825f) (ReplayFast.packedGroup 6 0x1db22e5c3a30b951eae6bf87aa8f5335fc3d4439b86e60e6a1d0c373074335641d04a159afe360a509cd7f1b09152e2a3854b8a96077a508c1310d7d05261178306828b05140a4c14903b928360a88a0d82a607724fdc98913f7021c4fdc4bb0a6d1ba64c586e98b6a1ba625786e98cc227ea372c6e90dcb1b940f94a0b86de282e44d8a0b912e282e4c98a0b84620c1a504c98d141319e4500c6d7044927f64cd89fd83e627f641889fd8efe129a49ec989127b0db449ec0e3127b0a0449ec06f127b00f40ee4235927a1392119c235046518e64c586398c7227ee51d853e8547338c151c2a319c926ee43e89ba93f3264c4fcc4c713f324ec388406180c22632285c50b132d16ce5a685b38b662d2a19ccb0906732c2c19cc33913f315144c34979932a25e6686897989ba25e24fbc99113ef052c4fbc1e1039127ce6da89f39b6e27ce29389f39b3a36824f6c98b13db12b44f6c7290c6127a66d689e986ae36ba4f3c99113cf078c4f3c08d0d0d0aa611e82a984e20aa615489e78c8e14224f2c99313cb189467849e38746278e6d389e38b3e278e3e589e38eda278e2e589e3840a27763b189dd899a2772363c6c713c7292c362421f8e76087e345821e8cff19fc4c643d792260f5e1eb899a8913265c244c25309130d1c23dc48908f527862b089e18a8603124ebc71d131916563b4852a801709c4005cba70017275c0054271931609c6138898c874716544ce423d931608f611e83a389620e8a4efc355130d2776708834493af08e410445578aae275e28c863293ab10141f549cf9336273e11889cf880a0eca4e6c1d1139b25d4348492b933e24ae22c84b286af24ac1abc92903e50d361a6835786ae26a21adc35b06790c2e03a830b8a3e0c2a4e5cb4d139703cc5a545798af21c4a4e4c03b139300fc4e4c9891393226c4c949c786860cf24e1c5571387156c0ef48f191e2265a4dfc5a3137f03d42ce49bd944a1c3a10ec995043b08744ddc5070a5926e651384ec936f06844dbc1990e1121364d8884d944a21324dac989136b07cc4dac4bd0a6d26ce4c489b38b5626ce28985a2893f146424f484d931a213636a884c936326344d8c6d51363178c2c643f587ea26620b1c69102c7058c35148bb931a22ee39488ba910f08ac37d435586aa221e4438994935f043c4d7c1030af526b64c489ad8a3e12324d3c78503bd269632e89a58bde19422bcc1970e31048e09185789347265c4d1c25f13470d7c19849a183d226224c7c65d131f17b415648db9a06236e68d88db9a5a236a4c2c3ed135123fe4c888ff83c223fa4c1c65d03e525f66d3897d8f9625f646a859f9b6a167e6db859f878e167e6cd8da0824704d4091c1230b3d1b7e60c86df8dbe306a4bdc98d12f71b5c4bdc50504891c964c687258e4a25ee36986a492f334544bbcd291a7909164c682458d42091651c86a2843f146436240d5843e035606a824492eb24e44c649739982335a4b8cdad12e324ac6d743239a6a0c8e1918d3692db119c4b6c23112db0c1c4b6ca11062125ae6c78da092c726244b1c07301b9252e12a894b8bf2252a4b0cbef17ed148e2f685238cae148e0b686ce84c317b4130c6cd04c305b432b425b83d211ca0a1cd350287148c69b412d825a050e09186f88277050c09dc13b0df10566365815982b21b120bdc26102f7096c0ee417982f205ee0bd81dc918f231c34849539326254e375895394a60f2a4a8c5d903bd0f064cd83c19b3a0f061e383c18f620f066d283c19b6a23521dfc3c1077d253e0e7894f839a26a24a5c0f70cad236e3d088db8f9e236e3d188db9aa6236e3d488db8736236a48ac6d31229250e26389888af315e437c48738daa21ca49cc5e5131524d64c5893583a224d62c5898c922f245c4c4491b83e6246e212891b8efa209a48cc1f5067d245e0f480dc922b1b644d549079a5a3502482c99d120b097c453490398fe240e10d8c8092032644480c1e911ff052c0e048fd880a0fa2116c22d0df523ee07d88fb81b6167a460c98b11832374460c8c11321121e0f1848691f31df437748f186860cca474c63111d303f431b48dd947214fa46dc7b111b7361446dc8d511b3364c46bcda51b6923563e688d58b96235610288d58ec6235619288d5899a0df2469c5e50c5d0efe1df89a891a31b5c0f948cf83c62622466c997119b0cdc466ca010665232e30988cb8c2e077a464cbf71819230631788c18c6a23060e888c1842a071240bc817133922fe27f863291572674455c407115522ee2ef869091731b5c45cc5170d9522de4c488b7914222de4c488b78a3e22de263859c916b13ec31948af8bda22be36a86cc8a2b262428ac5ab0a2b14542d148a7914e2672456c987115b141c456c7290af922ae4ce88ab82961392454c99111530734454c1d90389229e0a588a7881e1392452c5f9114b147c452c95b0d89227e0f9889f8346227e0cc868e888b2544222c44513292256087889582061c3a446c691111b04ec2c6488b8fc6222e3ef89aa91132664444c98b11131794444c9310d2d026638e84f0812b025404cc09903b9220638e88818c361c5210dc21d0437086c4ca487990f2220644084b4910b1024442c40f0e21220e1c8874890ff266443fc69710ff20c443fc0fb10ff0424317487b83be21ee42f822690eb060c43ac1810fa5)))) (q (q (ReplayFast.packedGroup 6 0x26322ebc5d713190efe16083be92fb25f44cb48db9322236e39e88da93f702144fd497592820fa20e8c1d112eb25d4318484d909a2632444c3f311112b2e04c89908fab1a0c3eac4ff0fa90f961f2899c8fbb09643ee4837933a20de12988368827104c4cc4243801a090a223c445088d2b2612e888694e3094451143d38fb60f4e2b883d38fca07fa1e6cdad079b36bc1e6c3cd07a526061588981842616da4bfca7113210afe33e82bf89ee0afe2878632849f0afc127c22f049d13e63f784f88197032c4ce47018cfe1c0610a87018e020702031c06100c725fc031477184361dc64c087708beb1dbc2fa4ac783de2b1e39d81c4955319f45544ac583de2b160f186c681bf262406fc0e501bf276406f45538bb21a4204ec997013b1a7404ec521013b11cc04ec553013b02744c34ac3933a2b0e20f8ac187e60f8255fcd5307352af6263864e957302a455c4abb930e2aee01880c89573023455cc09115730ec44c34ab789622ade25680c8956b1ce42c14ab3815e07722eec5dd0ba52ac64cd8ab1921e2ac63c08722955f198432a4aad82122ab607a86588baf175c556c6d50e81030606480c193a60302525c98d1497292c3484aab931a2aae3968aab8bca2aae52589cc955313fc53b4aa786ce0cf21d8c997076321f41d840ab814202ae05281dc81230244055c0ab130d27064c489c181c627064e080e4954b1e8c3d44aa399723302550c52713350a9e50282a7854e26a254fc87d13292a763d28a9d8f4e2a5254dcd3d1533285454ccd4f09a9293652689969247248c6d74a97930e2a5e22f8a97943a14ca4c1c66113052a563458a958d12077a0b7c16f03e52a4e1e38a9389b6266a153cce3054f0a9c6724a0599ca28161528ce293c7338c4f1ca0519c91d7e3af839693bb26444eec61513bb1ce434947759b221dd66d3877593c61dd63e587759b121dd63e687758eea277610289dd9b6e2772547c7f3151d2a460588a8f85662652546c95b133527762e589dc9517267c545c68d1517283c2184a8993262a2644d8a87898e1baa47cc99311f3224c47c4a8593122a1644d859c8d971b2c542ca3f0d911116222898c937326e4542c553150b2c2c542c0d5150b2cdc542cb35150b16cc542c08d150b2c7c1a849b9930e26e659089b9812226e658589b895071524541c4fb150719f453b4a4b949615ca1dfc997077f0acc1dfc995077f1fcc33b4107877e041e0808107820e0f0a02ac05503cd2a066018a818c322a066068c228fa702b43e94a7f930e29fe59089b893cb172c46cca1311b117262e489e494fb226c4c449bb9376265253dc98d14f71ca43074a798cba29e62f686568feb1fd453cc7f703bd29de3fb8a778a3a18ca53ac2bb14e7083c539c247110d26160a98985801a261612c8985806229aa137c03104dd0fc61f889848c1330a4304c60914e7300c6064a71839229c64e981c094df20c438944a5894a2622536c0a50d6129ae0ee8a6b8a621ac2534c4c514d3185c533c4ad044d0f4e1e989a894cb21f43714a6381422982372cc190dcb1b9460d45e78bce262a530c06f0d79297e0448a5f8116077252dc34f135127d65098d9285c327d417049138a0607ca1d9c99b0767101c1d943d587aa244e489899a94ab159452ac56303bd274606e89d193a2037a08dc98d0237046c52ac98b14a71c743484a5189fa29463b481de949f092c4c94a4d8f4a25f24e2c995138b0b944e2c9c505bd292639d86c48e6f1cdc4cc4a458bbe07ca096c995025b04b427942378e3e08de283857c80c3018411b4a3b86ae28ee00181e6847708ec4c847378e6e28ee51d86949483000c520c31f03cd28e607780e4946b266451ac21900ad1cfe3c3873e8f1f086c3c7c76905b9027e04f89908503185431b423b8e7208ea04fc7390f1d00ae140802b80560372048c091013f027c4c440eb999a03ae67780eb99721d52034c98900d303ac034c06901c528ce4cf8a3382fa1062518c36d145301cc18345358b5614d22d2c9890b4b0dac2d2ca2b0b49289e2fd8a278bf208fa512c4c706d503be0778a2581e226a2094c1290d7d288e1588a23845e205202fc05f03cd286e4c58a1b87e6286e4cc8a1b8bca286e498863094331cf443849f3926227ce12583e28857267c215c43f085526e606a89b986a226e64e58b3484db09b44dcc9ff04e925f644d897d8aba1a6a0ffc1ff03e523564ca88d593721c221d1c8d507470e8c4be48d5933223561d188d59b4e23563e588d593e6235246dc5410b410dce1d1837386e6236e6bf88db99e6236e68288db99da236a1e0c3a30781285e1d188d48bb70e8c2ed47a386e61e8a1cbcd7f072f0dcc1cb459b8746166a26ac37309a91dbe138876e8bd3240c2f4437b92060dea1c2c90307091e36481878c847309c411c4217847a085e1388216841309c4104438f847a0e3e481838f84e20e3e1c78d24864f09c4193c903064f08f4193427d847a09f6138827d920609f2305c2710c1708f4305446d84e211b611e846c893708f424dc903093709c424d4379847a0de6138837992060de61bc8cfe8bab08f42eac2710ba90dde1388377847a0dda1a8c27106a308f41a840d584e2035611e80d4870309c41c0c23d07030e04607477380161dca3aec2710ebb240c3aec23d0eb91f361d187cc84070e8c101476d8746) (q (ReplayFast.packedGroup 6 0x4945a8c58316892d3e5888a18969318043a8c75106552d1e4c48b47913628925a2c51916552d0e09288d8968333345a0c9e3199d2cfe59f8b4193362d066fc8b4192ba37ea59fcdf9167f11a46fd4609982618224a8c4ad12a12cf63488b3d890a1a8a59dc99516771f9c59dc87d0df12ce65ee8b398cfe2f7a599c9971667026c599c347066515d64ca8575866215d619d8575930e15d6174857484ef09ec13b4b318e7a2622597c36313112cb64fa8da496571e94595c7a703bd2ba605a8ae9810e2ba64188ae9923a2ba64cc8ae987e62ba2594c99f16531174216426f86a609ba593c999164f243c34a42419332090610c82408ea71d542f4c7530bd12c964cc8b2584322c92258c4b113152c9621f839c80b3077402cc53100b30f3c02c4b23843209da58ec54d163b1e9c5344b1b941a0f8258cc7590ebd2c2e4cc8b0b921e1cda584c77f07952ba621f8ae984320e7226cc3f907c50a3e4c9828f86da0a3e020828e86a312041a8c4d915d10a3e4c9828f881e0a3e125828e8673024419cc35114fd024658480919616024619c80918122262258bca1519b515d62838574962b10fc58ac42b162b27bc3a44b13811e0cda588c68116231a0c0ef435186a22c4606a8b118b662cda587c67f0d19295e28f882694a32acc528c35f0f2d28a64ce8a2987e60fa2452c995114b2354452ca510a5d0c7e253831f94ae1c4a139c14704e7053416740258e8a2292011c0250047008c13941ff863e07fe42081fe88cf119c5144a31846228c62338a308d0b2644342c71f0d092c366718b0d8ae23392503c32b140f308c61c46dd99c60f4e1e98ce48c531b743084309860e0c26503830882c718a40b1404585ba011602282e489ab284c26ac4d5161b09c4586c903161b08f4586c5bd1aa10cae509832a8bd3284c2f4436594260d923c5ca130f1509e65098278864f284c193427d942609f21bcca1306f12abe4cc8aaf887e0e720ffc1ff03cd27261f9899c807f010c01fc03f1393272437547cb9b361f2e4cd87cb959e1f2e6d287cb87461f2e3e58aaf9b1e2abe50b8aaf9b162abe2938db493ef026c4fbc0a913ef261c4fbc545116d23664c988d99136160a3f9c7450fe717e43f9c5130d8d0ad615a87f38fe626523cbc3410f2f0abc19e45c99982172666e85c98b921e5e3c887979a0a1e5e3cb88d99a3223663cd88d99a5a236655288d99a8223663d888d9957e236646c8a168b9333742e449d38c1a34824b0cc2712c318244b0c61912c10f561ea89d387ae079a4afc4bf155d23fe4af88ff88b61cca291c9910a4727dc291c9d311fd09862918261945e09820abc4c702af1cf40ab4b0799c62c1e3f28ce4960b36246c74b038c2a262a580c3f916030fcc3474a3b87ae28ea0b7c8e902df05bc31b48b7916e2c063a28988900b1e9c402c4c50e2120064028801900214aa04fc99b013f1c6404fca5d0e65026633c80999322026639c8099813e026651b80988cb31964580c6571603010c580c409051d2bfe1ca85e78bce263257ec92d09912bee25f8afb8cc2194a57cc0610d41279e4f3899495ef00140f94a3b87aa28ea57ac98b15eb198457ac4ab0c712bce4cc8af384822bce1f9804b80960e7252dc51b0b39279e489842e8f5713043d543b3932a0ece41589e68267266c099c133076519762ef865d8daa197632e8610882b264c20ac41514b701041474a1d811a261a1acc35914b5214e4bf89868a07261c281c50310a728744294af186c60c1a577c98b15df25345554aed92aa2bb636c86c89427311c509c72d18890826509820984122bb64f58bc0841308245eb49eb979227ae5e589eb93d62ee2575ccfb15d733e4575c2b515d7267c574c53b13292b9e394869091e30adc4784ae58a920a22571c68f15c32974295486b933221ae4a6886b8dae21ae36a886b906221ae43581f295b71ce456dc74515b72b6c4c845bf915a262a2dcc5b90b7f16fc0f949419282139256fc40915bf1014389424394be090a2aac55515bf15640ef4add89fa18ca56dc0a9131108fe4cd823f88b608fe098823e95b30cfc35f49ad932e26b615789ad86be26b2270c99109c3138423949ad932e26b612489ac94cb265c532c0e714c92b5e4cb8ad785662b5e5478ad794ca265256ac9590011121e243899082c7058c0f94ad392ba2b4e22c871895a3131c3d549f18e7627c62a085a28993262c264c65d0993178431b40438992010e021898893cf1dac46a49d9828215ea4d6c3410675140e28189868f571d1412a45ab81361222281c5030b5716ac299478393121e0e45089ac839326440e4c1c3039327640e447778f061dde3bb87ab98321eae60d87ab98221eae4f88c028e1f10fc3a641358e1e04d609a857c8f5305f44f347a38f461eaa1d0c3a10f550dee1d087a886570cac1bd4a1384122f623d5ca130f552b3e5098d94870f13541c3cd391aa10e161c2838792060e1e1c38cca959b0e146634a15870a331226ac4d514290e6e6aa839a956702b4559466d89ba19b64ca866d828619b63368acd8cd6181a4a0c4091339151604885458a8a262220bc417128325044c94561812215862b089888e5b262c396c72d1319157e048855f8abe262244fc98d113f266444fc98b113f179444fc931113f223444fc637113f163444fc111113f05b444f48439086) (ReplayFast.packedGroup 6 0x34dc18ec31d06430c844d4416982d22ee20cbc1a3032d04160828106874735041d1cd1507472afc1d1cd2907470e841d1ca9b07452f2e61e836489eb26d427ac53509e9024604885d0829311640a4c1dd02930f3c0a44bc797a62d8a302c24d0c0919961648664978b13fc2ab4605879e181644381dc89e733b45b342838a1e13ca13fc27f05070a0c30242658ba2142212bc25704cb09944cb4a65932e29962a48a648aaf19f42ab4bc38cfa0a22332c06f060d18461b186118cca142a26ac5f109ab244426ac5e309ab1b5430843d399b60f4e3c883d389ae0f4e65c83d39a420f4e66083d389aa0f4e66b83d39a6a0f4e69b83d386e60f4e42383d399c60f4e66d83d38f220f4e26b83d399720f4e69083d399820f4e26a83d399ae0f4e19183d387a60dca5dfc50917f11d5e3ab8996957b1cf455e4bbd8a1218020ffcd3503ff34dc0ffc32303fd1d5e5688757931218ee1b1863b8152142a266c63b09991d4e3a9875697771d545ddc6dd0ead2ede6618cd683ff211c0ff4bb5855e0cea5d9cced17672d9c68a432b9a420cae608832b92c20cae61e832b86ca0cae50a832b981a0cae611832b8f260cae66d832b98720cae678832b86562ece5b08bb399822ece3cc8bb399ae0dca5a8cbf916a3300c5a8ca8116a330345a84bb19a522a6a5d7cc3906552eb62848bad97f230325d5c2290df5285e3d88a1793ea235e46b8a16974b1ce44c7447b88f6265a0fecdad03fb07f46d74ba3858e204a2eec5f70bb91f7601d87dd81161f725d0c5551743077c5d0c4c3044d2e7e2ef86a4805b00c4016433d85820cf61a3833d81360cf25cecb9b0eb11f560ef87d58a361f525cdc7550ead2e660ca8b99832213b25cbc0db0ca92e5633d8b958cfa077a46fc76b11bd22ee4e889888b9f26342e7c94d0b9d01360e0804d809a070a2bdc3030e950426084857a90872634421c729108722ec421c84303e5222e4c4888b9142222e28f85a2847b08f4445c49b11173484445c60d0ebd04b60968b928b5b338c2d6c88b19c9108e25784238b5a108a5c9c19b03e52e461608b91868e21622e9c5f30ba5190614d864183e6190625d8640971f26445c7c0a9120110661608418971b14d42114b718d162dc25c5c1e901a12e260f7897e970b2e144c64ad785822b5a5c3c0ef01a12e164a68b838bca292a5c0c98b170319845c0c4af0a7d2dfe2a78b7f8a862dfe2438988967f290c59f4b7d91361a725bdc0fb08bd08864a6822096f30d545bcc87d06652dde4cf8b7788b22dde4098b75867e1d2a5b9c87d0af92dc628e8adc9147228c0044b3f810e2cfe05a8b3e936b26cc4da4b6f810e26d2520cd35148334dc520c323148329040a14b27810a2c9e0598b3e94432664510c76b164d279e1d989e6832f065c5104b6d8ed223525b5c98916d71cf41bc4a2d8a6a28b64fd8a2d8976169e51685a6967f266c59fc831167f1cc459fc4e9167f1dfc59fc5f103e5194e07a86538212194a13bc2af077904ee0cd813b827607ca01bc277067500be017803684fb09f43ab4b399a6a2ce618e8d36960b03d42bd4aeb898e15b2510c99314430f2c510ca210ddd29fe262864e893f19f424f4a138ed226ea48ec91d03e5268e3ed81f29207252c0f947cb932e1f2e3f387cb91261a723bac6d70eeb1b543bac9150eeb1f640f947198d6e1c6635987188ec71d8c2664451933e114621b845188a210c22e4c4370b9310ec4d443d587aa265a2dec2c1134502460488a7e89ab2bac26acb3f0b910f0659f87ca87472cfc1d1cacf07470e8c1e0c3c116090e5e59f877484e32bac138cb3904e3024426a423d95d608f6048823d967208f6509823d872e08f6481823d847a09c613885bd8b7a35325b4cb3f07450dce5758373967e0dca154cb39055302441544a17967e285a3abcaeb0ead1e66575879889af2bac26b42178122085a1c7caeb071f02441c7cb39071f284c1c7427d812209f659c827c8c170244305cb390c1511b6048846d967211b224dcaeb09372ce424dc0910937284c24d45d5812217521bbc09106ef2ce41bb40d581220352284cb390a110e0659c838181220e023b9cb390ee5002e59c800b80162da65f58c008ebb2bac3aecb390ebb02443aeca130eb9081659f8204899b2cfc2664b6795d6340a5b2cb3917d12d8e59c8be696c32bac68249af935e1bb25afc4c30e212bfe1128afe96bb26bc5aec42516bb07cc5aec1990e192d6e1ce8b5b873e1d22358c7890e6100de01b86b093df267c4f7c74913df27bc3464b5983362cf24edc33313b7276c19d4b5786ce2d5e0548480903b207456e4b5593362d562f78b5592220c7a468c6d511a12bfe3518aff8d4a2bfe2228afe824f049c35f45158cca12021eac36309a10de64c483798a820de645083798a2a26d2193cb39064f2bac193c091064f0c9c1bcc75706f32d041bc41fd87aa07f60fe835696a72c445654417882e2d4e0df8b53933a2d4e20283de96a330945a8cbef0c01105e2af8417837e105e0de84178136105e0468417812e105e4c98417882e2d464c48b51932e2d4644d8b51933e2d461e88b5188b22d460fd8b518e962d465488b5196562d462638b518ace146220bc989082f265c20bc993082f226c20bc6fd082f1c1420bc3d1082f07ec20bc603082f0f7c20bc41716a3131c5a8c56716a3))) (q (ReplayFast.packedGroup 6 0x81a60fcbed183f2fdc60fcc1f1319290e610898c8e63308c1b244a78e62129e52184a69493256c5244c67893e077a2f1c0850bc7178c60c440988122672632ccf10f31318e685875898c32634630c60b18c318642f44c5f94c6262262ec4451099316e3a58c5b830a316e0c38ac28faf1f5c3ba456d932615b639c856d931215b62ae856d898e15b62b68c5b968a2d0a62cca370d25315e1a389da970f094c5c84b4b8106050a540cbf7150129f64c98a7d999e29f63128b868557094c155c2ab1695250e4a18a84868b265c1a2c08d14f90816102834498ab0f3c5bb4c5380862212628c99118a31c7c628c54f18292dfe4cb8b7f90fa2dfe5bf87ca989f21f45be4c4d8ac2313604688b6989719fc3a54c37830e30da624c44513dd311e39c8c478cf222ba622c7dd0869310e28c859c8ea31d4430c4c41898e049252dc73d14b7187c52dc85f14b7155452d4c3f906230fe42289088ecb02143b246df8dbe17125a1c993168726245a1c73d1687226c5a14c3d811e2a9a5f2c73d17c9239e473865098772b3466d4c399a7e0e6a457c5ed115f1b544574a61879e298261bc185083d30d622081de8c431ce4310c621186b130412a4ad592ce2b5644e8ad4945f28bc3674c33906230ce4228712985b17e4616c94b185b195c616c66703e529f62b08a7c96fb150c5be4c2b888a2a2a53eca7d0d3930a633c8c2991a21a9260ec993183b1e2460ec893183b110460e4c218a0e308638f8a4a983f17f45ee40e590be039607281de8fcb264c3f2c4bf0fcb1f944a94c1d900a077a072c4c501cb1ce412a40899312022604480e49837262460dc0891837199460dc06f1837113c51c473f8ed21cfa60cc67918332344354437d888a1a32192c32506f92cfe4cd8b3f8bf22dc24fec99b13fb2cfc4fe4c178bde1cca60ac991182b19e460ac7390b41303e3c0809e95b31e9456ccad91655134e2698c0f9136303e5598996968b26245a2cb451509302e6008d2c96d71ee404f4b4d93122d360ab8b6a9697204c30846538ca607ca457c6cf115f28bc457466995022eba2dccb4d0b7316e45a546678cce19a633489aa98130eac3a54c0784922a9a46dc71f11b5301606a85d0980333c45ae4bff856e2ffe1a089da87470a8c1d14b0785822c1a1d1ccdb074733c41d1c79907471e6c1d14bd5969a2f560858b4a960f11643a546e589e61b965b386e5960e1b963aa86e58dca17a23c1c9890f07131c3c1c7450f050e8e66b83a396ba0e8e27983a39a5a0e8a072c06f01c92dc64cd8b7192b62dc63c4809e96cb08cc04f4b619a5e350256cca551551151e2a38b70947736b451dca3b1b5d13464cb84d186be1342193cbed064d299600b8ad88487004c121c0150485261603b8a648b5716ac4cb478b80221e2e0078984870b1e2c1c2427984f20e123c6c78b0f190dd613c878c840b08141ba4325840a0c923cccb610f312d8e5b08d1a96bb2d8468c420984122d921b2cc3f06c925765ea8b6288d311a44aec99b12b9210e0cd884294a32d744ca442187f2108227ac4f5131105e61248a5080b305e402c4b1b9636267232cc2ad0cb1142e2a7850b8582142a18fc31f133d18463088996832f065c4c94bdf8a9e142a387c70f133d2336466899685730ae44cb4335866a265a478c8f1132d108e211898684ef09dc4cb4b7f8ac22dfa58acb15133d23f647e899c900b20144c947a98f5226424f8c9f11311074e39681d28f5b095c3d64bc597be265a2eec7f11789127e45985dc811713ec24f402d811600b24edc9db132d026604c899080e31a24038c8b300e317dc038430184660c025fac68b17eb14745fac739091d29262fb8a48919b0adc466c3431199292628f8a48844308844c6437993120de639d837897c3256c5f0c73917c12fce33c87149627265c589c2c1162528b661187508ecb26243b2c08714590ae615b82b88e1b1d943864237846e261a1cbc9f5072d0c7e21f831f876e27ba14cc9890533147c14cc99b0533256c14cc9b30533168c14cc9bf053320c414cc31f05331cc414cc5f105331e0429a42238a92088e2a681de83cf264c0f3c29903cf079c111c22305252fc621f8a8a8b4f26242d3c5350b4f169c29b4beb8f362fae6968beb954a2fae6a08beb957e2fa66cd8be993362fa64cc8be99b122fa62938a1691af1ec446b45098a1217f25f3c89310090cd6124833497cb13043274be392b62f8e28f8be38e8a2f862fc86c692ef25dc1cd4b6799de2d9a5efc2c10c752f7630c8c22861715fc185c30f06170c2c5eec36f0919299603e8a6497b711145edc43f16b12f6641a8bd990e607ca2ddc99f0b770b043a543d99b5a0f666d783d989b60f661ed83d987b216ea5ebc99117af25fc5ebc1c517af025c19f41979336065e3bf8197832e1cc25e9c72d0385213e427858097a3267c5e8c17d0e95274603989d183e227424fec0b713fb021c4fec0b513f92c4e1b18b12979f2b3c6d24b2f86be2cbe124833c8a17157c285c5410a172cbc2854bcd8b0a1a8a31dc63b132d1f7e67187df8fbe33925bdc72d1495177633d85dc93c732e44f1c99313c7333c4f1c6251735268e67189a399ca268e58389a28afb2dec2be40eb96ce03ae4f180ea970f335c279410d969a04360868b4a86572e1c4c4432184f20c865fb83218f1a0caa18ecd35063b) (q (ReplayFast.packedGroup 6 0x1a3223fc1d1133d0dc61b8847e9a0b1004682c40d135128264c68a098a022822268c5f918f912ae4cb84ab84be13420e8c26703a309a40e8c33f14c9032638480c991aa032603080c2818f261c063c0c7019303240e8c03503a1089e25582278972089a681c3571315128603d84a1930e128640b84a1931612861fc84a18c36128625684a09a032624680c1ef1a03147c2ce47db84a62672372c4f30dcb1b943edc7db19c533fe0f78cff83d221a206ec28d01b933f630b898a81bb0a2c06e4cfb953233ee26e8d3c938f0abc4e3431184620c461b6831099f3107c6584cf788d233de22c809e99eb262c67ac61b0c6133be4ce8cef880e0f9a676c99d19d70d5c4c54ce984e613aa61ec2b71879339e4ca8ce7930e339e2a78ce790fa2d6638f8b598a0e2d665ac864899c313ec0ef4c6b889e31aa14ac181052b060c3394105820a0a52154c2a913152f9e5f38992919f010c467c4c7119f233c06e4ccb8e5a332e38f81c28ffb0d8c3cb47fb84121fee5d38238893b12744c5446d88da2632250c4a113150e063fd87fc86ef0ddc1c04c7b98f6262a173c2e7132d178e05b85e294b7296c4c44c29985226325becccb13150cde4498336872b0e544c94317862e262246dc8db13212c1e5be899694cb2c1c4cf434581360d12517c00f14c928460c08a10899f267c267c4cf0e951fae51786cc8b6f0b1c2db45478fd6151a634cc6913152a1e543899297ff265c5ffc25317fd337e265846296b315f45ac458f88d2163a66ccc9b19b311a43a5402787e6009a66ac3f307d1334e3908cb495bf267456fc4e515bf17e456f4cd1933a33461f98b1a99972e9c6344cc9931a33265888cc9994a1a42385c9910e171c74385c6790e15331e61084ea998b26fc0f949c9941a13922a8c257194d0f1612b83c59392205a19bc997066f0dbc19bc8a1066f0f1419b43c384360b72083c989020f1304083c5590aa1041612f899281ff041c07fc10501ff03fc1e14cbf932e32fe1298cbf877a32fe40a8ab28fa71f4c65fc80d15652d5e4cb8b5784be2d5a65ec997197b157465ec89b0161298e02d8a62997708bc1064cb7931632de3908cb78c2a1ba265ac98b196b185426441d586ae075627c899283a71794580406583a6019603281d499672674659c14707bd32c64ce8cb187e6205a657c6fb03b92b5639d8ad5926e2b52591c3f316452f464cf8bd185822f4214ac993052b0d7c14a4195832a32be0d086ec995b265c656c257195b092c656cb7d132532ae48a8cab8cf220ca641cc83131932a64ca8ca9856232a610782e29263005c498c01112630f3c498c45d060d0fd649883f4994f2674653c3f907c1329622289ee96af2d5c4cb4ca3978e328e323898a994308541f04265977209964c58265974e09963238264993f19cc2774c9d87fa327620180ee98c311a43a546df881228a21aecc6106bb1b7c2f440e39312038e07880e386ba038a64dc99b193724ec04f430d86de0c36449830c88eb224c23a4c999a7e2a624ebc06113af275c3484af393322bce10c8af2826b04d44c1403b931200ee52f803b83ba00ee01d80d088f315f423c4c9780de090a02bc04500ad325639d86c699271c744c542e1933e0b8622c874c85bf265416fc2e105bd304e5fb8c139826258259fc99b167f24ec59f4b83931a2e0e3948b8288bf261c22fc50708bf21f422f4bdd89022f761988bdd8a8a261a542c989150b1d14542c543150b131c542438186720e063b7838197820e065e3838197f20e061c08bdd97ba2632648c22f08cd277e6da89df8b96277a61ec34318791d4634186328b7334d42dccd370b7321042dc43e388020f8a236c46d0ea1323e4ce8c8f880e0f9a4efc76d13bf1d8c192434b8696277a646c98d191b13fc5c24c8b8c8e262a04ac095132d1b9e4c986e78f121b9e450871085cf0b9c373c6e719131e9452a435784960d5a1cac36d05290d5e1ab8395881e0e561f983e88097012c1ca4357933e0d5e30a83568a2b265c28ac2cf0a290d5e4cc8357881e0d5e611835799120d5e4c683578cf20d5e4cc8357931a0d5e4a683578bca0d5e38e8357881e0d5e446835791d20d5e63d835783e60d5e3b583578d1e0d5e52e8357931a0d5e4a68357911a0d5e474835786ae0eea644c9991913103c644cc2319132634644c67919132664644c98d19132534644c5e519130674644c58119131c74644c88d02dd2fce39d8bf2893b23a424e4b0b93322c2e3b58b0a952f14d454b4c8789ae1e6a642c4fd152d255e1a7837e9147255c4514095812a0cca641c4ff0b9d320638e8c818bca18da2f0c9990bc31784640c9110b0131fe2828c1898fb260c32d473f91621cfa5c6c3f907d112864c384a18a82128639084a189422e3263dc98d18f7177c63dc63718f705b43524c798bbe30a263bc5070b9d12764cc849d9062127634b849d9442127263ac9ed03bd2e364c38b8d8e422e32074c0ef01d12b865708b0098b3052c62ccc59107531ce2f28ae29553158c5544c718aba31c22a9c6810aa531c633c8c718e7620ea3eac3fb0fa930860a68c2098df36f42e54923924636b2636c94d043931ae22a89a8939f266c4e7c459139d1ff64cc87fd8ffa31ae2128c6b8bc21a3a634c5f518d3191c5e343178e760c5a611c93107d114561b385149843051c0ee4207925e) (ReplayFast.packedGroup 6 0x1f9c1d8c99d0763055c1d8c4070763266c1d8c91107631e24253432f837e0f7a196ccd3065b133c196c99b065b11a4196c9110d6104ce4cf813380fa04ce4c38133813604ce4cb8133811a04ce0df8133837a04ce4ce8133865a04ce11981338f1204ce4cd8133876a04ce22d8133951e04ce099832f865e055a196c1bd065b0594196c999065b01f4196c987065b026c196c99d065b267c196c08d065b2624196c997065b06fc196c3b1065b11a4196c4cf065b1d2c196c995065b2a3c196c3df065b1024196c157065b101c196c99b065b22cc196c8b1065b0cb4245c4c309171f544c643b180fa0ec64c383b182ca0ec64cc83b1837e0ec61ef83b188120ec620b83b193360ec604f85f0865f10241ef432d87be0cb64ce832d881e0cb6204832d93120cb66ad832d8faa26320abc98902af265c0abc89702af055c196c4c7065b1c14196ca4d14b501f60de807d80fa0cb62228a8a80fb146c03eccb500fb02dc03ec16500fb266403ec1bd00fb266c03ec78900fb01f4196c99f065b0cbc196c997065b026c196c0a9065b2624196c8a1065b0ec4196c48b065b22c4196c845065b2674196c4c3065b17bc196ca5b065b2d34196ccd9065b0adc196c32d094312844ca451b837a146e669851b932a146e4cf851b996a146e0b2851b9332146e0df851b93ee146e5bf851b8aa21e1a245c3b109170594245cb5513310ec665a83b19276266a197c07d065f32d4197c99b065f1e24197c165065f2664197c911065f06fc197c1bd065f267c197c93b065f17bc197cb55065f23fc197c8b3065f133c197c74b065f2cac197c995065f0cbc5bf407d996a01f64cd807d8f1201f60b2807d933201f603e83b1996a0ec605483b193120ec645083b18a36122a03ec99700fb224c03ec07d0763266c1d8c5ef193501f63fb807d80ee01f603e83b182ca0ec64cc83b1837a0ec62af83b188d20ec626783b18e960ec64ca83b1865e0ec643e83b187622076452881d8e06207265accb51339334e4cf8cd388b6133a65ac993196b059465ac999196b06fc5e6c511179b0fe43c34a3d82ca28f64cc8a3d837e28f60548a3d84be28f64828a3d931228f62728a3d881228f62028a3d933628f63108844930b0fe465a478799a6262a371c6950dc728f434c4315932a0c5618a82de82cb06fc0b2c1bd02cb157c0b2c1650dc72624371c08d0dc702a4371c0a10dc7261c371c9970dc71b8c3c3c7030f0f2b0c3c3c1fb0f0f27543c3c9950f0f21f43c3ca8b0f0f26343c3c4450f0f08dc3c3cce70f0f358c07346e38abe1b8e0de86e39ad21b8e12b86e382ca1b8e4c486e3811a1b8e05486e3931a1b8e37187878f0e2652371c9870dc71c7c371c9970dc721f4371c9850dc7141c371c6e3179b08dc5e6c99f179b14ec5e6c7ef179b1a345e6c445179b19e46b34787837a27520b2cd6902cb095c0b2c1bf02cb06f40b2c1b702cb157c0b2c1af02cb35b40b2cbcd02cb261c0b2c08d02cb024c0b2c1650f0f35a43c3c24b133905965458165932605965618165932e05961ef81658812059644d81658f0e05963828165968605963018165933605964b3816592ca059637a81658e0605964cf8165887e05964ca8165931a059620481658b0a059635281658bce05960b286be9687264c5a1c4c716852f365e68d6f849626725e6c997179b267c5e6c257179b264c5e6c89b179b0f7c5e6c787179b10245e6c703179b1bd45e6c965179b259c5e6c9d5179b26545e6c87d179b02745e6c2b5179b2a2c5e6c429179b26345e6c445179b266c5e6c507179935b66b48d6d84a626725f8c40907cd27565f8899e8f0f267c3c3ca910f0f02c43c3c42b132904a61f989d48233046409447238f0e1c8a6b5c3f31ad7103c1f54569843215a26b4c1bf1581359e3488d6792a2262a6b2c0e70aa7154c4c64d63895a262a560cac11339049e08c81269ac3146c6b0c73b1ac3256c6b0c68b02b1357e4c68d5f8e3a320a329c1570ca5357603a8d5d80e6250e4c489438e7a250e2ae89429ab701dc6adc0791ab32cac6acc8930e2105b60af816d82da1aa26abc21509c90dae092836b86d6355e08781f28ba7232c2e94d558bca33d26a9c1e91aa7052c6a9c08d1aa7073c0e54d518c3217a26a7ccd70dcb13cc372c6e519c9277e6d289df8f7a277a523ca470c5d353606a8d4d8672351e59a8d478fba2c7a6a2c2571a8b2cac23d4d3b8f4a11d269cc9891a73228418b43bb93360eee20283ba975707745d5c3cf0d9b08445d5442988b210a2095c6cd025704ac3624d33933a34ce1f983e895c30fd457044b78cc212de25b86549a6312ec698c6610839305e48f8c16971332545c4cb890d8d34ae28b8d2b905e209a693c99d1a4f19cc2724d25933634964ad8d258f121cca2d1c9890b47147c2d1c8970b471cec2d1c55d0b45129e253899a950305f4540c98d15032fb4540447588ea264a691c67f0769347e4ce8d1f84a6205a68ec1ef1a3b1ce42394d1b87f2346e20483e68a1b11a4286c4590a1b143436348c788d2133a461c8c3118d2d264c68b4997da2d2268cc8d11319344e2478d138a2e344e4ad8d138bf2344e1308d139296344e0f98d139062344e3c089089693300c5a4c619169134464cf8d11867e10aa687c9971a1f094c59941d183a20f52684c4450e91341e4cf8d07867e))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc197c1bd065f267c197c32f06f30f7c1bcc40906f30de41bec09306fb261c1bec41706fb266c2fc437999ee0de626783798e960de64ca8379879e0de627c837983f60de60ef83798bba2632197c989065f2674197c993065f130c197c7a7065f22141ef422b8e4208ae4c6822b962208ae2f2822b89f61a42099c90f026505ee20c899e826724444da409382ca024e0df8093837a024e4cc8093933e024e0498133951604ce2228133933204ce4c68133948604ce2f2898a81272654049c4cf01271164049c99b01270f7c049c409012717e467b407d932601f64c4807d810e01f625e807d86d61bb2012c093004b265c012c02500fb265403ec13300fb023403ec98700fb21f403ec7e700fb01f40bdc16502f726640bdc17b045706f4615417b996e279a09fc993027f08ac20a4133804a04ce4ca8133812604ce4cb81338fce04ce099813f80fa04fe2af813f931204fe39d813f8a3e04fe44b813f937e04fe212813f82f604fe4ad813f904e04fe3c0813f827e0cbe2fc86d082f706f40bdc16502f726640bdc07d02f700940bdc09302f705ec197c987065f105c4cd4299933a0a6612584ee82f7265c0bdc99502f71f9c0bdc48f0921024e0128093932a024e03e809382ca024e4cc8093837a024e2af8093815e024e05680938136024e0548093930e024e4c480938a8e024e28f80938532024e197809382f6024e1be80939336024e4ad80938152024e4c480938e76024e01280938136024e4c3809380fa024e0b280939332024e0de80938abe024e049837986f2128645984a18bee2ac20bdc99302f7123c0bdc53502f727c40bdcc2b02f712840bdc4f502f7261c0bdc98902f7123c0bdc35f02f712440bdc99f02f71cec0bdc1fb02f705ec28dc2cf0a370cec28dc3550a371d944f344f583be13d640d8b6c894313044c4448f98560eca1bec1bf06fb0cb41bec9f713250cbe4c4832f8e760cbe2d3832f98560eca14cc0a90533262414cc73b0533009414cc9950533026c14cc9870533151c14cc07d0533059414cc1bf053306f414cc55f05331fb414cc37d0533267414cc32f0533267414cc0250533265414cc7ed053306f414ccc61053302a414cc98905331cec14cc09b0533261c14cc5470533059414cc999053306fc14cc55f053322dc14cc4c10533264c14cc3fb05330cb414cc1570533097c14cc5f30533250414cc09f0533208414c432f9a720cbe2d3832f93260cbe196832f8a220cbe0ab832f93360cbe1fc8a20804b0094197c1bd065f267c197c459099d00960b28025933200964cd8025804a0cbe0de832f865e123e463848f8266123e03e848f837e123e2fc848f9336123e4ce848f8942123e39c848f9336123e4ce848f94ba123e458848f8d8a123e095848f8a3a123e24783de8943264c250cb7109432fc4250c9ff0469123e4cd848f8812123e207848f8e66123e3c0848f90be240a012c1bf004b0094247c40907bd00960de8025918e0096012848f9336123e2fc8712804b266c012c32f004b04cc012c025091f0234247c987091f0594247c999091f266c247c90f091f0cbc247c133091f01f4247c739091f123c250c517094332dc0f94025804a262209fc989027f147c09fc73b027d03e607c86ee89232624248c5350b450de603e837981360de6054837986f2261a196c99d065b1014196448b933a122e12f84ee876326741d8c25f15bd0cbe0de832f933e0cbe22e84ce865b097c27242618e3e28220acc1f302b323440acc5170da104fe2d1813f912e04fe09f8cc482af28f44ce41338cf22632049c9890127147c049c995012734e4049c4f50127130c049c76b012720ac049c3fb012730ac46a407d80fa024e33c898c80fb06f403ec07d0127055c049c9950127231c049c0930267264c099c13302b305940acc99902b306fc0acc55f02b30cb40acc1bd02b301f40acc15702b326540acc8c702b305940acc99902b31bf40acc15904c3267c130c51f04c32624130c08d04c3261c130c2b304c10cb6196832f93120cbe046832f930e0cbe4cb832f933e0cbe449832f84c20cbe548832f8aa21e1a196c73b065b147c0ac426198ba1a320abc09302af264c0abc13302af265c0abc89302af26740abc07d02af05940abc99902af06fc0abc55f02af1f9c0abc3df02af10240abc32d02af055c130c08d04c32ae4130c98704c31c14130c6fd04c3151c130c87d04c30984197c7cb065f101c197cb2b065f17ac5b841578812055e4c4815782ae0cbe39d832f8a3e0cbe203832f951a0562196c997065b1c0c196ca9d016104ce0498133932627da049c16501272664049c1bf0127024c099c98702672f344ce409380fa024e0df8093811a024e0498133931204ce4ce813382660cb60fd832d8d120cb6693832d94921242099c55f02670594099c07d0267026c099c08d02672624099c9970267225c099c31702672664099c4c1026717b4099c4170267266c099c91102673584099c95b02672114099c72303bd01f60df807d87be01f6099807d932601f603e832d930e0cb6046832d93120cb64ce832d94060cb6204832d933a0cb6453832d880a0cb6581832d93160cb64cd832d8e7a0a6a099c07d0267261c099c08d0267026c099c99702670594099c999026706f4099c133065b0cbc196c409065b0cb41d8c9950763) (ReplayFast.packedGroup 6 0x2504095c093025706f4095c02502571444095c3f902573524095c16502572664095cd9b02573484095cd890257261c095c12b031b095c0c6c8a7031b266c0c6ca8b031b11140c6c999031b1cf40c6cb03031b262c0c6c537031b19040c6c5af031b17944c6412b932604ae4c4812b86da04ae293812b951604ae222812b9bce04ae4cf812b846604ae5e6812b851e04ae65b812b88ba04ae165812b86fa04ae039812b932a04ae43e812b8a4a04ae5cc812b92261be204ec1bf013b047c04ec993013b265c04ec9b9013b04b404ecd9b013b266c04ec1bd013b009404ec093013b059404ec1b7013b06bc04ec373013b06f404ec1bf013b047c04ec165013b04b404ec093013b06dc04ec55f013b06bc04ec08d013b262404ec73d013b2a2c04ec993013b265c04ec999013b266c04ec99f013b17e404ec12b013b28cc04ec2cb013b0df404eca91013b02740c6c995031b1c140c6c965031b259c0c6cd03031b092c0c6c877031b25040c6c98b031b1eac0c6c657031b12640c6c497031b12d40c6c955031b2b7c0c6c845031b17744c6412b933604ae2fc812b931204ae39e812b8a2204ae1fc812b888a04ae095818d8d16063610f818d8a320636477818d91ca0636252818d937e0636367818d8d2a063634b818d83221212095c99b025717e4095c98902571cf4095c44502572664095c98b02571854095c0710257092c095c8a702572504095c7ab0257077c095c84502570634095c17502571dec095c69b02571cdc095c64102571c0c095c8e502550dce4c3837386e614a64c385298a2214a61fc8529933614a65458529888a14a64cc8529960614a64c585298e4214a629b8529970214a21b9c55106e735241b9c99906e7149c1b9cde706e708cc1b9cd2106e73624147c993051f2624147cc03051f333c147cdbd051f1dbc147c209051f002c147c625051f2df4147c28f06e72ff41b9c26506e71ddc1b9cc1106e72d441b9c96106e70d941b9c38506e71e541b9ccb906e728541b9ccdb06e733c41b9c79906e70dcc2b3ccd70acf2d246604537930e14de3908a088a531ce4294cb030a53092c294c29d0a53229c294c9410a53262c294c77b0a531eac294c0710a5308ac0ef42998bca263208fc997023f04b408fc99b023f024c08fc165023f06f408fc55f023f1e1408fc93b023f1dfc08fc299023f1f0c08fc7bb023f14a408fc08d023f262408fc567023f1cf408fc11f0a6f049429bcb470a6f194c29bc24b114d14a63dd8529933614a63c28529951614a62228529933214a64c385298a6e262a14cc093053304b414cc99b05331e1414cc1bd05332a2c14cc4450533059414cc9990533157c14cc2990a5314a42c3c9870b0f14dc4c54551932e1546165855186fa154654f809c8a6f29a429bc22b0a6f077c0384529812614a60968529933614a63bf8529927614a62af8529811a14a64c485298e7a14a62638529950e14a6092852986d614a62f78529882e262a08fc705023f217c08fc11f0d35105e30a8c7c8533024c14cc12d0533266c14cc77f053324ec14cc1bf0533157c14cc55105331ee414ccb030533262c14cc299082f262c20bc093082f1dfc20bc165082f266420bccb7082f1e1c20bc721082f07cc5044299930e0a66046829993120a6639e8299824a0a664c182998cb617e2096c1bd025b2a2c096c445025b267c096c093025b0594096c999025b06fc096c1b7025b157c096c1af025b105c096c429025b1054096ca65025b261c096c2c7025b2654096c997025b14ec096c87d025b0a64096c09d025b14a4096cb99025b264c096c551025b1bf4096c7b9025b04b429bc7870a6d0a764c5829d83e60a764c1829d8f0e0a7614e89f28943020c250451b90fa13f6283858689eb095c27ac24b13f112860428b6e891f20c425343bf8852267a049c093077f06fc1dfc1bd077f06dc1dfc1af077f123c1dfc993077f267c1dfca8b077f11141dfc3bf094306f4250ca8b09431114250c99f0943123c250c9930943024c250c16509432664250c1bf094324ec250c49109430b04250c2b309430b1c250c99709432654250c2b50943128427ac55109eb2c0c27ac12d0ad912864cb84a1837e12860db84a1835e12864fc84a1813a12864c484a190fa28721dfc99b077f29941dfc417077f10a41dfc997077f261c1dfc2b3077f0b1c1dfc2b5077f0efc250c99509431c14250c87d09430f7c250c09d09431024250c551094315b4096c995025b265c096c165025b2664096c55f025b0234096c0ab025b261c096c1fb025b32dc096c677025b21f4096c787025b2cac096c703025b13f40964491933e12463a584918bf233da247c98d091f2674247c1bf091f0f7c247c405091f266c247c98b091f2c0c247c511091f0fe4247c165091f2664247c71d091f1794247c8e9091f0594247c999091f262c247c5e5091f1c74247c1bf091f0f7c247c409091f2674247c3f9091f06f4247ca8b091f1114247c99f091f2664247c679091f17e4247c58d091f33dc247c86b091f133c4ca4093837e024e049848f933a123e20783de882b267c20ac459099d0df64cf837d94660df650784ce86f308a440a432f93120cbe39d8b448127024c197c165065f2664197c987065f105c197c99b065f0234197c989065f026c197c997065f025c197c993065f)) (q (ReplayFast.packedGroup 6 0x261c2a8c08d0aa326242a8c55f0aa326342a8c71d17e5136626c899c8a6f005c29bc01107a114a60df8529933a14a61258529880a139228ac9990a2b2e3428ac939036d144e2de899689e3264c278c78909e324ec40244ed856613b60ee84ed867e298a274c79109d31e4c274cb4119b5134e5128988896b2fb460944a5933612964ad84a5981e0562242c993090b131c242c93b090b187c242c85f0853264c214c89b08531e14214cb2b0e21106649d8ad0882f267420bc40f1a4d08a61b6822980e608a6114893087a70ce42e843b193260ec626383b18e8a0ec62d4858287471c7c1d1c507074725342f1437388b20dce067857e868b02744ca432198ae265a185c991061730c4185ca81175d0c065e08bc685a72624169c55505a7310c0ef42cd97960b361b282cd950230ba15ac6e313310a664ca8299819e2712147c987051f21f4147c549190909be12886fa84cb265c132cb5704cb0b3428a421f8812355a10bc25904dd03264ca80c989da032617480c883ef2dcc4c341b795c626620d7c999035f22c42ca41939322064e39e84f08323267c0c8c80f083106364ca818d8fce13b20c5c99f031711642734129849604a20abc87d0f9504b66088c26813b267c04ec459013b0acc3a640298bda1972010c99b0043267c010c99100432674010c09d00431054010c1850043062c010c9910043266c010c99d00430274010c99f00431054010c18500430084014ca710a61008604e8021933e00864c88021933a00864cd8021825a008620a80218cfe0086159802188b200863a48021888a00860928021825600864cc8021909a00860dc8021830a00860148021993e00864c9802182ae00864cb8021937200863b780218ac200866a480218ff600860058021980600864c680218c3200863bc8021999a00865f6802197f600866c480219b7a00866ce80219bce00866188021963e0086010818d93360636538899c80430774010c0ab004300840c6c989031b2cd40c6ca85031b134c0c6c745031b16cc0c6c513031b12840c6c217031b268c0c6c9e9031b328c0c6ccb90641062e4c3818b94e214c20abc99f02af10540abc18502af0acc0abc45902af1d240abc09b02af02a40abc47f02af2b6c0abcab302af261c0abc98902af2e8c0abc22f02af131c0abc2d3061504b64c8812d825a055e4cf8157813a055e0dc81579336055e22c84ce825b2644096c99b025b2674096c09d025b04b40abc99702af0f7c0abc56102af10140abc99302af22dc0abc0a502af26740abc99b02af267c0abc99102af055c0c5ca71067d055e20a899a825b27dc096c48b132504ae4cf812b856624aa092c99f024b05f4669409d933602764ce809d9322027604e812582a204960a9812583720f4204ec995013b267c04ec99b013b264404ec09d024b2b04092c999024b262c092c1250257026c095c2c102572994095c98702570b84095c98d025719fc095c4450257179409541259a9204964cf8125932204964ce8125813a04964cd8125958204966c481259972049661881258ff60496005812593160496323812587be04962038125977204965d38125847204965e08125978e04965fe81258eee04961ba8125932e04964dc812584ca04965fc81258c1204965e58125942a04962028125999a04964c981258ac2049660f8125975e04964ca81259bce04966de812593320496092812d8fce04b645b812d811a04b6052812d930e04b643e812d8f9604b60968157867e055e4c6815798da2e8a096c995025b266c096c1c9025b0f44096c72d025b07ec096cc8d165504ae2838ae6824b3484092ccdb024b1e44092ccb9024b342c092c995024b3674092ccc1024b0f4c092cdad024b36bc092c971024b0f5c092ca41074502764cf809d932202764cd809d933a027623f809d932e02761ef809d880e02762b0809d84ae0276202809d93260276204809d932a0276092809d830a027604e812b90fa04ae4c3812b92fe04ae046812b83de04ae4c4812b913604ae263812b951204ae437812b832604ae1b5812b8bda04ae241898a824b0084092c3d1024b00a420f409d933e02764c8809d933a02764cd809d830a0276545809d888a02764cb809d8852027615a809d8ac20276202809d932602764ca809d8d3a02761a2809d913602764c3809d931202760e4809d8e5a02764c6809d8a0e027622f809d931602760cd809d8df202762be809d828202760f9809d8bbe292a049c99d0127267c049c093013b059404ec999013b06fc04ec1bd013b157c04ec12d013b266c04ec09d024b026c092c0a9024b05ec092c2c1024b261c092c989024b1d2c092c73d024b17e4092c9b3024b11a4092c9fb024b087c092c831024b047c092c8eb024b055c092c845024b264c092c4c5024b1dfc092c4171315047e4cd811f8762047e2748992813b04b404ec99b013b06f404ec025013b2a2c04ec445013b024c04ec165013b266404ec1bf013b157c04ec11f013b264c04ec511013b0fe404ec09d024b095c092c8a7024b2504092c12b024b0234092c989024b1cf4092cb03024b262c092c18d024b2624092c18b024b02d4092c12503230c040c8c4c1032307dc0c8c7af0f590636320818d853216ba095c997025726e4095c11f0257264c095c09d0257095c095c1bf025704b4095c99b0257) (q (ReplayFast.packedGroup 6 0x27ac602437990420de65e0837992ba0de62c1837997523012170c77306f109e62fe827991ca09e63bb8279903a09e2029c21b00a7014c170c52d05c3111417045158a2a2672495ccf316b9244e6798b628f3333cc3cc490399e22d8a274cacd09d123fe5668cdc91df285427448eb942a33721b2cc2506c91fee3fd8bfa91cf1fec5fe400b8ff6002a104c20917f523961048bfc8bfb082400542a9855217f2300c2a90c0117d61548bf886730ce42fa476f86721dba06ac0d50be91a2e1fc868b88120fa2268c61509a1174e5708998829f053c62c43b5876a267a214cb950ba50206040842880fb021403e422b80ee08aa344c24b1ad50cbe644832e81cb1a2c072c68901c9238667c899c91ab339c4c6424d849a2eaa469c41f1339231e5a9899088db327c4ce437786ee11b2452cc5b133d228e63b898c8ecb1d944c846958d2a266a0abc157132d1b3612386cc86e307b41b84891982e266a3f4c1e91a0103060608986805f0294017c259005f054c01745338a66261a39fc7e90e7d21de5a1898890b7026c42dc09310b7226c4cb484d932e21361298c44907b32e41ba481b9316206e38e8d548a7f0d8c4e843798eee0de213ccbcb04f10de629f827886eb262c1bac7fb06eb0de41bac00b06eb2fb41bacbfb06eb1ddc1bac37510371e3440dcc131037206c41ec99f107b267441ecb87107b2cd441ec0d5107b2e9c634481b907a206e4cb881b963a206e4c6881b933a206e40e881b974e206e11c881b98d2206e2c1881b81aa206e6a6881b966e206a41ecb21107b0ce441ecba718d1206e617881b933e206e0be881b903620f60fd812e9037265c40dc99f103705f440dc81b107b0df44ca482181aa1dba40dc5dd103721f440dc0e710372cac583437990360de6617837986ea0de63fd837890372e9c40dc2391037082440dc00b1037264c40dcbed10372fec40dc77710371e3440dc81b18252076601881d8c3204b240dc98b1037160c40dc99d1037092c453437980160de63bb837997da2fea158c2b106f118fe31f898a8fdb0d5c4c547ad84661eb23eac9870fab26343eac7290fab141c3eac8ad0fab254434847cb999a1f2e66b80ea8f7724ec4af47b981b62c1220ec639083b036c20e47af92761ebe57d87af853607ca21ac997086b094c21a47ad843632ba3c9c1ef0655142e2a7850b8a16265a268c93b09a31ce4268479192760392393c727000d1e1e0a5878782aa1062367c2570d9f094c34e4171902e05c61f4817190b605c6204894a82bb05740b8c1710d9d1dee69089788ecb15740c94631806a18c23aac9990eab25340d746938d261d5651b85a08e032dd44cf40f981f21c42239c99108e711cc380c7010eab1cb42e74743931a1d0e2828b848e6f19e439bc73b106903ae53e80eb81d613ca391ca6f13351c4e4cf871385821d22371ca8f133d137e4c484df811a137e07684de8da31584368c54f0381174e0ef85d38bb2174a358c9c913391a562fc8c9a8323005c0c8c00f0321197e279865f96ce197e5a087548cb7267432dc15309dd194e38f865381f62cf2320c95b14ad18fe52386348c4f3624313cd8f16d10fae12983ea8c3f0dbc30fc89b067517be12585ef829635aa2f6c5fb0bdb17e44e745eb930e17ae2a782368ba323844734533937a14ca2decafb0b7b28fc4af45a98e5a16a638e86868b4f0fe42d3c3f30b4f26642d3c98b0b4f1ca446945a39a6a168e41e8d368b1726342c5c7290b15165e66785979326165e31287948b2b24dc2cac7430b2b259c451458793ea277a09fc993027f0d9c09f45839772160e32383008a7f304c5e54135826a14fa2b3c3f50585123e247899a876b203c1da452987fa14a620189a88a1b094c656429d86de0a7644d88ba837f2c0c0dfc98d037f1ce40dfc529037f266c0dfc5f9037f05940dfc999037f159c0dfc29d037f26540dfc76b037f06f40dfca8b037f11140dfc50d037f06fc2c1c71f0b07141c2c1c99d0b0714442c1c3df0b07340c2c1ccb70b07286c2c1c4090b07262c2c1c6570b07189c60c429d837a0a76545829d888a0a764cf829d8a1a0a76294829d93360a760b2829d93320a760df829d85660a764c6829d8e3e0a7639c829d94120a764ce829d8a220a761ef829d96060a761fc829d88120a764c5829d996e0a7614e85838922160e2f285ae8acf06f42b3ca8b0acf11142b3c5290acf266c2b3c1650acf26642b3c1bf0acf26742b3c5110acf0fe42b3c98b0acf06dc2b3c5e5131915462228a8a8a1b262c286c1bd0a1b2a2c286c4450a1b267c286c9870a1b0234286c9890a1b026c286c9970a1b0594286c9990a1b14a4286c99b0a1b024c286c55f0a1b1544286c4cf0a1b0df4286c98d0a1b19e4286c71d0a1b1794286c58d0a1b1b64286c73b0a1b2244286c89d0a1b1854286c5f90a1b2864286c50d0acf25942b3c5970acf24542b3c4970acf24cc32d4551812615464c38551813615464cb85518aa2159e42b85679092159e4b285678dea159e29485679336159e4ce8567932a159e1ab85678c2a159e04685679312159e39e85679a62159e0df85678a22159e1fc8567837a159e5458567888a159e44e856782ca159e4cc8567931a159e4c285678bca159e31b8567836e159e32f85678cc6159e3b5856783e6159e28285678c7e14ba2a8c6150aa3) (ReplayFast.packedGroup 6 0x13a4083cc3b020f3014083cc65020f2ef4083c5e9020f330c083c7cb020f335c083c913020f041c090c74502432624090cadb02432e44090c7fd0243261c090cae51329041e6a48107820e048651181218872048621e812183ba048650681218156048668e81218e5a0486348812180c2048627d8121930e04861a98121993a2aea083c619020f191c083c745020f2cdc083cc05020f2ef4083c5e9020f2624083c1f9020f2654083cd0b020f22fc083cae5020f13fc083cd15020f32e4083c561020f261c083cb21020f2aac083cd2f020f2e6c083c9cb020f126c083cd1d020f1e84083c75b020f08f4083ca0d020f34fc083cd43020f0834083c6fb020f014c083c39b020f2a64083cd89020f2144083c3a1072d03664c680d98cfe03660be80d9917e036664180d98d8a03662b080d98e5a347206bc99d01af267c06bc99701af0b0406bca6501af1c4c06bc67f01af111406bc0d701b3264406cc18501b31bc406cccbf1329035e4c680d7932e035e16080d79606035e55e80d79312035e5c880d787aa035e5ff80d793b6035e4c380d78abe035e4ca80d786962d6205fc99d017f101405fc993017f101c05fc3ad017f267c05fc8f5017f23dc05fc8f3017f22cc05fc8ed017f0e0405fc0bf01af0e0406bc99d01af0eac06bc40501af267c06bc8f501af23dc06bc8f301af22cc06bc8ed01af201406bc6e301af211406bc0e701af302406bcd0901af07e406bc12101af045406bc99501af263406bca2301af262c06bc5e501af1a4406bc72d01af1c7406bc72901af264406bc98701af283406bc17d01af061406bc53101af347436240bf932e02fe16880bf981202fe33f80bf931a02fe26480bf902a02fe4ca80bf87f602fe4c980bf898a02fe38880bf81ae02fe06c80bf817e041e37f8107932e041e0838237972208de4ed8237869608da37fc9910ead0fee1fd86ff8de21bfe4c886ff96061bfe55e86ff93121bfe1b186ff99220aaa378cb330de3261c378c98b127113264cf84c9932e132616884c99812132633f84c98756132668484c9933a132620284c99326132620384c99166132645884c989921bc64c686f1822a1bc64c586f18bca1bc634886f18e3a1bc639486f193221bc6599898689932114264c1f509931c04264c79113210e064ce8381880a0e064c9838187560e0647a838191ee0e06479838184ae0e06128838184a60e0612c838190de0e064cb8381898a0e063718381908a0e063808381876a0e0609082e793220aae39c86c4832b26740cac405032b264c0cac407032b267c0cac8f5032b23dc0cac8f3032b22cc0cac8ed032b22c40cac827032b0654155c25705570944155c25305570964155c521055721bc155c99705571314155ca5505572114155c69b05572fd4155c96705572594155c81105570acc155c99505571ffc155c63305571bfc378419591e6065647a8195904e06564ce8195880a06564c98195875606562038195933e065647b8195916606564768195916206560ca82ab91ee0aae4ce82ab880e0aae20282ab93260aae47682ab96060aae55e82ab93120aae47982ab91ea0aae41382ab87560aae20182ab87fa0aae45982ab91620aae15582e789e20b9e52a82e7908a0b9e173838183f20e064c48381933e0e0633f8381808e0e060dd8381931a0e063538381916a0e064ca8381930e0e06511838185660e06649838183ba0e0652f83818e920e062d08381803e0e0621c8381887a1e4a173c4cf05cf1ce4173c99505cf20bc173c82b05cf1ebc4c542ab933e0aae4cb82ab87aa0aae5ff82ab85820aae53282ab8e260aae5c382ab814e0aae4ed82ab808e0aae22282ab930e0aae4c682ab86960aae10e82ab8556265a0cac2e7032b23dc0cac99d032b101c0cac405032b264c0cac8ed032b2c0c0cacabd032b26240cac8f3032b23d40cac827032b19fc0cac99f032b22c40cacca7032b262c0cac7bb032b06541c0c99d0703262c1c0cac10703329c1c0c99f070329741c0c38109932654264cbff105906564af81959316065633f8195933e0656459819591620656278819594aa065642281958c6606565fa8195827a06560be8195931a065638e8195918e06562f281958992065631b8195832a07ca4afc99712bf0f544afcbff12bf1c4c4afcb8712bf157c4afc99512bf11144afc98712bf2b743ea42e798120b9e26782e794ca0b9e29b82e785920b9e4ca82e7932e0b9e41682e794aa0b9e44982e78d9e0b9e173895f92ce257e4b2895f998e257e58186f0832b18f40ca482d89de20b6278882d908a20b64c5882d932620b6560882d994e20b647a882d91ee20b6479882d916620b6458882d94ba20b652a882d97ea20b6581882d8f7620b6416895f823a257e089895f92be25864c58961933e25864c689618e3a25862f28961856633224afcd5f132920b65fa882d904e20b61c0882d932a20b6092882d931a20b646387388de320ac378c8290de320b4378c82f0de3262c378c7bb0de31264378c7af0de31094378c9ab0de31bc457e4939931a24e62838939929a2e0a337c2570cdf092c337c9930cdf224c07c4629922218a6337862880bf2c9402fc04b00bd24c6606873090ef266443bc07710ef01fc43bc98d10ef2c4443bcd5f131514b64c4852d8aba21da06ac0d50a5b2f1c296c95d0a5b)))) (q (q (ReplayFast.packedGroup 6 0xf7c00fcb03003f0fa400fc98b003f007c083c3f9020f1794083c8c7020f1c74083c22b020f07bc083c637020f227c083c987020f18f4083c29d0dd90366538899c81af23cc06bc8f701af19fc06bc2ab01af01cc06bc99f01af263406bc18101af060c06bc8f501af23b406bc84501af07d406bc12101af0f3c06bc0d701b322c406cc07301b323d406cc8f301b323b406cc89301b3307406cc36d01b325b406cc82701b31f9c06cca731329035e51880bf83ea02fe40280bf86de0522055c99f01570acc055c373015710f43a4406d817e01b6083806d832a01b603680ab932e02ae33f80ab86de02ae4ce80ab880a02ae4c980ab875a02ae1d580ab880e02ae4cf80ab91ee02ae47680ab81ae02ae16080ab904602ae26480ab9a1202ae19d80ab861e02ae5ee80ab866202ae4c680ab8df602ae40a80ab869602ae4c380ab843602ae4ca80ab8a0e02ae2ba80ab8de202ae2df80ab908202ae4c880ab8ca61922036c19500db19fc036c10700db02fc036c36f00db2674036c40500db264c036c3ad00db0eac036c40300db0ff4036c99f00db23dc036c8f300db2974036c89300db226c036c98900db1994036c06d01572674055c99f01570acc055c6e301570b1c055c99501570484055c1f50157262c055c845015702ac06cc67f1abd02ae4c880ab941a0362036c74900db15fc036c46700db1114036c98d00db01b4055caed01571b14055c6c9015707bc055c739015705cc055c9910157262c055c5e5015702ac106c99d041b2294106c20d141902ae05582378df608de10d82378d1e08de4968237925e132a055c98d01571794055c99f01572644055c185015719fc055c99d01570484055ca0d015702ac11bc1f5046f329c11bc1c5046f211411bc1b7046f1cb411bcc8d046f230c11bc995046f13ec11bc313046f253c4c34195933a06562038195880a06564c981958756065647b819591da06562678195932a06560ca8237960608de11b82d18e720b4632782d1898a0b4642282d18d4e263211bc107046f267411bc407046f267c11bcc09046f0eac11bc4cf046f265411bc53b046f101411bc993046f0eb411bc8f7046f23b406b4195820e06564cf8195981206561d58195899e06564ca81958a7606564ce8195880a06564c98195880e06561d6819591ee0656476819581ae06564c88195931606564ce8195933e06566048195875606562678195932a065605f8195880a06564c9819591ee06564798195913606564c481958a6e06561648195941a06564c88195931a065649c8195958a214a083c0bf020f2674083c405020f264c083c3af020f0eac083c99f020f23dc083c8f3020f0f74083c251020f094c083c259020f265c083c121020f226c083cc09020f133c083c431020f2624083c3cf020f2654083c445020f1afc083c5e7020f0654083c3ab020f23cc083c8f7020f267c083c99d020f101c083c251020f0964083c121020f0ebc083c3dd020f02fc083c405020f264c083c253020f265c083cc09020f0f3c083c6bf020f179c083c4cf020f2654083c89b020f2624083c8ed020f22c4083c739020f08dc083c107108906564c88195839206563968195931a06565258195958a06562838852820f217c53f40bf933a02fe20280bf932602fe1d780bf875602fe4cf80bf91ea02fe47b80bf91e602fe05f810784ae041e1ee810784a2041e129810784b2041e27a810790de041e4cb81079312041e2628107908a041e0fc8107883e041e0908107899e041e35f8107932a041e2f38236817f23d405fc0bf020f2674083c405020f3334083c993020f101c083cbb9020f0eb4083c3ab020f36f4083cde7020f267c083c8f7020f22cc083c8ed020f22c4083c0d7020f2014083c845020f041c0cac19505a32954168cb0305a3250c168cabd05a33484168cb3705a32084168c37905a32394168c98d05a32fb4168cb1105a31a9c168c75105a322d4168cc1305a32654168cd0d05a313dc168c98705a32c84168c4cf05a304ac168c2b305a31374168c83d05a32e1c168c9cb05a30b34168cd8905a315fc168cd4905a3262c168cba705a30c64168c64705a30ddc168c6dd05a313a4168cc3b05a3135c168cc0105a31e6c168cd2d05a32a94168cd4105a32afc168c9f505a3189c168ca9905a325e4168c4f305a3335c168ccb9198108de4c682378aa208de353823789fe08de0e48b7a824319fc090c80f02430cfc1734107933a041e203810791da041e47a8107880a041e47b81078756041e1d681079326041e05f810791e6041e06b8107900a041e422810783f2041e4cf81079162041e4c881079316041e0838121856604861638121932a04865068121932204864028121931a048606c8121972a04864c68121917e048664181218ac22f4a083c991020f2e9c083c239020f262c083c99d020f101c083c583020f2394083c647020f30c4083c8ed020f23d4083c405020f23dc083c3ab020f0eb4083c993020f02fc083c8f3020f035c083c805020f2114083c1f9020f3334083cbb9020f36f4083cde7020f267c083cc09020f1d24083ca33020f19fc083c185020f0c2c083c445020f2634083cbed020f300c083c6c9020f1b14083c20b020f2074083c279020f1794083c619020f1b5c083c745020f0b34083c9a3020f2624083cb37020f) (q (ReplayFast.packedGroup 6 0x74661188c0832b267c0cac99d032b007c0cac993032b01b40cac459032b06540e8c99f03a311640e8c99d03a317940e8c01f03a3264c0e8c06d03a323dc0e8c8f303a305440e8c15303a30f440e8c3cf03a319fc0e8c33f03a31d240e8cac903a31b240e8c25d03a30e440e8cc2310d50656272819584c6065612e8195867e06563808195933e06564ce8195803e06564c9819580da065629b81958592065612586b082432674090c01f024304840cac19503a322c40e8c8b303a326440e8ca5503a3264c0e8c24b03a301b40e8cd5703a3262c0e841d39902262a0e8c98d0e15065600f8195932606560368195933a065612581948243007c090c993024301b4090c99d024304840e8c24b0329048600f8121932604864ce812184960486090898c832b267c0cac17d032b264c0cac99d032b13940cac65b032b05441e84181931606063308181972e18e2090c99d0243007c090c99302432644090c121030301b40c0c99f03031fb40c0c45b030306040cac431032b0fa40cac38b032b262c0cacb8d032b355c0cac445032b23dc0cac8ed032b22c40cac6a7032b1c740cac5e5032b14540cac845032b206c0cac637032b1dac0cac0b9032b260c0cac483032b14140cac6f70d3d06064c88181933e060600f8181932606060368181933a060652e81818cfe060614a8181931a06066ab818187d206065c68181929a060635381819316060642281818e3a06062f2818195ea060663d8181911a06060f981818ed62c02090c99f02432654090c2b302432654090c8b102430494090c991024322cc090ca55024304840c0c98d0303348c0c0cacb131504864ca8121824a04864c88738803f007c090c989024301b4090c99d0243267c090c8f7024323cc090c8b3024323b4090c8b102432974090c1950243265c090c9c302430604090c459024304840e8c8f503a3007c0e8c98903a306540e8c99703a3226c0e8c4f5133904866ab812187d204862728121931604861fc812183a204861df81218e92048633f8121931a048622281218716048614481218bca04864228121836e04860fa81218242074e10d81d39026074e40881d3992a26420e8c2c703a30b240e8ca0d03a330840e8cabd132106060368181933e060647b818191e606064ca8181882a060633f8181931a06060c081d1803e07460ca81d19286265a0c0c991030304940c0c187030306140c0c1810d91065600f8195931206560368195841a06560ca81d1932a074600f81d19312074603681d1933a07464cf81d191ee074647981d191da07464c681d1929a074664a81d183a6074600f81d19312074647b81d191e607464c681d1992a07460e8899c83a7355c0e9c3e903a713940e9cabd03a705340e9c27303a727bc0e9c3b503a70e2c0e9420d932208364ce820d88fe0836272878683a714540e9c21b1025065600f8195931206564ce8195933e065647b819591e6065615b8195931a065664a819588ae065643a8195931606564ce819591e6065647b8195803e06564c48195931a06564cf8195856e065664a81958bca065658a8195994a0656036819591da06566ab819589ca06566118195957a06560a68195876a06560db819584362e8a00fc99d003f267c00fc01f032b08340cac99f032b007c0cac997032b074c0cac98b032b065411bc991046f0f5411bca65046f023c11bc67f046f263411bc987046f1c74451420d97fe2652051c99701473084051c2730147028c24041d3933a074e00f81d384a6265a0e8c26903a3099c0e8c99f03a3203c0bd4195933a065600f8173932e05ce054817383a2267a00fc06d003f267400fc01f02e726440b9c173032b21140cac1f9032b06540e9c17303a721140e9c1f903a7007c0e9c99103a701b40e9c99f03a723dc0e9c8f303a719fc0e9c17d03a706140e9c6c903a726340c041958a6e065650683de83072e8c3584181933a0606476818187be060620f81819a6606064c58181842a06060a58181941a060651181818bca060661181818b7a0606435899482e7007c0b9c99102e701b40b9ca5d024307d4090c99d024304840b9c1f502e7267c0b9c45902e726740b9c18702e706140b9c33f02e726340b9c3cf02e708bc0b9c74902e711140b9c41f02e709bc0b9c98b02e70fa40b9c21b03a504861e8812182a20f7a083c3d31779007e00f810780da041e47b810791da041e20a810787be041e06c8107932a041e3118107820e048642281218d4e2632083c4c5020f1ce432740d9933a03664cf80d98a6e03661df80d987be03661648c2081af1f5c468401f8cfe007e458801f9166007e52a801f80da007e4cf801f91ea007e47b801f91e6007e476801f8556007e22d801f931a007e039801f81ae007e353801f932a007e159801f81b2007e449801f8fee007e413801f8636007e188801f933e007e33f801f8556007e4c6801f8d4e007e4ca801f8566007e0c0801f82fa007e0c1801f88b6007e4ce801f94e2007e20f801f803e048206cc99f01b323cc06cc8f701b319fc06cc2ab01b3263406cc0d701b31a9c06cc99501b30acc06cc07301b3060406cc17d01b3060c06cc45b01b322c406cc8b301b3295406cc06d01b3267406cc8f501b323b406cca3101b30364083c121020f107c00fc077003f263400fc99d003f329400fc433003f) (ReplayFast.packedGroup 6 0x7cc0cac459032b0db40cac231032b14940cac76b032b1c6c0cac2a1052d060e3c8839482e705cc20a4181932206062f281818e3a060630d81818b420606356858c82e7262c0b9c06d02e7265c0b9c18102e7267c0b9c01f02e701d40b9c12102e705cc0c1c51d030721140c1c1f5030729d419f4181813226320b9c45902e70db40b9c231061105264cf814988b205264ce8149998e05261638149814e262a090c989024304840a4c14902e721140b9c06d02e7007c0b9c99702e704740b9c98d02e726440b9c98b02e71c743b2414991da052647a8149933a05260368149932e05264c4814982e605260fa8149824205264c88149803e052603a8149933e052647b81498292060644d81819326060622c8181941606061e78181849606020a4c8ed029322cc0a4c8f5029301b40a4c997029326240a4c13f029326740a4c173029304840a4c991029323dc0a44181802e06060098181933a060666381819aae2f920a4c99d0293092c0a4c3df029326740a4cd5702932f940a4cc71131904fe03b813f932604fe5958b5e824301b4090c99702432674090c99f024323d4090c8ed0243048409fc01f0a310486422812182e6048622c8121824204fe4cf813f933a04fe164813f858e04fe50683de82431d2c090c18702430614090c41f024322ac090cd570f5501b64ce806d84a601b60368121803e048603a8121933e0486090813f875604fe1d6813f8a3a04fe28c813f858204fe57889888243262c090c99f02430b04090c99f0243308c090c3e90243007c090c06d0243044c090c11d024307e4090c45902431c4c090c0a702432634090c44502430e2c090c99102431794090c1d1030501b60368121933a04864cf8121803e048603a812191ea04864768121908a0486090813f880a04fe1d5813f875a04fe5f3813f900a04fe1b7813f85820c1a090c8450243048409fc989027f04fc0a4c99d029313940a4c1f5029301b40a4c01f029301d40a4c8f5029323b40a4c20d029305440a4c0a9029308dc0a4c36702932a9c0a4c14903030d2c0c0c99f030311640c0cb7703031c4c0c0c81f0303086c0c0c2d7032905264cf81498302052211bc99f046f2f9c11bc181017d08364c5820d80da083604c898c820b1d24082c701020b2634082c445020b0e2c082c105110d074610d81b6832b11140c64181830e299209fc2c1133d0486422812180da04864ce812191ea0486476812182e604864228121803e048647681219aae048609f8121932204820b9c40502e7264c0b9c89b100904fe476813f91561eaa053c749014f2634053c445014f1794529406d933e01b600f806d80ea01b6053806d80da04fe4c8813f933a04fe00f813f916604fe476813f916204fe03b813f824204fe4c4813f827e05ce3c8817390be05ce39c817384aa05ce0218394814f2114053c1f9014f1474053c519014f2624053c459014f0f54053c363014f2994053c2c1014f029c0b9c14902e70c1c0b9c04702e70eb4272413f933a04fe4cf813f880e04fe674813f902e04fe6ab813f87f204fe09f898c82ab152c0aac7210b8504fe4c5813f8bca04fe4f6813f8642261a090c99d024328ac090c55902431884090c4eb02432994090c98d024319fc41d406d933a01b64cf806d803e01b6476806d915601b6090806d908a01b609f806d880a01b6196806d9aae01b603681558f56262209fc99d027f007c09fc121027f211409fc1f5027f267c09fc8ab027f264c09fc4c5027f04fc0aac15502e71e1c0b9c15102e721a40b9c98902e70b3c0b9cadb02e70d8c240413f933e04fe272813f875a04fe1d5813f994e04fe532813f830a04fe19f813f859e04fe37d813f931a04fe3a6813f843604fe1c8813f888a04fe0db813f8bca262a090c519024305cc4c44105843631ca036c99d00db265c036c25f00db196c036c15104c9007e4ce801f933e007e036801f932e007e00f81059326041612f8105820a04860f781218e8a04864c481218e72048656d81219322048623081218cb60992082c01f020b264c082c06d020b265c082c99d020b262c082c25f020b23dc082c8ed020b04fc082c01f020b264c082c06d020b265c082c99d020b262c082c32d020b23dc082c8b3020b23b4082c8b1020b0414090c99d0243267c090c06d0243265c090c01f0243264c090c32d0243097c090c367024304840c0c06d0303265c0c0c01f0303264c0c0c99d0303262c0c0c25f030323dc0c0c8ed0303120c0c0c043072904164c481058aaa04160828181931a060633c883a820b120c082c043020904fe4c8813f915604fe241813f80860412090c13f014501b64c5806d931a01b604c806d824201b64ca806d803e01b64c9806d80da06064ce8181933e06060e88181933e06064ce8181824206064ca81818bca060600f818193260606036818182a206060a98181876e06060c08195984606565bb8195813a06560c58195843606520e8c4e503a3098c0e8c25d03a30cfc20a4195888a06da0c0c24b1339048647b81218242060647981818d8e060600f818193260606036818191da060604c8181832a06064ce8181813206060f7818187be06060aa8181829606060a88181896e06060c081d1908a074637981d18e52074633081d183f207465e181d1930e074632a81d18ce607462b081d181b6))) (q (ReplayFast.packedGroup 6 0x18a11bc72d046f1c740e14231933e08c622e8bd0845f05f4594420d880a08361258cd483b71b8c1df41c9933207262f281c99292072649781b6832b179c0cac5e5032b26640cac43f0481060e4cd81838e66060e448891c830330cc4cd4149867205265e3814992ba05264f583d282432634090ca070c310476129899c820b31ec082c88d020b07cc082c83111bd03964c480e5966a03962d985d4817f2e9c06a40bd8bd22e7200fcba70c01005e4c6801581ca005600b8015817e005600b8015803e005600a80bd81ca02f205fc8ab132102f608980bd823a02f60fc814880db2654036c94d0e11005e00b806d80da02f64cb80bd8132262a00bc01f002f005400bc113002f047400bc99f002f005c05ec459017b262c05ec99f017b029c05ec2b3017b357c4ca4017933e005e00f8017802a005e0898017823a005e0728017820a005e4c9801791ee005e22c80179316005e2f28017802e02f65d180bd858e02f610d80bd910602f63a680bd888a02f60db80bd8d4202f634880bd8d5a11c200bc99f002f267400bc0e5002f005400bc1f9002f283400bc3e1002f1ac400bc3ad002f100c00bc3fd002f007c00bc51d002f116400bc113002f047400bc105002f264c00bc121002f23dc00bc8ed002f297400bc5e5002f005c05ec2b3017b02ac05ec09d017b0f2405ec701017b076c05ec72d017b02940e240178bca005e32e80178a1e005e0898017823a005e4ca8017929a005e58080178ed6005e0f980179306005e3dd8017897e005e328801783de005e356801788e6005e3548017811a005e3948986802b039400ac105002b264c00ac121002b01b400ac997002b007c00ac99d002b267c00ac8f5002b23dc00ac8b3002b23b400ac8b1002b211400acb2b002b07d400ac015002f005c05ec015017b211405ec0e5017b007c05ec8b1017b267405ec99f017b331c05ec8ab017b060c05ec98b017b264405ec0bd017f19e405fc459017f0b2405fc749017f11140c040178f22005e26280179322005e1e58017867e005e22c80178922005e2a88017899e005e1e880178592005e4ca801782a2005e0ca801799a2005e0e480179316005e39680178906005e30b80178d72227a00ac845002b041400ac06d002b265c00ac01f002b01d400ac99f002b23d400ac8ed002b005c00ac015017f2f9c05f4183933a060e40b81839156060e1fc818390362642072c0e50307060c106c995041b095c106c105041b264c106c06d041b265c106c01f041b01d4106c99f041b23d4106c8f3041b22cc106c8ed041b22c4106c20d045f1164117c2b3045f1054117c67f045f2634117c22f04632674118c1f90463074420f422f908a08be0fa822f900a08be262822f86de08be44c822f911e08be1e5822f860e08be1178231901e08c619f8231932208c611d823194aa08c62e6823190f608c64b2823182061dd2072c18301cb2654072c99d01cb267c072c0e504631054118c1850463061c20f40e5830603964ca80e5820a03964c980e5803e03964cf80e59166039647680e5916203964c880e58f2203960728231822608c622c8231856608c6053898a841b1474106cbe71089060e0368183932e060e00f8183933a060e4cf81839166060e458818384b2060e12881838306083622c820d8e0208364c8820d94aa08364c5820d932208364c6820d8cf208364c6820d929a08364c8820d9abe06020c1c99f030711640c1c99f030726740c1c259030701b40c1c997030709440c1c183041b0cfc106c98d041b02644c54183933e060e4ce818384b2060e1e78183803e060e03681838242060e4cb818384a2060e1068183908a060e0e8818382e6060e08981838592060e37181838462060e506818387be060e1d781838d7e060e2f3818384c6060e00f8183908a060e2878183875a060e0898183830608de12b8237820a08de4c9823780ea08de47a823791da08de39c8237931608de30a82378b7a08de14d82378f5e08de3b58237936e08de3848237846e1bba131c1c904c71cb45254231803e08c61068231908a08c6118899084bb035c377423786de1492118c11d0463357c4c5420d820a08364c9820d898a08364cf820d933a083612c820d879e0836164820d84a208364ff820d80ee0836082820d93260836090820d91660836458820d82e608360ca820d932208363c881d1933a07462038cb2832b01dc0cac99d032b267c0cac33f032b28340cac3df032b33bc0cac3af032b1e440cac6bf032b07240cac5e7032b1cb40caca4b032b26340cac507032b261c0caccfd032b33fc4bf4183933e060e0c1819588b2267a0c1c2b3030704140c1c993030701b40c1c9970307007c0c1c0750307060c0cac30d032b0b543a44183933a060e128818384b2060e082818380da060e4cb818391ea060e4768183900a060e42281838966060e380818390ee26420b9c94d131904164ce810584960412020c0410c9d04160b98105932a04164ce8105880a04160908105803e04164cf810591ea041647b81059166041647681059162041652e81059aae04164c58105830604164ce8105880a0416272810582a204160a9810587d204161fc8105931604164cf810588b204161e78104830726440c1c35703071ce40c1ca790307193c0c1c94b0307010c0c1c183032b01d40cac50f032b) (q (ReplayFast.packedGroup 6 0x38633c80e1913603864c480e18f8a03861b780e18a9e038643e80e181ea038628380e19336038602180e18e2a038634980e190ae038609d80e1933203864a680e189f203861d180e1893e038607081f78a9e07de43e81f781ea07de28381f7857e07de0f981f7833607de238898a81c3077c070c0b901c307dc070c30f01c30234070413b996204ee0b2813b84a204ee12c813b922e04ee19f813b80ea04ee4ea813b951604ee251813b906604ee222813a82e7192c0b9c71f02e7265c0b9c67902e733b40b9c99302e7226c0b9c98902e70dbc0b9c54f02e721f40b9c0f502e7141c0b9c04302e707c40b9c96302e719140b9c71502e71a4c0b9c85702e705940b9c17d02e726640b9c17306e30df41b8425d99620976470825d84a2097612c825d85922042079c99d01e71414079cced01e71914079c99301e7265c079c54f01e721f4079c0f501e7141c079c99b01e7192c079c71f01e7010c079c0f304bb265c12ec64b04bb1c7c12ec40904bb19e412ec14f07bd03ce33c80f3829e03ce38a80f38d2603ce4b380f392ca03ce04980f381e60976049825d8cf209764cb825d933609762ac825d83c209760be825d933209760e5825d929a097627c825d893e09764e6825d83ee097605c825d83be0976073825d9786097634e825d8d8609763608b6a81e7161c079c0f304bb19e412ec99304bb32c412ec3c504bb094412ec25904bb0fe412ec33f04bb1a3412ec44504bb058c12ec6a304bb1dfc12e40f3933203ce4a680f3874603ce24f80f381e6146e42e851b9656146e0cd851b850607ca079c69d01e7039c079c0b901e7130c079c51b01e707dc079c98901e703cc5c54559996215661e2855984a2156612c855987f22042282c6450a0b14142acc4bf0ab315642c4c9970b1326542c4c99d0b1314142c4c5890b3714142cdc93b13351626238898a8b0f262c238c64b08e319e4238c2b308e31c7c238c69308e3153c238c71508e312dc238c99908e3161c238c85708e31f04238c4710b1313ec2c4c8b50b13029c2c4c2250b131acc67b4471856611c625b8471933211c638f8471898a11c22c3c64b0b0f19e42c3c71f0b0f1a4c2c3c54f0b0f1c542c3c2b30b0f12dc2c3c9990b0f266c2c3c5870b1325942c4c9670b13053c2c4c3df0b1309842c4c40f0b1307cc2c4c77f0b1316242cdc4fb0b37029c2cdc2250b3733dc2cdc0d70b371acc2cdc6ef0b37217445a45899336162632585898cf2162615985898e3e162634985898a9e162638a8589896e16264cc8589893e16264b2858992ce16260a78589965616261598589896e16264cc85898cf216264cd85898e3e16261ef858984c21626207858983e616263bf85898dde1626238858981ae162605c85898b16162650d85898aa2162640b8589830a16260c388d28b0f0acc2c3c6790b0f266c2c3c71f0b0f21cc2c3c58f136115fe5f880f88ab319142ac457581aa15d66a381488993266c264c71f099327f4264c4c90aeb23442bac7850aeb33843a04559932e156633c855988ba15664ca85598566156632585598e3e1566349855982fa1d2a2aac9990aab2234292454b8c321cc2282c9970a0b192c282c71f0a0b14142a5c6790a971914349452590622222282c71f0a0b264c282c99d0a0b103c282c14b0a0b092c282c4d90a0b2654282c98b0a0b0654140c98b0503190c14043c389e6244a15ac2b5078711141e144f5998213d21b9c2a306e5011610c8045887e011227ec99509fb0d4c27ec05b05b9098e660826289eb32e427acd4f09eb322c5de4055932a015610c805585ca01565918055804e0156022805489d72efc28444cd9316133630d8c748993098424744b7933a12de65884b7986e10aa23ec0f708fb036c317447388b21d22131c8ff04c511c64cd8471908a11c6504848e88cf0bcc2e3446584a611961a087e0887316244ce4431928e058a1fdcca710d50fe637183f98d3a0fe6160899e86e3066c1b8cc1906e317944c5430f90fa0c3e2a7830f8e3e0c3e1b885ea81eb03d4187c0db061d0f7605c8844876b1ecc1dac7b50dc10e6e4cf839b88b21d221cbc4cd072f36f42cd43958d560e52172c99505cb0864172c43f05c90e564cd83958d5e0e5646883958efe027a16ec99505bb086416ec43f05b90e464c683918cf20e4636d86a482ab1cf4269407b80f201ee03d815487030adc1c0c341180d0de60a9837993160de64c6809886e718643a9437181e6146a1a2cd2d068b1e741a2cd41068b2a941a2cabf0b0d0ce64c983398f0a03e2190cd6511a90c66227831988721d32189c81d06272fbc6094311998223aa187c71f09f90106021804084c309844c6430d8cf22632184c445061325341a243078c2a2e92173c1871419045e0078117901e045a16bccc30bfd0b5629d874a84b7264412dc08d04b50b46222868c858b11941b842ab932e0aae12983208543272c150c0bf05431cc4150cc0d05432e9c2fa429d9b5a0a764938dae852f268c14bc62513250a56632829584821e62144c1490513160c5d442738c8e09ce6028bbc84d32ee41bc426799162ef2131cc0104c724ac120cb4119ad08ee685823b900e343201ec989007b00f41624063933e018e5198063858e018e1648063941a018e1258ac080a310241f4403980720146028806280cb12bc23e406380ca) (ReplayFast.packedGroup 6 0x13e40ef408f8c32023e601808f977e023e606808f945a023e5f68bbc808f261c023c08f008f265c023c0470173010c079408f9316023e38e808f808e023e069808f82fa023e33f808f8c2a023e3258692808f261c023c0d3008f2624023c0b9008f265c023c08f008f2674023c84d008f2ffc023c047059b180c166c995059b0fe44cd40b986e202e605c82cd93260b3659f82cd93160b3606982cd88720b360dd8098825713f447040b9997202e669080b9817204ae4ca812b89ba04ae686812b964204ae3b7812b966e04ae4c3812b817e04ae472812b903a04ae2fe812b8eee04ae069812b859a04ae1c2812b91de04ae26b812b8f3604ae4c5812b88e204ae4ce812b931204ae5c3812b9a9204ae159812b980604ae4e5812b974e04ae2fa812b981a04ae666812b932604ae30c812b9b7a04ae5f6812b8c0204ae516812b84c604ae660812b9a5a04ae66b812b9a8204ae55f812b874204ae6f3812b825611ee5f4847b8dca11ee25b8c2e88e3034c238c43908e306ec04c40b9930e02e64c480b9931602e64c980b9933a02e606980b98cfe02e65c380b9817211c64c5847181a611c621c84718376026205cc99b0173075405cc0710173295405cc94d0173179405cc71d017318ac05cc7250173357c05cc6a501732cac05cc1df01731b6405cc0b908e312e4238ccf508e330a4238c83108e324b4238c92f08e31dac238c77f08e3132c238c0b108e3259c238c91508e3035c238c8390e3504ae6f3812b932a04ae3bd812b953204ae567812b82560f0221ac4e30d4104ae095862687d723941f5c4b5059903de55f80f79bce285a069c98701a703dc069c0d307d70fac1fcc98b07f317941fcc71d07f333b41fcc99307f3265c1fcc99d07f3094c1fcc83707f30d1c1fcc94d07f319e41fcc07107f30fe421ac997086b0d1c58943f993120fe625e83f989860fe639d83f988f60fe62af83f990760fe665383f98eaa0fe643583f983be0fe627f86a887d7265c1f5c99d07d7094c1f5c04307d720641f5c99b07d707441f5cce907d710d41f5c2ab07d7157c1f5c98907d705cc39d43a393fa0e8e46883a38e760e8e33c83a38e6e0e8e41983a3891e0e8e28c89a681931094064c76b0191034e07b80d399da034e4c980d39316034e07b80d38746034e27c80d381a60fae33c8d5e874726741d1c99b0747101c06c42dd8f1219ba07bc99d01ef19e407bc99501ef03dc16ec99705bb0adc16ec98b05bb1c7416ec98705bb2ffc16ec3bd05bb343c16ec98905bb157c0c940f7932a03de07b82dd88ba133a07bc99501ef0e8c07bc4dd01ef0acc07bcd2101ef262c07bc71d01ef179407bcdbd01ef267407bcb2101ef1dbc07bcba701ef052407bc8e501ef261c07bc35301ef343407bc83d01ef32e407bcc0301ef207407bc61901ef19e407bc2dd01ef131c07b42dd93120b7659b82dd970e0b7615082dd9a920b762a882dd86e20b7647782dd93ae0b7666682dd89ae0b7616e83eb962e0fae3cd83eb9b120fae55283eb932a0fae26e83eb85660fae68683eb9bce0fae1df83eb97d20fae55f83eb93620fae44683eb9a820fae14b8c0a874703dc1d1c9950747133c1d1c459167d0dc64ce837193160dc61258371914e026207bc99d01ef264c07bc24b01ef103c07bc98b01ef179407bc71d01ef308c14040db81ee036e06d8638800f1c5c003c72f000f1b4c003430f8abe233208ec407023b0fcc1f54095823a02520fbc08b03ef26740fbc40703ef07dc187c67f01b107de4cb81f7811607de2a781f78c9604ca0b9c1330cf104ee285813b811604ee33c813b8c9604ce4ce8133907610e207acceb133903ce29f898881c3197c68a408b8cf2022e070808b811603ce4ca80f3906e03ce4c580f3933203ce38f88a28117267c045c99d0117022c079cbff01e72624079c4c701e7022c079c9ad1325034e2628c3481170384045c54f0117022c069c99501a7141c069c87d01a703d4069c0d301e72f0c079c7f101e7143c079c83701e72664079c3a301e725345c940d38a9e034e04580d3932a034e43e80d381ea034e28380d381c2034e4cd80d38c96034e38f80d381a603ce41b80f3933203ce27c80f3931603ce4ca80f3929a03ce33c80f38bca03ce44080f3983203ce430819a81a733b44c9408b8c96022e070808b933e022e4ce808b81a6022e15b808b8682022e129808b9606022e33c808b8a9e022e38f808b8e2a022e349808b90c2022e3f0808b81162622069c0e101a72674069c0d301e703dc079c0db01e7169c68f40d381c2034e4cf80d39316034e32580d38cf2034e4ce80d3832a034e4cd80d38276034e41b80d39332034e03880d38e3e034e0a780d38a9e034e07980d381a604ce30d8133908a04ce2648133800204ce41b8133933204ce4ce813384a604ce1a08133856e04ce20481338f8a04ce26c8133996604ce29c8133826605ce34b81738d3205ce22281738ece05ce3c7817391a205ce030822481e7267c079c98b01e72674079c0f302e7266c0b9c13b02e724ec238413b8c9604ee33c813b933a04ee38f813b829e04ee4c9813b881e0f7a079c64501e719e4079c0e101e7267c079c2c101e7192c079c71f01e728cc34940e1933e03864cb80e18a0a03864ce80e199da03864c980e181e603860b980e18c8a038632580e18e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2354095c54f02571c0c56b40b1933a02c604a80b182ca1222051c07b01470254051c9990147267c051c12b0147262c051c0a3016336f4058c73b01631574058c71d01632674058c09501632664058c99f01630f14058c07b016319e4058c6190163300c058cbed0163379c058c1650163362c058c14b01633484058c35701630214058c5dd0163264c058cccd0163226c058c3f30163323c058c81701630f9c058c99b01631024058c40101631034058c73701632b54058c297016332e4058c83d016320dc058c25101630964058c79501633524058c0b102d70cfc0b5c70502d725940b5c9d502d72a2c0b5c58502d7342c0b5c44502d710dc0b5c43b02d71a940b5c24502d720cc0b5c4d702d72f540b5c5d902d701840b5c50702d72c840b5c76f02d708240b5c81d02d705ac0b9c99302e707a40b9c0ef02e716640b9c1cb02e702040b9c94f02e7077c0b9cba102e70d3c55b416b966a05ae05f816b97ee05ae606816b8e6205ae58b816b980205ae696816b8f3e05ae552816b878205ae279816b99ae05ae660816b803e28b2095c99502572754095c2b30257061409540a3812a028e4ce80a39332028e03d80a382ca028e4c480a383d2028e4cf80a38296028e3ee80a39962028e1ef80a384a2028e20080a3881a028e19f80a39aa6028e54580a3886e028e0b5832a8077265401dc03b0147084c051c9c501470bbc051c2f7138101ee4cc807b80f6028e41b899680f7262c03dc67900f7267403dc09500f7267c03dc99900f7052c03dc17300f7267403dc09500f7267c03dc07b014732c4051c44501470944051c259014505ce4ca817393aa05ce0c28173830e2b0a051c33f1515022e0458370812b267404ac99f012b262c04ac0a3012b0bb404ac09502e7028c0b9c99d02e71cec0b9c2d302e712240b9c55f02e50bb64c482ed970e0bb604c899685a731c421c4191883e32ea04ac98b012b267c04ac0a3012b267404ac363012b266404ac2d3012b117404ac3f5012b265404ac2b3012b0d4c04ac095032319e41c84095932e025612980958322025604a82ed86620bb640a82ed8cf20bb605382ed85da0e8e0308ca887230e441d1c98b07471c743b242d387220b4e1b182d393320b4e4cd82d393160b4e38e82d3933e0b4e05182d3933a0b4e33c82d38e760b4e03882d387ea0b4e4ca82d385660b4e16983a38132262a169c99705a7144c169c48905a72ffc169c25305a7264c169c55f05a70cc4169c83b05a71684169c36f05a70b34169c61d05a708d4169c2d3074722c41d1c785074701f41d143f593160fd64cd83f586c60fd64cc83f580e20fd61c883f58e760fd633c83f58bca0fd638e83f5933e0fd605183f5933a0fd61ab83f5929a0fd64c983f587ea0fe64cb83f989120fe616083f9970e0fe612983f98abe0fe619883f990760fe62d083f987f213661b784d9994e136630e84d9835e0b4a1fac07107eb1cec1fac67907eb1c741fac69307eb187405c4391933a0e464cf839181460e464c48391970e0e464cb8391931602621b1c39106c7262c1b1c71d06c719e41b1c76506c50e464ce8391933e0e46051839193120e465c38391932e0e464c5809886c720dc4cb419f833e0d8e2f3839086ab1cec1aac07106ab0b34169426784ce17a2166c13b0599064e4cf8193856610ca051c98701471c7c051c0a3032726240c9c541032719e40c9c193131504764cc811d929a0476510811d9062213a051c4d90147261c051c3550147265c051c99d0147267c051c2c101471164051cc4b01470d8c051cbff0147094c051c9950147262c051c5070147029c051c9990147093c051c0a302390d5633c8355930e0d5626c8355932e0d564cf835585820d564ce83558a160d5612983558e3e0d565ff8355932a0d56283835593b60d561aa83f58afa0fd64cd83f593160fd61fa850f89b2143e41b899687eb26641fac5e507eb25341fac6a907eb205c1fac3f510d50c864ce832193360c8621c8c7080f7261c03dc71f00f721f403dc50700f701ec190c691064306541904505930e141638f850590fa141627c85059146141603d8b10803b006400ec6dd003b268c00ec01d0a0b26c4282c445062903ce47780f3962e03ce26b80f289c717c431444d99316026225ccd21097109261af824984921e5a25cc7cf0973090469644b79a4212de3cf84b78f3612de69684b789ba12de68582628483240c120c241122512d600c81fe816f15ac05bc5a3016d128e49184a3853a26aa1a2c4e9068b0c3c1a2c4d706890f066cd83c19a420f0668a83c18f9e0f0669483c1957e0f064fa83c18782128e46b84a39532128e6d684a39b5e128e69e84a3923e128e1ed8a40816f199c33640858e3a021604280b7816e31e223dcbbd08f717a4075ccc301d7335c0754471810611c60428296803702d400dc0b7052d006600c801b80362c321b8c047133d0c3e65c8262859b011c4cf40f3980203ce6c480f39a4203ce26e8bea81a709446114047808e034e4ce80d381a603ce33f80f3930e03ce39d80f381e60b364cb82cd859a0c3e207830f84be0c3e14084e4859b011c166c4c713250a063f6828190760a06187899481e7011c079c99d01e731c4079c0f30503103c140c24b05031364140c98b05031c74140c5e5050103ce02380f3898e264a05cc5dd0173) (ReplayFast.packedGroup 6 0x24c051c9970147266c051c0710147153c051c08b014703cc051c5e501471c74051c99d0147052c051c58d01471a44051c577014713ec051c3df01471024051c40f0147264c051cb2b014727f4051c0a3034f23440d3c1df034f1e140d3c339034f129c0d3c74f034f0f2c0d3c719034f223c0d3c899034f242c0d3c111034f32ac0d3c92f0c7d05de233881482e719d466f40f58a9e03d642280f59656028a079c99d01e70254079c14b01e703d4079c09301e7265c079c98701e703cc0b9c99502e7141c0b9c98b02e726740b9c35702e7264c0b9c50500f503d621c899a81e72674079c09501e7052c079c43901e70254079c98b01e71c74079c98701e701ec079c99f01e70acc079c67901e7228c079cd0d01e728cc079c26101e71864079cb1f01e71dbc079c5fd01e72fb4079c20901e71ddc079c81d01e7300c079c09301e707dc079cde701e73524079c5e501e7038c079c99d01e7052c079c99b01e701c4079cba701e70524079cbf701e73034079c73101e70e14079c0f501e71544079c18501e7061c079c41f01e7329c079cdbd01e70f7c079c8a701e71024079c99301e73334079c17301e722c4079c4cd01e713ec079c60f01e70a5c079ccb901e505ce4cd817393fa134207ac98b01eb025407ac07b01eb266c07ac07101eb19e407ac98701eb024c07ac1f701eb179407ac71d01eb038c07ac99d01eb052c07ac58d01eb1a4407ac4fb01eb05cc07ac98701eb025407ac67901eb262c07ac71d01eb01ec07ac5e501eb1a4407ac4fb01eb163407ac6d301eb266c07ac07101eb024c07ac1f701eb265c07ac54f01eb267407ac14b01eb095c07ac24b01eb27fc07ac0a301eb264c07acbf101eb077c07ac84501eb1e1407ac4c901eb03d41ef4173994e05ce0db8173899a05ce3b3817382ea05ce0bb817391a205ce257817391d205ce45381738c7e05ce10f817382220f2a07ac88501eb129c07ac3cb01eb225407ac89910f1024e03d80939316024e2f28093933a024e04a80938296024e4cf80938582024e51980938cf2024e04980f5813603d659780f584a603d624480f5970e03d64c980f5867a03d64c480f586de03d62ae80f58e7603d619080f595aa03d616680f580e203d611a80f5865e03d62d280f58b3a03d638880f58dd603d628c80f58efe03d63c280f5834e03d608780f597b203d61b580f5910203d64aa80f589aa03d633880f589c614f2049c09501272674049c253012722ac049c99d0127094c049c99f01270b04049c98701272f7c049c095012719e4049c07b0127262c049c5e501271c74049c0e30127052c049c99b012703d4049c1bf012702a4049c1bd0127024c0b9c99302e726240b9c55102e7187c0b9c34102e726540b9c50702e7108c0b9c3fb0d5103d64cd80f5933a03d612980f5933e03d616080f5930e03d65ef80f5812a03d633c80f580f603d64c580f58bca03d638e80f581c603d60a580f5994e03d607a8173933a05ce1298173812a05ce0a58173994e05ce4cd8173930e05ce33c817380f605ce4c581738bca05ce38e817381c605ce0b981cb812a072e48281cb9326072e4ce81cb8296072e1ef81cb8812072e4c581cb933e072e16081cb80f6072e4cd81cb80e2072e04581cb84a6072e4c381cb97be072e33c81cb8bca072e23281cb8682072e4c481cb865e072e30f81cb8e76072e05181cb86aa072e25081cb916213220b9c99502e725340b9c87d02e717ac0b9c50702e71aa40b9c4af10d503d65e280f584ee03d64c480f5932a03d621180f5929a03d628380f590d61aa2071c99d01c7038c07ac99b01eb101c07ac09501eb052c1ef40e381c603d60b980f5932a03d603d80f5839603d607a81e19326078604a81e18e0a078624f81e18dea078638381e18e0607864ce81e1829607864cf81e1859a07862d581e187e607864c581e1878a078627c81e192ce07864b281e197e207862f281e19abe07860ef81e18d4a078611381e181ae07865848c28820b23a408241cb82e6072e4ca81cb81c6072e03d81cb933a072e04a81cb8296072e33c81cb8b56072e1f981cb8bde072e1e281cb9326072e27c81cb97e2072e4c581cb8e3a072e2f281cb80e2072e6af81cb8c36072e35281cb94aa072e0ef81cb9102072e67781cb844e0e520b9c99d02e702540b9c14b02e7267c0b9c9d502e706140b9c187158505ae1f6816b88020f9a071c98701c71c7c071c07b01c719e4071c16b01c72674071c3f301c7038c40b416b932a05ae283816b8b9e262a071c99d01c70254071c99f01c72754071c18501c7061c20f40b18e621862051c61d14cd01ee04a807b933201ee0b2807b933a01ee0a5807b933e01ee03d80a383c2028e0be80a380c6028e11780a38462028e51980a38396028e4c980a3932a028e4cb80a3858e028e16480a38e5a028e1e280a381c6028e44d80a3997a028e38180a392ce028e4b280a387be028e19080a39586028e20480a3822e028e2f380a38d4a161203dc99900f701ec051c0a30161038e04a80e3933e038e0be80e3933a038e0b280e3845e038e51980e38596038e11880e3932e038e4ca80e388ba038e20d80e3878a038e09580e38296038e0f080e38396038e0e680e39516038e21d80e388a2038e4c480e380e6038e071816b9a0a05ae162816b87e20f9a095c9870257)) (q (ReplayFast.packedGroup 6 0x20dc4cc431b844e0c6e55f831b86360c92190c5cb042d0c6e4f282168563362c158c99905630ac418dc59f0637172c18dc21706370c9418dc20306371f2418dc2b506370f1c6cd43199b6a0c5e6c782b085ef32e44774271893609c669f827085db34f41c342d38ec236ca166cacf0f790b165678da6856b27d43de42b193ea369a154cd2f1a850a06696879e84c334b46a142478bfa1de2005c00b0ef108c62fe87768457002c3bb42279bce1f32112cde70ed9085e6f3876284270184319420d8aaa26320a7c581029d04ee041813a83f3003453041f7855e11920f0c3f30ba5038e071899883ab15a44ca4045808a26520aac2b3063104fe239899e810305544c44039817600e203cc079027d01fe03f8080810b02144c641cb8d2626420e4c20d133906fe0d382a8837b091c15841a7829217d20cbc0f9032f065c0f941778cf205de27981778dca05de14b8177985e05de37e88b8802b00544ce417389ae1e72079c3d706e5038e3b580e392521a3a04acd591325022e231808b8c9a1bba023c40707bd005604580159a0600560048015933e00564c98015802a011e4c480479142011e023809581e6069a00acb870029022e00a808b8012022e4ca808b812a022e12f808b837a022e4c4808b8e76022e04580e3802a038e4ca80e3812a038e0de80e39312038e0b980e398e2122a045c08b01c7267c071c0e302ed06f612f81bd987a267a04ac015012b265404ac343012b002404ac993012b267c04ac047012b0adc04ac337012b06f404ac0f3012b34e404ac55f012906f600a81bd970e267a0d3cd39034f157c2444177868605de15b817791e205de19d81778abe0ca20b9c99f02e700540b9c73b02e719e40b9c281065904ee05a8c7e808f04ec023410594aa21c200ac0151339038e44b80f2802b038c00ac015020b10e44cd40e39316038e4cb80e38296026200ac0e3002b041400a414f856a1a5a082c40f020b092c27240e38296038e4cb80e38132262a00ac015131501c603083c8802b038c00ac407002b0054038c67f01b100564c98015932e0056004801581c6005621c80158e3a00563c48015912600560a78015802a01c6325807192761c4200ac439002b085400ac407002b095c00acc23002b01c400ac71d002b179400ac015020b25340824071932a01c60388173965605ce0fc81739446331a079c98901e7157418b40e38116038e4c980e3932e038e00480e38f12038e44980e381c603ce34080f38d0603ce59580f392761c42071c99301c7265c071c00901c7224c071c4f101c7022c071c99301c7265c071c00901c71e24071c89301c705cc071c99301c7265c071c5e501c70024071c78901c7224c071c99f01c7095c071c7a501c732c4071c95b01c701c4071c0e301e72954079cb2b01e71fd4079c99501e729dc079c51d01e70d4c079c06101e7209c079c81701e70acc079c31b01e505ce49d871081e70b8c079c2df01e7086c079c4450ba5038e0388ad881af044431740a39806028e30c8930812b1f6c15c40938432085a004c00901270254049c99d0127052c21c407b8fa2030a004c99d00130254004c14b0013262c004c99b0013038c004c00900f7265403dc09300f7265c03dc07b01470d5c051c99301470f7c051c40901470754051c08b01471794051c71d014719e4051c07101472954051c6a50147357c051cb2b0147186c051c1df0147089c051cc2901470e54051c86b01471dfc051c881014724bc051c0f50147259c06b400980f600264cd80098a4e00266cd80099bce00264cf800981e6002604980099a92002607180099b1200264ce8009812a00260a580099a42002626e80098566002618c800997da002651980098cf200263b980099806002630c80098ef200260518009964200263b78009841200260968009974e00260a4800997ee002660680098e6200261c2800986a600260048173888a05ce4a681738aa205ce3a681739a1a05ce0c28173830e05ce22a8173883e05ce6de817387be05ce40b8173868a05ce200817387ee05ce516817397aa05ce3008173966a05ce3ee817382ee0cfa004c07b0013266c004c08b0013024c004c9970013262c004c5e500131c74004c0e300132674004c0950013052c004c58d00132234004c6d300131b64004c3df00131024004c40f0013264c004c4d10013021c004c77f00130e54004c0f500131f64004c19900130724004c0d70013132c004c9590013259c00440f5932603d637680f594b20f2a051c98b0147266c051c07b01470254051c99f01470acc051c071014719e4051c08b014703cc051c0930147265c051c5e501471c74051c99d0147052c051c8a301470984051c3530147028c07ac8b101eb0f7c07ac40f01eb264c07ac0f502e707e40b9c4fb02e708ac0b9c3c902e729ec0b9c22502e7029c0b9c94502e725240b9c55102e7163c0b9c8bd02e71b4c0b9c18502e7107c0b9c173034f0cbc0d3c7dd034f05dc2764173932605ce4cd8173834e05ce4c98173895e05ce31f8173822205ca0d3c1f3034f1dfc34a40a3812a028e03d80a39316028e4cf80a38566028e33c80a39466028e4cd80a384c2028e04580a3933a028e0a580a38146069e2a881a7830a069e0c381a7882e069e1ef81a79326069e20481a793fa1342051c095014701ec051c98b0147) (q (ReplayFast.packedGroup 6 0x35e49a80d7836e035e43580d78436035e23e80d7995e035e11980d781ae03d20b5c01502d726440b5c14b1339051e61d81479982051e25b814799ae051e552814789e6051e3d8814789720c6a099c7890267224c69541178daa2e7a023c015008f2644023c99d008f052c023c04713350366551824080e32a8c14a403b802a00ee4c8803b933a00ee4c4803b811a00ee480803b830e00ee0f4803b829600ee0e2803b839e00ee230803b932a00ee038803b933200ee21f803a80e32674038c01500e32644038c98900e30234038c99500e307a4038c90100e3052c038c67f00e30714038c1cf00e31cb4038c8a900e3262c038c5e500e30acc038c7dd00e30d4c038c33f00e3083c038c3df00e31004038c40d00e3033c038c29900e301c465440d78206035a01dc99500770acc01dc14b0077262401dc4e7007705ac01dc03b01b3055406cc45501dd01ce10b832480af11145c14055997213d201dc9950077262401dc1e90077023401dc03b0e1d00ce55f8033953600ce3d18033979e00ce3d8832a803f362c1964015933a00560198015802a007e4c9801f86ae262a00ac99f002b262c00ac015003f266400fc329003f00cc00fc99d003f007c02ac05500af0f1402bc00900af01cc02bccb100af094402bc7e700af25f402bc96500af015c06cc59501b3225c06cc3f301b30d5c06cc71d01b3097406cc14701b3045c06ccbf101b3179c06cc58501b31a9433c4073802a01ce41b899880af005402bc99900af267402bc32900af00cc02bc01f00af015402bc321133501561ab8055801201563f38055878a015663880558012015628f80558e76015633c8055912e01561f98055906e015621c805592fa01564cd805592ce015602a8832803f267400fc033003f007c02bc99300af0d5c4c5401f933e007e004801f8652007e06c801f933a007e4c4801f8fba007e00a801f9332007e00f805783e2015e3c480579126015e1e280579962015e128805784ba015e408805780e6015e659805785f2015e62988ba803f262c00fc015003f266400fc837003f002400fc033003f2cdc00fc821003f262400fc9cb003f0ca400fc7e7003f007c02bc67700af2c8402bc33100af239402bc81d00af2e9c02bc1a700af028c02bc83d00af267402bc33b00af13a402bc35700af333402bcc3b00af32e402bccc100af0a5402bcc0300af036402bc13300af366c02bc35700af333402bc00900af266402bc83700af32e402bccc100af335c02bc7e700af19dc02bcb2100af352402bc3f300af1c7402bc78900af224c02bc95b00af34ac02bc61900af36f402bc60d00af362c02bc3c500af148402bcbed00af021402bc23b00af180402bc29700af0c3c02bc4f300af1e7402bcd1500af2a9402bcb6100af2afc02bc2b100af2cb402bcd8f00af1f2402bca9b00af089c02bc75b00af081402bcb9b00af085c02bc5e900af172c02bcc2f00af36d402bc14b00af15fc26d401f933a007e4c4801f802a007e4cc801f906e007e41e801f8066007e1ab801f999a007e38e801f8012007e194801f8fce007e449801f8c32007e601801f966e007e410801f946e007e1e2801f82ae007e290801f9642007e198801f91ca007e40e801f8542007e17b801f97da007e042801f8476007e5d3801f8066007e194801f8012007e3f3801f81b2007e3c4801f9126007e4ad801f9a56007e14b801f802a007e4cc801f906e007e65c801f966e007e4c4801f8c32007e601801f946e007e4ce801f878a007e0ab801f9642007e410801f9396007e198801f91ca007e40e801f8542007e58b801f9962007e6a4801f87e6007e099801f9b36007e6de801f8c1a007e6c5801f834e007e19d801f9982007e14a801f99ae007e00f805782ee015e12080578f3a015e55280579a2a015e5b08057957e015e1588057965a015e6c780578f92015e54d8057844e015e3ad805780ae0cbe5cd832f9b6a0cbe2f4832f89b60cbe617832f85ba0cbe0a58bf08477342c11dc23b065f0654197c809149504ce4c581338e3a04ce099832f933a0cbe33c832f88720cbe0a589dc826719e4099c329026728dc099c73902650c860e8825c81b3262c06cc32f01b3267c06cc99d01b3005406cc99901b3266c06cc40701b332c406cc25101b30c8406c432f86520cbe33c832f93360cbe51b832f8e7204ca190c67906432674190c98906431f74190c71d06430cfc4ee408b9332022e21f8a3480ab259402acbf10b0900ce4cf8033802a00ce4cc8033933a00ce4ca8033887e00ce0198055881e01561a9805595e60156125805580aa022e15e808b8576022e61083e480672654019c99f00670acc01940579b7a0c82019c99f00672654019c32900670024019c9930067224c019c32f00671e24019c01500672664019c99d006710fc019c35300670fcc019c21900672bcc019c2e500670114019c0570067017c019c257006700cc045c26d011715c40454345842e0c92197c99f065f0cbc1a2c2b313290cee601833b981a0cee30c833b93120cee4e5833b966e0cee516833b97da007a197c015065f2664197c99f065f2654197c43f065d0cde694833788e22eca198cba701a90cbe09f899a865b363c15840f78f3603de48380f7954a03da195c227065736d4190c32106490c6618c85ca8653265c194c0150653) (ReplayFast.packedGroup 6 0xfe0aa803f86a600fe159803f958600fe6c4803f974e00fe06b803f9b3600fe6de803f884e00fe107803f867e00fe298803f97ae00fe2ba803f915200fe4a7803f861600fe14c803f819e00fe153803f86b600fe135803f85be00fe6a4803f817600fe0a3803f86060dfa008c03b00230054008c99100232674008c5ab0023264c008c89b0023052c008c18700230614008cac300232664008c5e50023107c008c3190023004401fc5dd007f253401fc03f00ff297403fc8b300ff211403fcca700ff08d403fc68f00ff01fc081c0790207086c081c2c7069900fe00a803f933a00fe4c8803f829600fe0c3803f830a00fe561803f933200fe008803f8cfe00fe4a6803f92f600fe2d5803f883e00fe653803f807600fe4c9803f913600fe4cc803f8bca00fe00a803f933a00fe4c8803f829600fe18c803f823a00fe25e803f88c600fe088803f821e00fe081803f8c5e00fe396803f838a00fe12d803f8ac21692008c197002300ec008c01500232644008c99d002316ac008c9930023226c008c14b0023061c008c18500232b0c008c99900231794008c41f002319fc008c1f100230c64008c99500230acc008c011007f22c401fc8b3007f1d2401fc3df007f329c01fc235007f055401fc9c3007f111401fc43d007f100401fc40d007f06dc01fc21b007f00fc08ac233022b1dfc08ac26f022b14c408ac145022b22a408ac295022b146408ac213063500fe458803f916600fe4e1803f932600fe44d803f8bca00fe4c8803f81f200fe377803f80f200fe0cc803f908a00fe3b8803f91a200fe28c803f871200fe350803f8b1a00fe419803f865200fe4b7803f822a00fe395803f8e8e00fe04d803f92d21a6a008c01500232644008c18700232674008c1850023107c008c14b0023329c008c99500230d4c008c2b30023065c008c03b00230054008c99100232674008c5ab0023264c008c89b0023052c008c18700230614008cac300232664008c5e50023107c008c0d7002307c4008c31900231d24008c3df00230f84008c23500230554008c44500231004008c40d002314ac008c6970023086c008c90b00232434008c1a50023004401fc031007f1e2c01fcbd7007f09b401fc34f007d069610d81a5932606964cc81a593fa06962f281a5932206960c381a5830a069633f81a5933a069619f81a5995e069600081a5846606963b881a581f2069637781a58e2206961c481a5891e069610681a592de069641a81a58656069639581a58e8e06962c981a58136069611d81a592d206960d283b4869f0a944a741979972065e01d8197802a065e4c88197933a065e2d581979326065e44d81979862065e0f881978542065e5f681978412065e40e81979796065e60181978c32065e1238197870a065e17b81978296065e0c38197830a065e56181979332065e2f281978632065e29381979b12065e5d38197883e065e33f819781ae065e6cd81979b7a065e2348197941e065e1ef8197994e065e1f08197846a065e200819787ee065e1a781978bba065e4a6819792f6065e0cb8355908a0d560db835583ea0d563d68078869f264c1a7c991069f061c1a7c185069f107c1a7c14b069f08d41a7c427069f113c1a7c455069f283c1a7cccd069f26541a7cd0d069f0d4c1a7c4d7069f083c1a7c33f069f14c41a7cbd7069f1e2c1a7c575069f22a41a7c94f069f010c1a7c30b069f0a9c1a7c35b069f1b9c1a7cd49028d065e4c981979332065e59381978b02065e29581978b22065e41881978436065e0cb834f82060d3e088834f84660d3e317834f84de0d3e3968bd6841f2654107c20f069f119c137434d846609ba19dc019065f07fc07b420b8a3e082e4ad820a8267256c0994145830a05160c38145883e01fe0c3807f830a01fe19f807f828a01fe0fa807f806201fe0ef807f94d601fe021807e848b13dc1224329865220ca196cc8b06010cae36b832b906a0ca649a8ac686432aac190c0610637265418dc0cf06370d34171431993360c6600a831993220c664ce831982960c6620383de856311ac08b42a1974e08e212ecba70291057612e815d82ba331214ac5e5052b005414ac991052b19fc14ac03b052b146414ac115052b2aac14ac6a1052b2b1c14ac25b052b26fc68c425d8dae10d2105c5f10417082c12ec67f1711090621f868c84771cd411dc747135508164ca82059b7a08161668205840a08ee113823b938a08ee192823b887e08ee10b823b9b120c62102cdbd040b0b34102c227040b0c94102c217040b172c102cdb5040b2f3c102c2c5040b366c102cd8f040b33bc102c38d1b1107c64c881f182fa148a0bbcc0302ef03ac0bbc1770bd1069e45081a78ab6069e26187e882ef322c5de416b8fee155a01dc03b02d700540b5c98902d726440b5c1e902d702340b5c99d02d711840b5c14b02d724040b5c40f02d7061c69340f5861e241a06bc99d01af052c21c4047887e011e1db868c8077005401dc9890077264401dc1e9007705ac01dc97f0077061401dc03b008f0f3c023c7dd133900ee4c4803b802a00ee4c8803b978a00ee0f4803b82d600ee4bf803b830e00ee0c2803b8cfe00ee046803b838a00ee396803b808e00ee4c9803b8076035e4c580d7933a035e3ee80d7883e035e11a80d79586035e65380d79332035e2f280d7929a)))) (q (q (ReplayFast.packedGroup 6 0x1e6334807980c201e666180798f9601e626b8079861e01e65558079970601e668a80798f3a01e60e38079964201e65b08079813601e613e807986f601e66a480798eb601e655f80799536081201fc99d007f094c01fcd49007f27fc01fc257007f0c6401fc995007f004401fc015007f264401fc2b3007f10ac01fc999007f149c01fcd89007f065401fc353007f137401fcd0d007f00ec01fc5ab007f264c01fc89b007f333401fc14b007f25fc01fc1d9007f07ac01fc1e9007f07bc01fc0d7007f366c01fc1f1007f36f401fc2a1007f30c401fca8b007f1d2c01fc3df007f154401fc155007f2fc401fc43d007f100401fc15b007f05a401fcbed007f341401fc2a7007f033c01fcbc9007f0c0401fc209007f09e401fcc13007f2fdc01fc795007f2f2c01fc669007f135c01fc30f007f03dc01fcd21007f1e2401fc2dd007f082c01fc1a7007f2dc401fc303007f1bbc01fc5f7007f0a9401fc7f5007f0dfc01fc641007f042c01fc1a1007f222c01fc1f3007f234401fc561007f04f401fc2370ae500464ce8011802a00464c88011830a00460c38011883e00464538011802a00464c88011933a00460a58011830e00460c28011958600464cc8011807e00464a680118b5600460f88011807600462ee8011932600466188011854200465f680118412004640e80119796004660180118c3200461238011870a004617b8011999a004665c8011962e00465d38011802201e60f48079966a01e606a8079861601e60388079863201e633f807983de01e641a8079913601e62f280798a4e01e66c48079883e01e606b80799b3601e66de807987be01e66538079846a01e60b38079836e01e63c58079843601e61e78079995e01e6119807980f201f605c807d908a01f62fb807d8bc201f608e807d96e201f614b807d81f201f603e807f828e01fe4328d48807f265401fc353007f0acc01fc993007f005401fcc31007f267401fc1f1007f0a8401fc991007f2fb401fc209007f207401fcbcb007f300c01fc619007f091c01fc385007f0bdc01fcccd007f32e401fcb17007f2e9c01fc011007f07a401fcb35007f035401fc30b007f01c401fc1b3007f076401fc1eb007f07bc01fc319007f052c01fc187007f061401fcac3007f266401fc527007f362401fc41f007f035c01fcd9b007f16ac01fcdbd007f00ec01fc3df007f0f8401fc155007f100401fc167007f0fdc01fcd05007f0a9c01fc78b007f033c01fc35b007f0cfc01fcca9007f352401fc061007f051c01fc51f007f069c01fc16b031100464c98011802a00464c88011933a0046008803f999a00fe618803f83e200fe150803f97da00fe104803f903a00fe5e5803f997200fe58b803f807600fe601803f8c3200fe123803f870a00fe17b803f829600fe0c3803f830a00fe561803f933200fe18c803f974e00fe20f803f8cfe00fe06b803f9b7a00fe01f807f927201fe590807f829201fe185807f80e201fe653807f933201fe4c8807f8b5601fe3d3807f817201fe2fb807f8bba01fe422807f929a01fe4bd807f913601fe2f2807f8a4e01fe6c4807f9b3601fe2f0807f823a01fe2c0807f852e01fe25e807f921601fe486807f80fe040e4c881038b56040e04d8103970e040e4328103838a040e2d281038e5a21fa03fcd4900ff051c03fc7e700ff1e2403fcb7100ff190403fc93700ff200403fc82908dd00fe4c9803f802a00fe4c8803f933a00fe2d5803f802200fe3d3803f8f4a00fe65c803f986200fe0f8803f854200fe5f6803f841200fe40e803f979600fe601803f8c3200fe123803f870a00fe17b803f999a00fe0a5803f830e00fe0c2803f958600fe4cc803f8bca00fe18c803f8a4e00fe6c4803f974e00fe20f803f8cfe00fe06b803f9b3600fe6de803f807600fe4ca803f9a1a00fe26e803f856600fe1a9803f89ae00fe088803f916600fe422803f87be00fe653803f87c200fe0aa803f807e01fe4e1807f8a3201fe200807f881a01fe1fb807f8e9201fe222807f836e01fe10d807f80fe040e081811584de045604d8115811a04566a48115966a045606a811586160456187811581ee0456690811585ea04563fa811584260b8a088c01502232674088c9910223052c088c18702230614088c41f0223329c088c015022330c4088c99d022307c4088c2a102232644088cbed02230824088c81d02232f2c088cc0302231864088c24702230e14088c2f702233434088c4d702232654088c35302230acc088c4dd022332e4088c03b022316ac088c9930223226c088cccd0223052c088c18702230614088cac302232664088c5e502230c64088c52702233624088cba70223107c088c67f0223035c088cd9b022336f4088c3df02230f84088c23502230554088c40102231034088c3f7022327f4088c03f02231d24088c445022306dc088c6970223086c088c07f022309bc088c2330223040c088c09b02230234088c56102233524088cb3502230354088c30b02230c3c088c0f702233484088c51f02230bd4088c15d02230b8c088c74f15f1040e4ca81038566040e4c881039152040e19081c480ff265403fc2b300ff264403fc53100ff2f5c03fc8a9064100fe4ce803f932200fe0c3803f830a00fe20f803f829600fe1f0803f87ee00fe1ef803f881a00fe200803f932a) (q (ReplayFast.packedGroup 6 0x2c7c072c0e5130d045607382828223265c088c54f02ad041e4c58107974e041e3238106821f03ac68a410d927604362fc8482821724ec4d2410382a2139207cc2c91419036615d80d9857a283206bc2af08c903566c882c4819f0ad4067c7c9019f149c6ce40b9878e2a8203fca9b00ff326403fc32300ff2eec3ac407d8bf201f649d807d898e01f63a2848280f31dbc144407181e2262201fcc3b00e100ee0a189068067338c019cce500671f8c019c7df00670ac414b401f8c32099a00ac7e7026500464c58011802a00464ce801193220046008801f8496229a008c319002300fc008c01500232644008c99d0023007c008ccb1002332e4008c37500232664008c5ab002307c4008c03b00231774008cccd0023264c008c14b00230044019c97f006707a4019cb350067035c019cd9b006736f4019c2a1006730c4019ca8b00670f7c019c15b00670584019c1690067059c019cba700672f24019c30100671e2c019cc0500672394019cbbf00672074019c0a3006719a4019c2f700672c5c019c071006700cc03cc2c100f30acc03cc3cf00f3352403ccd0b00f307ec03cc6bf00f30c3c03ccb2b017100ce6668033863200ce00a8033932200ce4ce8033803e00ce6588033997200ce618803383e200ce0a58033802200ce4bf803387be00ce0ad8033979200ce150803382d200ce180803383d200ce59a8033974e00ce6028033977e00ce3348033998200ce66b803386ea00ce4728033903a00ce051803385ee00ce58b803380e200ce0f5803380f200ce0ec803387c200ce1fb8033863a00ce4cc80338a4e00ce6c4803381ae00ce6cd80339b7a00ce3a58033889e00ce635803386b200ce153803389e600ce06c80338f3a00ce019807d802a01f64c8807d933a01f6008807d8e9601f6227807d863201f601f807d803e01f6658807d997201f61ba807d83e201f6150807d829601f64bf807d87be01f60ad807d979201f60b4807d860201f6472807d903a01f60f4807d966a01f65d3807d980a01f65df807d814601f617b807d87c201f61fb807d933201f64a6807d8bca01f6653807d836e01f6293807d9b1201f601d807d8b5601f64c9807d913601f6666807d83b201f60f5807d81ae01f66cd807d9b7a01f6618807d901601f6401807d8ff201f6577807d838e01f604d807d9a9201f6067807d8f121902019cd0b00673454019cb6100670dec019c7b10067089c019c3250067085c019c5cb006736d4019cb2d00672afc019cd490067026c1ad401f807e007e01d801f802a007e4c8801f933a007e2d5801f9326007e44d801f8296007e008801f92fe007e0ec801f83d6007e06b801f9b36007e0f8801f9b7a007e18c801f8542007e618801f84ae007e12c801f84a6007e4ff801f9a92007e00f80338a7600ce1598033879e00ce62780339a1600ce0fd8033996600ce5908033951600ce5f88033880200ce0b0803384ba00ce35f803391ca00ce13c8033903a00ce5f68033979600ce5fb803385ee00ce334803389ae00ce1878033817200ce4cc80339b1600ce2e48033870600ce59c80339b5a00ce07b80339a4200ce28f803392b601f200fc99d003f094c00fcd49003f27fc00fc03f003f333400fc993003f005400fc991003f052c00fc011003f25fc00fc1e9003f2cd400fc1d9003f07ac00fc0d7003f366c00fc5ab003f07c400fc619003f300c00fcdbd003f0c6400fc2a1003f00ec00fcc31003f2a2c00fc74b003f0f7c00fcbf1003f11a400fc401003f056c00fc169003f2f2400fc301003f239400fc279003f207400fcbcb003f0bdc00fc07f003f348400fc01f00673484019c74b0067113c019ca8b0067094c019cd49006730c4019c52700670354019ca8b0067094c019cd4900671864019cc03006730c4019c5c900672754019cbed006724e4019ca0500672ce4019c10d0067342c019cbf700672c84019c4d7006719a4019c5d500672e9c019c30f006705dc019c27d006503566c480d59972035606780d5887a03565f680d59a1603565fb80d589ae035633480d5828e035618780d580320356238832e803f266400fcd8b003f172400fc9d5003f2fb400fcb39003f342c00fcbf7003f135c00fc669003f1e6c00fc30f003f2a9400fc907003f2afc00fc01f01ab2a6c06acd2901ab2e9c06ac0d51a2902e64c980b9913602e666680b983d202e629380b989f202e605c80f9872603e64e180f9898603e60d380f99b1203e623180f98b4a03e669080f9997203e608780f981ee03e625a814681ab301423d40cf962e033e15380cf98ca033e0a380cf8cd2033e5f68bf680ff226c03fc7e700ff147c03ec13300fb082c03ec2dd123500ce3ce80339a2a00ce3ad803396c200ca03cc99d00f30fbc1f1403f807e01e618c8079932a01e60088079802a01e64c88079933a01e61598079885601e64cc80798a4e01e66c48079832a01e626e80799a1a01e66668079829601e64bf807983d201e659a807983b201e60f5807983e201e630c8079980601e61508079986201e6545807987be01e665380798aa201e60aa8079887a01e6200807982b601e60b48079974e01e60db807997da01e61538079819e01e65ea8079979201e61808079980a01e610d8079841201e65de807984f201e6609807997ee01e618d80798bd201e63ca80799796) (ReplayFast.packedGroup 6 0x8144ce401d930e00764cf801d933a007600d801d97fe00764c5801d963a00760e8801d9336007630a801d8e720076390801d83ba0076204801d880a00764c6801d81320076105801d84b200760a9801d87c2007650d801d89620076536801d80860076327801d8be6007600e808f950608d200ec987003b262c00ec721003b185400ec99d003b267c00ec01b003b074400ec99b003b077400ec405003b263400ecbff003b026400ec20b003b054c00eccb9003b1ce400ec409003b2bec00ec02f003b003c00ec00d003b2b0c00ec999003b07f400ecd89003b2c7c00ec76f003b01e400ec8e5003b191c00ecbb9003b2e9c00ec3d3003b2efc00ec609003b08c400ec125003b028c00ec385003b0bdc00ec679003b333400ecdbd003b367400ec2b3003b07dc00ecd49003b023c00ec1eb003b00fc00ec01d028d08d659582348417262c105c01b0417267c105c99d04172ffc105c99b04172634105c099040b1164102c2b3040b29c438041dd933e07764ce81dd803607765ff81dd931607764cd81dd87be07764c681dd813207760dd841483a3267c0e8c01b03a326740e8cbff03a3266c0e8c98703a3101c0e8c98d03a30f7c0e8c14b03a30854628416785a2292a00ec987003b228c00ec01d02cf0a5c0b3c06114f505363f38350822308144c3401b803604464c98111932a04464cd8111930e04460658111933203de49c898a80a7061c029c18500a503ae4c380eb931a03ae39480eb90fa03ae28380eb8a7603ae3f780eb8fe203ae16a80eb9a1203ae33f820a80a70774029c0530c09006e4ca801b803603ae4c880eb933e03ae07b80eb8c1a03ae0a680eb931603ae32380eb9a1603ae61880eb963e03ae3b780eb80f203ae47280eb97da03ae60980eb979603ae17080eb933603ae01980eb933203ae06580eb85ee03ae26b80eb999a03ae1e380eb9b1603ae5fb80eb931a03ae30c80eb977203ae4ce80eb9b7a03ae6ce80eb804203ae05880eb9a9203ae5d380eb87a603ae28480eb824203ae18780eb8f3a03ae55280eb8f6203ae11380eb864a03ae10b80eb8b9603ae6da80eb965a03ae55f80eb96c203ae68a80eb81d604462f48111820e04466018111890e04460be811182a204460a983d081632674058c253016103de07b8111803604464c88111933e04464cd8111806604464cc8111933a044612980b081ef352407bc14d01ef262c07bc64701ef342c07bc01b01ef30c407bcb1f01ef1dbc07bc07901ef239407bcbed01ef304c07bcbcb01ef0b8407bc99b01ef00cc07bc99901ef032c07bc2f701ef135c07bcccd01ef0f1c07bcd8b01ef2fdc07bcbb901ef36f407bcd9d01ef2e9c07bc3d301ef142407bc12101ef32e40b340b1849e02c656080b185ce2992019c98700672654019c9391315006e58f801b8ede006e0a6801b80f2006e472801b8462006e5dc801b9336006e4cf801b933a006e6de801b9a16006e4ca801b9b3a006e4c3801b8e72006e4c6801b97da006e283801b8cf2006e38f801b97ee006e609801b848e006e12e801b9332006e6c5801b878e006e065801b87e6006e666801b9316006e5d3801b860e006e323801b87a6006e284801b8162006e1c2801b85ee006e26b801b803600ce4c680338cf200ce123803384ba00ce4cc8033933a00ce1f9803384a600ce1f080338376074200dc9970037352400dc87d0037153c00dc45f003715f400dc871003732e400dc1430037259400dc96700372c5c00dc0f70037263400dc5070037006c019c431006503de60080f781ee044669081118222097e3f3825f84ae097e5ed825f87c2097e0dd8a8a84bb261c12ec98d04bb1c7c12ec99504bb141c12ec5cf1315091e4c682478cf2091e39c8247933e091e4c382479316091e2858aca83a329944cd414d930e05364ce814d933605364cf814d887205360a5814d932205364ca814d84ba05362a3814d93160536390814d829a07460e8824788b2091e1e782478e92091e4c682479272091e22282478a0e091e4cc82478aa6091e41b8247848e097e595811084bb267412ec99b04bb10e412ec14b04bb264412ec0091319096e4ca825b929a096e3f78a128417292c105c7d5041717641114033931a00ce019820b8416096e2e085ac821303f40844247932e091e1608247849e184211dcaeb04772cac1d8423588ea077a109c9950427141c109c29104272e04217420f84460812105c4710417006c105c7df041716b4105c8d10417125c3934205895a22b2079cdad01e736bc079c97101e507c6283852e807f333401f41eb8a02280201ec03d13110766119818283ab34840eac4dd120d071e58f81c7930e071e4c481c7966a071e2d98600836704f45cd41a78a86069e4d086d08283050452241a58a2e069636b86ca82b3256c0acc5f902b31ce40ac41a197da304a0cccd21033313744bb4197817236220c4c75b19f505de26e8b6082d713743ce416989f21e420b3c14702cf11c40b3cd0b02cf26540b3cd2102cf051c0b3c2630675051612f814482c326540b0c1d502c30bc40aec3411769029613880a5871e029668580a589ba0bb201ec0a50079056e1048230828b05440a2c15304c904f608385e8826704a4099c1510267097c099c35f026721b4099c48102671b3455940f981f22b0208ec0a90701041e5dc810681cb))) (q (ReplayFast.packedGroup 6 0x2be05782af840a0abe6cd82af801a0abe4c382af9a960abe29382af92720abe68682af861e0abe0ea82af95820abe6c480328543262c150c2890537265414dc9870537265c14dc939053720dc4cc428993220a265e28289932e0a264ce828984a60a26144829b93320a6e4c5829b85360a8625582a185020a860568cd08537003414dc9890537264c03e4289930e0a264c5828985120a6e4d6829b932a24e2144c00d05132644144cbc505132624144c98b0513264c03e412189d604820f5cd2103d713740f5c28903d718940f5407f9a1601fa084c7b90213042432a4299932a0a66415870c83831ee44d740a1932202860c380a18142070214ac18502890a464c98291912613c201ec1e300790a3e36b828f91a20a3e3bf818285133334144c1dd051332e44b9428394ea341a070c2d701c10a0616386cc82832a2c0a0c4450283066c0a0ca4b0283050437c427d930e09f62a18a9683a3074413ec9d303f109e60598a8a84e30ce40f9426b930e09ae4ca826b90fa09ae283826b8fe209ae37c826b833609aa136c98704db1ca4136c5df04db18b4136c9d903e509ae4c3826b8e5209ae283826b8cfa09ae135826d8bbe09b636a86a884d7261c135c87d04d71524135c479051d09062228241883609061d3839c81670614059c187049901fe120807f816601fa087cccd021d099e4c3826790fa099e17483348483342c120c99504832a6c120cb4b00ff333403fc07f1325082e2d8820b943e0a6a099c7c9026708c4099c241068904a64b58129848e04a61058129864a04a61cb81299b6204a6169812981e62c6201fc0e7007d014e26e81d0801b0034029c053025326b4094c00d02532674094c99b025304a4099c0530267265c099c13304cf2654133c98b04cf24e44c3413382662662019cabf00670e84019c7b10067089c019c033064901ce1188073848201ca094c053025304a44cb425d864a093e54d81cb842e059e4b582468253266c094ca6502532634094c67f049d014e0068053933a014e4cd8053933e014e0b380538496014e02981298cb60812029c99b00a7267c029c45900a70034029c99d00a7059c029c98b00a7261c029c99500a721f4029c05302532654094c987025324e44c540539332014e4c680538252014e283805382a2014e1bc805381d6014e02983d082cf261c0b3c99102cf2c0c0b3cc51131903e64c680f98a0203e608b80f98cfe059a019cb2d006708c410b400d8396003607c800d932e0036019800d933600364cf800d933a00364c9800d801a09764c4825d930e0976538825d88b2097620a825d8326097604e825d840a097633f825d830e09764cc825d888a097612c825d91560976358825d881209764c5825d8e8a0976263825d84ba2a120e5c00d039726240e5c0f90397265c0e5c987039726440e5c73b039726340e5c67903971c7c0e5cb030395097e159839a81f300cc07cc99b01f3267c07cc99d01f3264c07cc00d01f3262407cc98701f3094c07cc34101f30adc07cc74501f3131c07cca7101f3116407cc41501f31c4c07cc19301f303e412fc67f04bf111412fc98d04bf266412fc24f04bf187c12fc2e704bf123412fc49504bf262c12ec48304bb1acc2c540f9933603e64ce80f9931603e64c380f9801a03e64c480f984a603e645580f9932203e639d80f98a8203e639080f98c2a03e618685a08067266c019c99f00672674019c99300670034019c9890067261c019c99500670974019c9970067226c019c543006721f4019c25f006700cc07cc99901f303e4133c18704cf0614133cac304cf107c133ca0d04cb0b1c65d40f983b603e61df80f98a6e03e636780f884bf261c12fc25d04bf265c12fc99104bf263412fcb0318a109764cd825d933e0976532825d931a097633f825d849e0976058825d80662662127c00d049f2624127c987049f2644127cb0311b508966db8224848f36dc63742419b6a0892101cdb5040508c66da8c6e844f36f4113420b9b7a176a0fecc65050107e63cc828083ef135c14041eb98ca1e6a0eec7990f3507463cc879c82d72efc30441618cbe244a0aec65f1a2d05662798d16826b04d44c5412b8dc604ae159812a82ab19e40ac414782c2265a0a2c241133d011e023899e822f07ac4c64103828a265a051c15d132d023e081899c80ab045c4c6403f989e265a009c01303f100760aa899e80370e1417b400f9796003e17082f6801b267c006c01b001b2674006cbff001b266c006c00d001f264c007c24b001f262c007c98d001f0264007c65b040900364cf800d803600364ce800d933600366de800d9b3a003658f800d8ede00364c3800d83a200365dc800d80f20036472800d846200364c5800d8c8e003600e800d93220036618800d824a0036601800d862600365e5800d870a00364c6800d8e5200360ca800d811e0036006800f801e00fe12c803f82a600fe017803f88da00fe561803f994e00fe666803f85ee00fe5d3803f933200fe6c4803f88ee00fe1e9803f895e00fe5df803f83fa00fe334803f807e015620a80558cfe0156451805597da0156686805580aa028e18780a39a2a028e0b580a382ee028e1bd80a38f62028e11380a3864a028e10b80a38b96028e6da80a3965a028e55f80a383ee3522047c01b011f0074047c991011f266c047c99f011f) (q (ReplayFast.packedGroup 6 0x1164056cd9b015b02b407ec17901fb261c07ec98d01fb1ca407ec11701fb267407ec00d01fb0a6c07ec69501fb13ec07ec77f01fb29ec07ec98301fb03f40f94179932605e62cb8179837a05e6643817985ce05e60bc81939282064e65381939a92064e0c9819d918a06766c4819d820e03d20c9c5e50327261c0c9c7290327067439140ad81ca02b608f80ad884e02b622c80ad88d202b64ce80ad931602b64c680ad814602b604c80ad830a02b60c380ad883e02b64c380ad8e5202b633f80ad822e02b649c80ad932a02b615980ad8bca02b600680ad8bf202b652580ad80c202b627d80ad85be02b617980ad902a02b619f80ad85ce02b60fa80ad928202b642280ad8e4602b6056819387e60a2207ac03301eb28b407a411f930e047e4c5811f9272047e4ca811f8566047e08f8193888a1d2208fc987023f263408fc98b023f1ca408fc0e5023f19fc08fc117023f24e408fc995023f179408fc0a3023f026408fc00d023f292c08fc4fb023f047c0c9c19304932114124c1bd1231064e0518193931a064e4c58193930e064e49c8193932a064e07281938e52064e33f8193822e064e2f281939496064e27d8193823e064e0c98249931609264c682498146092604c8249930e092649c8249932a09260728249933a09260c28249830e092620f82498e52092633f8249822e09262f28249801a09260de824985ce092665382498d2e0926418819d895e11da08fc99d023f026408fc185023f061c08fc41f023f003408fc987023f264c08fcb1d023f211408fc429023f064c08fc001023f0b9c08fc5e5023f261c08fc729023f267408fc00d023f329c08fc697023f067408fc831023f260c07ec4af01fb169c14440e58aa2039614a80e588b2039623480e5931603964c380e5927203964ca80e5856603964c680e58bca039605180e58132039639480e5933a039600680e59496039603080e589f6039614d80e59326039612580e58856039605680e59162039642280e5837a039646580e593da039634580e5994e03963d580e598be2832056cd89015b262c056c98d015b028c056c099015b1164056c469015b261c056c729015b1794056ca4b015b13ec056c29b015b264c056c939015b3434056cd21015b2654056c4dd015b1864056cb1f015b1dbc056cbed015b0824056c079015b304c056c277015b300c056c8c9015b1cc4056c15b015b0e14056c597015b321c056c625015b333c056cd9b015b0034056c527015b2674056c0ad01cb035c072cd4901cb00cc072c90701cb3004072ccb9162d02b64c580ad931a02b605180ad813202b622c80ad88d202b64c380ad8e5202b62f280ad949602b627d80ad853602b64c980ad933a02b612580ad9b3602b613b80ad927202b64ca80ad801a02b62fc80ad81ca02b66a480ad849202b605680fd837a03f650680fd823e03f64a080fd921e03f607e809e8537003414dc98705372c7414dc6950537211414dc78508510a564c58295930e0a5649c8295899e2652144c987051332843744277931609de4c38277927209de4ca8277931a09de13b80a281cb1894072c98d01cb261c072cd8901cb24e4072c99501cb1374072cd0d01cb0034072c52701cb191c072cb1f01cb1dbc072cbed01cb0824072c07901cb304c072cbb901cb056c072cd2101cb2624072c0e5051301f4144c4eb0513152c144cccf05130e14144c7950513321c144c0330513241c144cc01051332e458b4277813209de1598a3282f705f40bdc45d02f71d2c0bdc17b04ef0b2413bc2c704ef352413bca0d04ef00cc13bc4ef1b3503f600680fd922203f64c380fd931203f62a180fd8e8a03f63f980fd8a6a03f60f980fd93f603f625d80fd913a03f62e880fd81fa09de335827790f214ca057c993015f1774057c4850831028e4c680a3814602be0578277932209de4c382778e3e09de4cb8277933a09de1298277858209de1af827797ba09de5818c14815f265c057c99d015f26b4057c4ab015f094c057c2c1015f2654057c987015f02b4057c98b015f24e4057c999015f1b3466840a384ee028e05180af80122632051cc3101472c7c051c76f0147265c051c2c101472674051c991014718ec051cb3501470cc4051c8e501472fb4051cc1301472f2c051c00f01472634051c2770147052c051c98b01473334051c253014728cc051c29b0147300c051c0a3015f0ef4057c619015f2324057ca07015f30ec057c1eb015f02bc144c9990513139c144c29505130bfc3e94197832e362a115c8e7045502fe05f88e684ef262c13bc98704ef263413bc72904ef09dc144c99705130b04144c2a105132f7c144c61505130a2460a42a193160a864c982a1801a0a864c882a1978a0a864c4807c8513264c144c00d05132f14144c7050513262420c427784ee0a264c68289930e0a2638f8289932e0a26160828997be0a2633c828996060a2634282898e2a0a265e28b3084ef265c13bc99104ef0a2413bc90504ef262c13bc99d04ef264413bc28904ef052c13bcb1f04ef1dbc13bcbc504ef2cd413bc33104ef239413bcc3104ef265c13bc2c104ef333413bc2a104ef263413bcbed04ef304c13bc00f04ef2f2c13bca3304ef300c13bc61904ef232413bca0704ef30ec13bc1eb04ef02bc13bc837133102be4ce80af932e02be12980af84ee) (ReplayFast.packedGroup 6 0x3c08fcc87023f047c095c98d02570004095c00902572644095c37d0159047e601811f9192047e503811f861e047e0ea811f8872047e6cd8032822f267408bc001022f263408bc009022f264408bc117023f092c4534117931a045e00081178012045e6188117963e045e3b7811797da045e1048117974e045e0a4811785c2045e60981179796045e59a8117930e045e4c481178b66045e0df81178c32045e503811789d2045e6908117815a045e26e81179332045e4c581179272045e6868117990e045e4ce81179322045e0a58117801a045e29381179b12045e187811783aa045e1bd81178872045e6cd81178f62045e08b811f9806047e0e3811f8bd2047e087811f8332047e596811f8462047e101811f842e0c9208bc98d022f000408bc009022f264408bc37d015b262c056c999015b261c056c995127100be483803280032634000c98b0003028c000c99d00030264000c0ad00032664000c3f300030004017c187005f0614017c41f005f000c017c445005f047c017c469005f283c017c459005f0394017c195005f0864017cb25005f2bcc017c12b005f1164017ca0f005f11a4017c99d005f2664017c3f3005f061c017c185005f107c017cca1005f0034017c6df005f19fc017c98d005f261c017c729005f01f4017c5bd005f2624017c0eb005f045c017c741005f0184017c2df005f0c54017c2f3005f00bc657412b932604ae140812b85ce2b0208fc0a3023f262c08fc0ad023f000408fc003023f266408fc445023f267408fc98d023f026408fc187023f061408fc41f023f1d2408fc2c7023f0b9c56041178bf20a3a075c99901d72674075c18701d70614075c41f01d71b7c075c67f01d72b04075c02305cd03964ce80e5933203961f980e5931a039604c80e5830e03960c280e5883e039665080e5801a039636f80e58cfe03962fc80e5930e039639480e5932a039643e80e58a0e039608480e5804603961738ac08047261c011c98d0047141c011c99d00472664011c3f300470034011c5f900470844011c39d00472bfc011c26f00471b5c0ec4003933a000e4cc800387e6000e4c680038132000e0c38003830a000e20f80039942000e36f8003930e000e39480038006008e5078023884e008e01180e5832a039652580e580c2039628380e585be039617980e5902a03961738ac080470034011c5f90047261c011c1170047264c011cb1d01c9000e33f8003931a000e4ce80039332000e1f980038132000e0c38003830a000e20f80039942000e36f800389ce000e00680038bf2000e4c68003930e000e3948003932a000e43e80038a0e000e07580038212210a000c0ad0003262c000c0a300030004001ca0f0007000c011c4450d19000e4ce80039332000e1f9800381fa000e12580039942000e0068003931a000e36f800388b2000e507800388d2000e2fc8003930e000e3948003822e000e0ca8003887e000e10c8003964a000e57980039496000e587800380c2000e28380038a02000e2c6800385be000e18a80038daa000e177800385e6000e0018023853e008e0f980238306008e3bf802380460a4a000c99d000302b4000c9990003262c000c98d0003028c000c0990003000408fc24b023f2b0408fc153023f054408fc3cf0e95000658f80018ede00065f680018412000603c8001982600060ad8001931600063238001930e00060518001933a00060568001933200062168001932a000643e8001931a00062838001883600060758001833600063948001949600062ef800184fa000659b8001977200062e280018baa000627580018a9600061c2800187e6000610e80018bce00061cc80018bb2000613580019a1600066c580018132000600680018c320006690800193260006666800185ee000658e8001965600060ef80018e9600062dd80018002047e164811f8256047e6a4811f941a047e65c811f9862047e560811f940e047e20f811f861e047e4b9811f945e047e0fb811f8092047e1d4811f954a047e151811f9482047e6cd811f9766047e483811f9a52047e55f811f9536047e596811f92d6047e3e4811f844a047e192811f848e085a08bc00d022f263408bc99d022f092c08bc6df022f17e408bc987022f1ca408bc995022f09ac08bc87d022f141c08bc109022f292c08bc5d9022f045c08fc0e7023f26ec08fc19b023f1be408fc17f023f09b408fc223023f254409a4117931a045e4c381178e52045e4ca81178a0e045e52581178bb2045e43e811788b2045e2348117801a045e56981178af2045e0b18117822e047e1078b9481cf261c073c87d01cf1fbc073c20f01cd045e4ca81178fde045e0ba89ba81fb283c07ec0fd022f111434640fd930e03f64c980fd963a03f600680fd927603f650780fd8bf203f621580e5931a03964c380e58e52039600680e5932a039613580e58a0e039652580e58bb2039607380e583be03964dd80e582fe03963c28ad2815b262c056c98d015b028c056c099015b0034056c5f9015b1864056c987015b1ca4056cb1f015b1dbc056cbed015b0824056c079015b304c056c15b015b3484056c99d015b149c056c939015b2654056cd0d015b1374056c277015b300c056c8c9015b1cc4056c385015b0394056c67f015b061c056c185015b045c056c41f015b047c056c469015b))))) (q (q (q (ReplayFast.packedGroup 6 0x2b65b080ad949602b601980ad815a106a072c99501cb262c072c98701cb24e4072c99901cb0034072c99301cb24ec072c00101cb2634072c50701cb1ca4072c87d01cb1e24072c89301cb0704072c7e701cb0194072c0fd083502b61d58d9a8153261c054c9950153000c054c99301530004054c99d015305f4054c0a9015b095c056c259015b2dfc056c151025d02a60be80a9815202b62228a8a815302a4056c999015b2674056c3f3015b3284056c987015b2634056c995015b141c056c98b015b1ca4056c003015b265c056c87d015b0034056c993015b24ec056c001015b1e24056c893015b0704056c7e700c902a64c380a9932a02a64c5893880072634001c9870007262c001c72900072674001c03700072654001c50700070004001c00d0007094c001c0a90007000c056c267015b0d9c056c14d015b256c056c5f9015b24e4056c999015b0fcc056c6df015b0724056c511015b3284056c103015b054c056c151015b0424056c2cf015b0194056c445015b03943464065931a01964c38065931601963948065932a019628380658002019659d806583360196109806584da292a001c00d00070004001c99d0007094c001c9870007262c001c03700072654001c95b000724e4001c99900072b04001c15300070544001c2cf00072f14001c0b100070194001c0e500071114001406581fa16ea01bc987006f000401bc995006f019401bc7e7006f267401bc989006f21f401bc50d006f00dc056ccb1015b266407b4065932e019601b8065920a01964c38065800201964c98782806f267c01bc99d006f039c01bc999006f0fcc01bc0ad006f092c01bc00d006f263401bc001006f262401bcbe3006f261c01bc995006f141c01bc17d006f1b7c01bc03700cb21f4032c7e700cb3284032c98b00cb082c032c72900cb019408ac45d083500de4ce803781ce00de4cc8037801a00de0568037849600de36f8037931a00de0008037931200de5f1803782fa00de1f98037930e00de4ca80378a0e00de4cb8037945200de2888037994200de4c5803782a600de0a88037841600de3948037859e00de6248037806e04561658064806f265c01bc99d006f0fcc01bc24b006f261c01bc34b006f2de401bc037022b08445594065800201964c3806580ca10ba088c98702232624088c5b302232c7c088cb3502230ddc088c00102232ecc088c97302231e0c66740e7932a039e4c380e7931624e206bc2cd00e502b600080ad930e02b64c987828147089c051c1cb06490006000899e814334d4050cd37014315ac050c5a30143181c050c84701432104050c933185901fe0c1839c803f043c00f403f9a1600fe087803f9a5201fa01dcc01007732e458b4009952a002608a81de80032674000c98d00030004004c0090077264401dc14b007702b401dc03b007f07a401fc0a1007f00fc051c18511c100fe000803f931a00fe004803f932200fe01d803f83d200fe4ce803f829600fe050803f815a00fe051803f931600fe4ea803f930e00fe4ce803f829600fe0d3803f931a00fe394803f932a00fe43e803f8a0e00fe22f803f8afa00fe470803f83f600fe07381408077263401dc0010077002401dc991007702b401dc03b007f061c01fc18511c100ee056803b93aa00ee051803b931a00ee000803b801200ee4c8803b931600ee056803b933a00ee2f7803b932600ee1e2803b829600ee006803b81ae00ee6c5803b986200ee58f803b8ede00ee5f6803b841200ee4c3803b931200ee59a803b866200ee609803b979600ee007803b913600ee2a1803b8e5200ee690803b932a00ee685803b90fa00ee283803b884600ee281803b822200ee26d803b807600fe4c3803f932a00fe43e803f933a00fe165803f8d9e2b0201dcc030077186401dc8c90077281c01dc30f007707dc01dc837007710e401dcd49007700fc01dcd9b007719ec01dc5d7007700ec01940d7930e035e49c80d793aa2652056c0ad01af267406bc98d01af000406bc00901af264406bc11f01af035c08bcd49022f261c08bc98b022f266408bc729022f045c095c67f0257228c095cd0d02573484095c4dd025730c4095cb1f02571dbc095cbed02570824095cba702570524095c2e10257304c095cbcb02570c2c095c4e90257321c095c00d0257149c095cd890257052c095c30f02570754095c4390257366c019411f931a047e08b811f8002047e004811f9322047e4ce811f830e047e0c2811f883e047e453811f931a047e000811f8012047e4c8811f822e047e0be811f8c32047e618811f9806047e5d3811f97da047e0e3811f8bd2047e4c3811f9316047e4cc811f8e52047e33f811f9146047e686811f9a42047e056811f89ba047e58f811f8ede047e104811f8292047e170811f9826047e5e5811f8616047e274811f990e047e4ce811f801a047e293811f9b12047e0a5811f861e047e087811f83aa047e0cc811f86f6047e15a811f8872047e6cd811f965a047e118811f8406047e10b8324822f263408bc987022f266408bc99d022f000408bc009022f264408bc117023f052c08fc98b023f02b408fc939023f343408fc619023f035c08fcd49023f30c408fcb1f023f1dbc08fcbed023f082408fcba7023f052408fcc13023f2f2c08fc4dd023f003408fc527023f362408fcd21023f) (q (ReplayFast.packedGroup 6 0x1e64cb807984a6051a032c00300cb08bc0114055990e0156131802e806f038401bc2d700c9008e4ce8023804600de12580378c4a00de0068037933200de29380379b1200de00d80379a1a00de0018037963e00de3b7803797da00de0ad8037841200de4c68037800200de30c8037813a00de08e80379a9200de0548037980600de40e8037914e00de03c8037820e00de464803786ca00de5168037997200de1c2803789d200de1318037862200de02a8037931a00de4cc8037933a00de0118037849600de4c58037806e02b600180ad832a02b64c380ad8e5202b600680ad94ea02b620280ad802e02b616180ad89de02b632d80ad811e02b617380ad876e02b607c80ad85a2149202acd9b00ab2cfc02acccf00a902a600180a982fa0df2014c91100510276000809d931a0276006809d931202765f1809d963e02763b7809d97da0276104809d966a02764c3809d931202762d9809d86620276609809d931a027630c809d801a02764ce809d80460276125809d8c4a02764cc809d8a4e02766c4809d80360276686809d800602760ad809d914e02764c5809d974e02765dc809d80fa02760df809d8c8e0276667809d8e62027665c809d822202761bb809d861e027661d809d870a02762cb809d92e602760bb809d80a605ea01bc987006f1ca401bc99d006f12bc01bc289006f19842d340238152008e1ef80238002008e4c980239332008e59f80238812008e4c58023804600de0008037930e00de4c68037806e0276541809d801a02764ad809d93260276449809d8f1202764cc809d8006027600b809d875a02761d2809d87560276513809d85220276214809d92120276267809d8f4a027619c809d813a20c2054c00301532634054c99d0153262c054c1950153261c054c7290153008c054c00101532a0c054c00d0153256c054c99301531e24054c99901530854054c15301530544054c6e901530edc054c291015324ec054c5f9015303e461f409d8cfe069202ac97300a901960bb806580a600ca02ac05300ab2ecc02ac177006500de0be803786fa000a011c00300472634011c99d00470004011cbff00472624011c00d00472f8c011c003004705f41be401b933e006e4ce801b801a006e01b801b8036008e49d8023949e1b7a00dc9870037267400dc0230037085400dc0030037263400dc98b0037065400dc729003716d400dc1530037054400dc3b7003700dc00dc00d0037000400dc43f0037256c00dc01b00ab24e402ac42b00ab0a0c075401b930e006e4ce801b8046006e10a801b8006006e4c6801b9316006e0ca801b8e52006e2da801b803601560a9805582a201561db8055806e015600680558002015621f805592b601561f98055932601563c4805580aa01964c68065930e019639480658a0e019658785ce80ab2c9402ac01500ab17e402ac09d0305008e4ce8023806e008e00680238002008e001802392b6008e10c802387e6008e00d8023930e008e4c680238a0e008e560802384ae008e12980238496008e12c802384a2008e01180559326015619f80558692015659280558f1201560ab805597e201562f380558ac2015616e8055802a01566658055949601562fc80558482060a01bc999006f262c01bc9871271008e00d8023930e008e4c680238a0e008e0008023933a008e006802384ae008e12980238496008e12c802384a2008e39f80239326008e19f802382ae008e2a680238ac2008e1118023972a008e66582208037267c00dc0030037267400dc9970037094c00dc2b900370adc00dc98b0037006c011c9870047266449c401b828a006e0dc8ac08007267c001c98700072654001c99d0007000c00dc14b0037006c011c68900472664011c9391315006e01b801b8006006e0f4801b933a006e0a5801b930e006e4c6801b932a006e283801b8002006e006801b9326006e3c4801b9316006e394801b9272006e4cc801b87e6006e5f8801b8036008e43e80238fce008e4498023802a008e1e280238dde008e5288023810a008e02a80238cfe008e5c780238da21a7200dcbc5006d000e4ce8003930e000e4c68003932a000e28380038002000e00680039316000e39480038006006e4cb801b90fa006e3f3801b8036008e12580238bf2008e49c80239332008e1f980238dbe008e56080239942008e084802382a6008e0328023888a09e200dc0010037265400dc0030037265c00dc7e70037261c00dc87d0037263400dc98b00371ca400dc99d0037141c00dc00d0037264c00dc789003724ec00dc8930037070400dc95b003724e400dc9990037006c011c67f0047061c011c1850047210c011cac300471114011c15300470b9c011c3cf00470e6c011401b8002006e4ca801b8c1a006e58f801b8ede006e5f6801b82b6006e104801b80f2006e609801b931a006e4c5801b8c8e006e5dc801b974e006e1e9801b89d6006e2a5801b803602a668580a9815202b630c80ad980602b608380ad945a02b618780ad82e602b64c380ad8a0e02b639480ad800602b64cb80ad90fa02b600680ad932602b649d80ad8f1202b644980ad838202b600a80ad89b602b654180ad927202b66c580ad97c602b659b80ad8fce02b66a480ad81ca02b630a80ad842a02b646580ad986202b61ef80ad853202b61ae80ad83e602b608780ad8bbe) (ReplayFast.packedGroup 6 0xbe55f802f83fa00be1d0802f933e00be519802f858e00be164802f941a00be0be802f951600be4ca802f958600be093802f945e00be520802f872600be6c5802e8267266c099cd9d02670f1c099c99f02672b0c099c033026704c4099ca2f02670e4c6c540ad84a2099204ecd21013b342c04ecbed013b003404ecbb9013b1fec04ecc31013b2e9c04ec239013b160c04ecc13013b003c04ecbcb013b333404eccb9013b300c04ec619013b000c04ec1f7013b267c04ecd49013b0274056ccb9015b3334056c619015b30c4056cbed015b0034056cba7015b08e4056c583015b300c056c8c9015b281c056c973015b3484056cd0b015b2ee4056c7fb015b304c056c00f015b2f2c056cb17015b000c056c1f7015b191c056c993015b267c056cd49015b01f4056c989015b2cdc056cc05015b2ef4056c01f015b17a4056cd29015b00fc056c2a9015b2afc056c3a1015b01cc056cd9b015b04cc056c3c7015b0234056c3f3015b267c056c3e1015b0f7c056c259015b0944056c33f015b2a2c056c04d015b25fc056c437015b10ec056c1ed015b0a9c056cb9b015b14a4056cb39015902764cd809d9b3a0276010809d826602761e3809d986202765f6809d974e027611c809d8b060276464809d940e02764b9809d977202763fd809d98260276323809d87e60276685809d932a0276690809d933e02761f0809d87be027612c809d84a20276201809d87fa027619f809d95160276026809d886e027621d809d863a0276153809d920e027604e8135976604d655f81359b1604d66948135874204d649c8135815a04d659081b28267054c099c15102670f44099c3cf0267061c099c19105cd01ce6858073932a01ce00c8073979e01ce0cb813280bf267c02fc2b300bf2b0402fc15300e500b6173802c808b2654022c99f008b10fc022c219008b0fcc022c353008b054c022c151008b0edc022c4fd008b011402fc43300bf0b9402fccaf00bf017c09ac46916c9012e62a899e8073262401cc36d0073267c01cc2810073092c01cc3f30073144401cca2900730b9c01cca0d00730ffc01cc40b00730a1c01cc28d00732a2c01cc43b183500ae125802b933e00ae21f802b843200ae1f9802b819600ae288802b945200ae4cd802b82a600ae0a8802b881200ae2fc802b92b600ae1db802b9a2200ae215802b901a00ae116802b836200ae142802b813e00ae01580398096079a009c039002504ae49c8b20823f267c08fc459023f111408fc41b023f04fc08fc2c7067d0476438898a822f1f1c43441159a6a045669b811582860456420811582be30a2088cd0b0223098c088c9730223342c088c9950223241c088c26102230cdc0a141099b5a04266d7810989b6042648f808282072624081c89b188103f6220816881ef266c07bcd9b01ef149c01940bb986202ea075c1f301d7234412240e7933e039e4ce80e78e96039e54580e78592039e16380e78716039e506851081cb2674072c40501cb061c072c18501cb349c072c2150c6903660c380d9830a03660dd8d268177006c50340b5931202d64e580b5966e02d6618832681072f8c041c9890107256c041c5f90107020c05ac0b50177069405dc5170177055405dc67f01772c3c05dcac5017703644bf400b801602ee3c680bb84d202ee26e80bb999e02ee3ca80bb990e02ee01980bb920e02ee60080bb962e02ee39880bb97da2322056cd21015b2a6c056c2cd015b089c056c325015b085c056c231015b2f3c056c0d5015b366c056c75f015b062c63140a98e8a263a02ccd5102c100f64c4803d807a0166046805983c601663d48059845201662308059927a016605d805880e72604688402f9a4200be00c802f976600be6cd802f9a5200be1e3802e80ab23bc02a402f953600be15a802f862e01ca00ccd21003324ac00cc1f90033348400cc0a9003334a400ccbb300330064017c471005f07fc017c3d9005d02a655280a99a4202a613080a9957e02a601980a9965a02a66d680a99b5e02a63e480a9923e02a61ed80a9844e02a652080a9849e0c9204ec99f013b0cfc04ec00b013b1e3404ecc31013b004404ec04d013b2f2c04eca07013b0a9c04ec8ef013b2c5c04ec97300ff077403fc3c3005d01e6590813c80cb3484032c4dd1761008e0a9802382a213b200dc26900372ee400dc98b00372e9c00dc647003730145d6401184720046180801197da2322006c011133d000e5d380038472000e1878003940e000e19688c88003267c000c00300032634000c001001b2674006c00d0037261c00dc02300370fcc00dc43f0037086400dc95b0037006c032c24b00cb17e4032c05100cb23f4032c51100cb3284032c98b00cb054c032c15100cb1ca4032c19500cb0edc032c5b500cb2c3c032cd1100cb0c7c032c22d00cb0694032c09f00fd006e4ce801b8046006e001801b8036019612c806584a2019619f89d48037000400dc9870037263400dc01b00cb2a0c032c00300cb008c032c99d00cb0034032c43f00cb256c032c99300cb0a44032c98b00cb0654032c72900cb24ec032c5f900cb019403cc78900f3086403cc3f300f3328403ccac100f30fa403cc5b500f3054c03cc15100f30edc03ccb0f00f310cc03cc1a500f30eac03cc18100fd006e4ce801b8046006e001801b887e006e00d80798002))) (q (ReplayFast.packedGroup 6 0x32c01cc99b0073366c01ccbed0073232401cca070073098c01cc311007307dc01cc02f0073333c01cc97300732ecc01cc019007334a401ccd8b00730aa401cc93900732afc01cc3a100732c8401cc0730073041c01cc0bd193100be065802f933600be20c80388023267c008c0030023092c008cba700232654008c4ef00230f7c008cac10023329c008c99b00231024008c99900233624008c94d00231794008c1b7002306bc008c21b00231dac008c5b700230044017c99f005f092c017c4ef005f266c017c00d005f2654017c28d005f1e2c017c33f005f25fc017c1ef005f2534017c029005f0434017c4bf005f1314017c1f3005f2e544bd4011999e004665c801186ea004631280118f2a00464cf80118496004627780119336004629380119b3600460068011847200462c180118c8e00464ca80119a4200466a48011932e00465dc80118c3200462f6801180520046008802f807a00be3a2802f8bba00be241802f919600be2608c668023239c008cd0b002330c4008cc0300230c4c008cbcb00232c5c008cc01002307dc008c03300230444008c011140d000e4c58003801a000e3238003999a000e65c80039862000e4cf8003805e000e15980039466000e5dc800397da000e3fd8003903a000e5e58003962e000e1ba800385ee000e30c80039806000e4c980039a92000e5d380038472000e2c180039192000e503800392e6000e0f58003800601960a98065840a01964cd806580fa019649d80658bf2019659b8065980a01965de806580b201960ea806580d201960458998800732e4001c3750007267c001c2b3000728cc001c00d00072ee4001cbed00071fec001c81d00072f2c001c2f700073334001cb1700071864001cc0300072e9c001c2390007160c001c8c90007281c001c1eb000725cc001c01d0007264c001cd4900070f7c001c03f00072664001cd8900072a94001c00300cb2fb4032c35300cb32e4032c99f00cb3524032c00d00cb24e4032cb2100cb041c032c05900cb0754032c0f700cb097c032c20500cb0ff4032c40300cb0b64032c2db00cb025c032c25900cb00c4032c0c300cb0304032c27500cb019c4a740039a1a000e001806583aa019655f806581ee0196102806587fa01962018065812e01963c5806580860196032809d933e027622c809d80fa0276086809d875a02764c4809d9a3a02760e680aa80cb3674032c03300cb2cb4032cdad00cb36bc032c97100cb1f24032c3d700cb089c032c2a300cb0194192408b9b1203da034c99f00d32624034c02300d30944034c2b300d32054034c23300d30234034c35300d30fcc034c4e700d32754034ccf700d30bfc034c1b100d301a404540659766019610b806580ca059a01fc99f007f275401fcc37158100be4c5802f801a00be01f802f933e00be0be802f946600be164802f858e00be506802f92fe00be0f1802f932600be4c4802f898e00be0f7802f805e02764cc809d932a02764a6809d87be0276204809d890602764cf809d82fa02764bf809d83c602764c4809d80fa027635a809d8d760276010809d926a138201fcd21007f00bc01fc09d007f367401fc99b007f300c01fcd89007f266401fccb9007f0dd401fc99f007f30c401fcd49007f003401fc021007f2e9c01fc239007f160c01fc8e7007f0c4c01fcbcb007f0bdc01fc10b007f2e9c01fc239007f160c01fc619007f265401fc94d007f342c01fcccd007f264c01fcc31007f267c01fcbb9007f19fc01fc30b007f2fb401fc939007f25ec01fc30f007f2c8401fc1f7007f0f4c01fc107007f2a9401fc01f007f17a401fcd29007f00fc094c2a902532afc094c03302532cb4094ca3b02531f24094c3230251042e1df810b8a6e042e164810b941a042a099c9990267264c099c67f02671c94099c97b026707cc099c76b026716bc099c68f0267068c099c92502672484099c4cb0925042e666810b86ea042e17b810b801a042e5d3810b8472042e2c1810b8c32042e685810b932a042e4c9810b9a42042e618810b9a92042e5dc810b87be042e201810b87fa042e0e1810b809a042e0e7810b863a042e5f6810b9272042e643810b9192042e001810b9642042e552810b940e042e483810b820e042e55f810b8bd2042e596810b807e042e3e48128813b362404ecd49013b32e404ec00d013b266404ec029013b186404ecc03013b264c04ec07d013b2cdc04ec0bb013b333404ecc31013b2ee404ec0bf013b09a404ec313013b2f2c04ec111013b2afc04ecd0b013b0dd404ec2f7013b0c3c04ec1f7013b0e8404ec527013b0ad404ec647013b089c04ecba7013b0c9404ecc05013b085c04ec231013b0c5c04ec03f013b17a404ecbed177900be4c5802f801a00be5dc802f97da00be3fd802f9a1600be666802f9a4200be65c802f933e00be618802f9a9200be323802f974e00be11c802f8b0600be609802f979600be007802f962e00be04e802f82fa00be519802f88a200be545802f858e00be164802f887600be506802f92fe00be0f7802f83c600be0eb802f83ca00be59a802f854e00be602802f980200be0fe802f824200be4b9802f976600be694802f855200be099802f932600be4c4802f898e00be49d802f821600be241802f8bf600be685802f976600be600802f9a4200be694802f8552) (q (ReplayFast.packedGroup 6 0x8603e8021842200864c48021867e0086506802180de008604480219516008606e8021809e008607885c8802b264c00ac2910071003e4c5800f802a003e6ce800f9336003e001800f932a003e306800f9a16003e65c800f86ea003e4cf800f9a92003e006800f8042003e02a800f9332003e6c4800f80ca003e1df800f8a6e003e164800f941a003e001800f802a003e4cd800f933e003e006800f9a92003e65c800f86ea003e4ca800f9a16003e306800f9b3a003e4c9800f8042003e02a800f9332003e6c4800f80ca003e1df800f85d6003e17d800f85f2003e545800f9772003e5d3800f8472003e2c1800f91ce003e323800f999a003e618800f932e003e1ef800f8812003e201800f92fe003e0e1800f846e003e026800f83de003e0e7800f8e86003e646800f97da003e49c800f9826003e590800f9796003e007806b87a601ae090806b861e01ae4b9806b82e601ae033806b879e01ae0fd806b965601ae0358071947601c64f48071879a01c608080718fca255a035c03300d72d84035cbb300d7007c035c2a700d7300c035c06b047d019e4c9806783ea019e3c580678086019e24180678be608d2032cba700cb08e4032c58300cb3334032c99300cb267c032cc3100cb2ee4032c17d00cb0fac032c30b00cb300c032cbed00cb24e4032c2f700cb0c3c032cb2100cb05cc032c3d300cb041c032caa500cb007c032cb6100cb2afc032c03300cb2cb4032c0f300cb1f24032c75b00cb089c12e4055933e015622c8055815a015602a806582a6017a02ac99f00ab02b402ac3f300ab116402ac99300ab0f8402ac3df00ab095c02ac25900ab102402ac3fd00ab100c02ac33f00ab1c0402aca8b00ab25fc02ac04d00ab0be402ac2fb00ab0bf402ac2eb00ab10dc02ac43b00ab172402ac1ef00ab0d6402ac05500cb254c032c48300cb0a94032ca2700cb03fc1bf405f82a2017e1e7870080ab010c02ac4c700ab01c406f4015800600564cb8015932600564ca80158522005601c8015999a005665c80159862005600680158c8e00564c9801580fa005659b801584d200565dc8015817e00565d38015980a00560b580159796005658b801586ea005617b8015927600564ca8015800600564cb8015802a015630680559a1601564cf80559a9201565f6805582420156187805592e601560e8805580aa017e10a805f82a6017e0a8805f8b7a017e1e7805f9526017e519805f9806017e00f805f96c2017e008805f88b2017e056870080ab265402accb900ab0dd402acc3100ab003402ac64700ab264c02ac07d00ab2cdc02ac26900ab2ee402ac0bf00ab2e9c02acc0500ab05ac02acbcb00ab0bdc02acccd00ab2c5c02acbed00ab048402ac97300ab342c02ac30f00ab074402ac3f300ab262402ac08d00ab272c02ac93b00ab000c02ac99700ab005402ac61900ab183402ac99f00ab352402ac3e100ab121c02ac25900ab094402ac2dd00ab300c02ac33f00ab2a4c02acbbd00ab007c02aca8b00ab25fc02ac04d00ab17a402acb6100ab10dc02ac43b00ab07b402acabf00ab0e8402ac2a700ab2e6c02ac75b00ab2a6c02ac2cd00ab089c02ac32500ab085c02ac23100ab0c5c02ac0d500ab362c02ac12b047900e6006803980fa00e64c48039811a00e62fc8039927600e600a803992b600e64cc8039967e00e62f28039805200e64a6803989f200e600b8039972a00e62098039885200e60f980398a3a00e627f80398b7a00e65628039939a00e610a81c48023366c008cb3f0023362c01940038022000e4cf80038566000e0018039801a00e66a48039986200e665c803986ea00e66908039931600e651980398c3200e65f680398ff600e640e8039979600e2025c3f30097024c6884039933e00e61598039946600e6601803989ba00e63128039849600e602f8039933200e66c48039809200e64cd80399b3600e629380388093092c024c99f0093196c102403997da00e65d38039847200e62c18039919200e65038039862200e6477803980aa00e603f80399a1a00e616b8039927201e2008c0111315004e0f780138e8a004e49e80138d0e004e00989888023000c008c24b002332e4008c99f002330c4008cd4900230034008cba7002308e4008c5830023239c008c0110073085401cc1530073054401cc3cf007328cc01ccc0300730c4c01cc61900732f2c01cc03900930124025c00d00973524025cc31009732e4025c0030097267c025c24b00970044025c2150097054c025c15100970f3c025ca330097300c025c61900972e9c025c2390097160c025c8e700970c4c025cbcb009700e4025c99900971794025c99500972534025cd8900970dd4025c8ef009717b4025cd0b00971894025cd210097149c025c029009700f4025cd9b0097012c032cccf00cb2c5c032cc0100cb07dc032c03300cb241c032c11100cb34d4032c14300cb0c2c032ca0700cb1984032c74b00cb006c032c2ef00cb0bcc032cb3700cb1d1432c4049933601264e780498776012647e8049873601260358049809201961fb8065888e019609b80658272112a025cd0b00972654025c41900971eec025cb370097050c025c0bb00a900f6125803d91fa00f6025803d8436078201cc375007323bc01ccba7007308e401cc5830073342c01cc9950073189401ccd210073) (ReplayFast.packedGroup 6 0x8600a8204803f333400fc973003f014c00fcaa5003f264c00fc125003f300c00fcbbd003f007c010c5e9004305dc010c03700432afc010c0f300432cb4010c189009900564c9801582a6005612c8015892a019a008c99f0023003c008c011002b05f41be4011801a004630c8011800600465f18011966e00464cf8011980600464c48011811a004605d80119972004661880119772004605f8011903a00465e58011862200461ba801191de0046007801197da00462fc801192b600460ca80118c8e00461a980119a9200465d38011980a00465de80118bd2004616b801182c2004600880158496005600a8021933200866c480218a4e00860108027801a009e0018027801e009e5f180278022009e00a80279b12009e4cc80278c4a009e65c80278c32009e59b80279806009e05d80279862009e5dc8027817e009e40e80279796009e18880278c8e009e5f68027974e009e6028027977a009e2f4802785ae009e0b0802786ea009e477802780a6009e6a480279272009e5908027816a009e0ac802782ee009e02480f680433434010c0370043366c010ca7500431014010c8fd0043196c010c4ef0043159c010c01700430cfc010ca0d0043355c010c3f700430fbc010c4cf0043016c010c2bd0043090c010c45300431134010c14f004301d4010c0ef0043243c010cac50043031c010c5a9004303e40b74015849600564c48015811a00561a9801587e6005610c8015964600565148015804e005613d801584fe00aa008c00f002332e4008c00d00231864008c00300232f8c008cb370023267c008cc03002302ec008cc3100232ee4008c0bf00232074008cbcb00230c44008c64700232fb4008cba700233014008cbbd002317a4008c2d700230584008c375002323bc008c05300233524008c99300233334008c011002b264c00ac93b002b000c00ac997002b17e400ac00f002b0054010c0210073267c01cc25100730acc025402180d22b02008cd0d00230384008c17700232afc008c3a100230084008c93b002317e4008c3530023267c008c3f300230864008c093002300e4008c3f30023024c008c99f002310fc008c93b00233524008c99700230944008c2dd0023012c008c33f00230424008c2bd0023133c008c0110077283401dc3ab07bd00e65608039945200e6013803982a200e60228039876e00e61d584b280432664010cd89004300a4010c52700430ad4010c22700430c94010c217004308c4010c31700430624010c0b500432e6c010cb2100430a5c010c5010043015c041400f9316003a009c98900272cdc009c9cb0c15003e65c800f86ea003e00780138c4a004e0108013999e004e3ca80138c32004e00680138496004e0018013932a004e30680139a16004e6a48013802600e64cc80399b1200e601c803b80aa00ee006803b9a9200ee4ca803b9a1600ee001803b8c1a00ee007803b8c4a00ee010803b997200ee1ba803b999e00ee3ca803b802600ee4cc803b929a00ee2f2803b974e00ee11c803b8b0600ee323803b986200ee5dc803b933200ee6c4803b91ce00ee5d3803b8c4a00ee125803b97da00ee49c803b982600ee590803b979600ee1e9803b807600f6090803d82e600f64b9803d976600f65b0803d81ee00f6202803d8cb600f6047803c80ab266c02ac40500ab196c02ac08f07a100e65d38039847200e62c18039999e00e665c8039986200e64cf803982fa00e6185803987d600e6601803997da00e649c803984c600e64b98039964200e60b98039976600e60838039954a00e65b080398bd200e655f803993c600e63ad8039953600e618b8039819e00e61138039864a00e610b8039846200e612380398a4e00e66ce896a8027003c009c24b0027000c009c3f30027032c009cac1002728a4009cca10027266c009c15300270544009c40900270ffc009c40b002700e4009c5f90027267c009c28100272a2c009c12f00270934009c3cf002714c4009c437002710ec009cbe30027004c02ac74b00ab262402ac04100ab0c1402ac303147100e60a980398166267a016c281005b00b40594021800600860078021849600864cf8021804200e64cc8039967e00e620280398cb600e60478039807201560be812e8073003401cc0030073265401cc00f0073008401cc999007300e402acd9d00ab092c02acb3f00ab101402acd5700ab023c02ac56700ab196c02acba700ab08e402ac58300ab239c02acd0b00ab32e402ac37500ab30c402acc0300ab207402acbcb00ab23bc02ac3d100ab266402ac94d00ab179402acb3f00ab362402acba700ab08e402ac58300ab265c02ac89300ab186402ac60d00ab267c02acc3100ab352402ac67f00ab0c2c02ac72500ab2fb402ac93900ab25ec02ac26300ab2c8402ac17300ab041c02ac5e900ab038402acb6100ab00cc02acdad00ab36bc02ac29d00ab248c02ac9e900ab038c02ac16f00ab198402ac5bd00ab1cac02ac0e500ab24fc02ac7b700ab12a402ac0fb00ab128c02ac443040101363e4804d92d60136113804d848e0d1201cc24b00732cfc01cc4050073023c01cc65b0073253401cc5e5007900860068021932e00860018021989a00860078021849600864cf802187e600860658021958200865148021933600860a9802187fe0086205802184fe00861458021851a)))) (q (q (ReplayFast.packedGroup 6 0x1c74010c61500431ce4010c67900432654010c99300430084017c4f90209007e006801f8bf2007e4cf801f933a007e001801f8e3a007e30a801f8e72007e33c801f932e007e0b2801f87e6007e015801f9abe007e2e7801f84aa007e07e801f80c2007e021801f9326007e3c5801f8496007e140801f867e007e58d801f81ce007e164801f88d2007e20886bc8033266400cc0030033265c00cc99d00330fcc00cc019003f0b0c00fc993003f00bc00fc01f006f267401bc999006f0fcc01bc019006f0b0c01bc003006f265401bc02f006f265c01bc00d006f262c01bcaa9006f1ce401bc015006f001401bc409006f0f7c01bc151006f06ec1e840059326001600680058006001639c80058c2a001657d8005932e00164cf80059552001600a8005860e001633c800588b200160568005823e00163808005867e00164bd800585fa001617c8005859200161e7800583e60016506800583f6001608c8005800a00de3be803781da00de04a8037808600de26380de805f267c017c99d005f2664017c3f3005f0064017c2c3005f264c017c00d005f000c017c98b005f1854017c997005f1164017c0ad005f00b4017c56d005f000c017c83d005f2674017c999005f0fcc017c019005f0b0c017c619005f300c017c00d005f2ee4017c98b005f2e9c017c239005f160c017c8e7005f04b4017cbed005f2324017c731005f0bdc017cd21005f264c017c307005f0f1c017cd8b005f1854017c647005f1ce4017cd0b005f2654017cd49005f265c017cafb005f050c017cc87005f00bc01bc99f006f267401bc0ad006f116401bc003006f003401bc3f3006f0b0c01bc993006f0c1c01bc165006f185401bc739006f19e401bc997006f02bc01bc869006f010c01bc78b006f047c01bc701006f0cfc01bc97b006f0b2401bc3cf006f07cc01bca0d006f046401bc005006f0f9c01bc0ed006f0ebc01bc0d1006f28bc01bc1a9006f0da408d402f9b3a00be019802f920e00be187802f945a00be083802f977a00be590802f980a00be2a7802f966e00be2ee802f913608ea016c99f005b2674016c3f3005b1024016c975005b0f7c016c25900bd00664cc8019933a00661f98019801a006600180199316006630a80198e7200664ca8019932e00664cd80198bf20066015801984aa00664a580198086006600c802d94f200b60aa802d955200b65f1802d97c200b64ad802d8f0200b64c4802d80ea00b6399802d834600b6016802f8a2200be0da802f86da22ea016c99d005b1e2c016c99f005b264c016c8f9005b095c016cb2b005b2b04016c1fb005b06ec016c1b5005b0f3c016c57b117500664cd8019801a006600180199316006630a80198e7200664ce8019933200661f98019805600664a580198bf2006632b80199b3600666c580198c3200666018019977200665d38019847200662c1801991ce006609680198e3a006632380198cf200666858019932a006641e80199a920066690801997da006646480198e6200660178019933600664cf8019933200664ce801987e60066001801982ca006600680199316006630a80198e72006612a80198086006600c802d849600b6288802d805a00de140803786da00de1f48037963600de0da8037951600de1ff8037881600de0378037886e00de21d80e88033266c00cc00d0033000c00cc98b0033185400cc9950033266400cc0270033186400ccc0300332ee400ccba7003308e400cc5830033239c00cc12d00332fb400cc8c900331cc400ccd9b0033362c00cc6470033342c00cc83d0033352400cc997003302bc00cc2f700332cdc00ccc0500332ef400cca2d003330ec00cc019006f32e44b9402f822a00be4c4802f966a00be20c802f906a00be602802f8b2e00be26d802f977a00be64380f4805724ec015ca4f00a1009e4ce8027999e009e0178ccc804328dc010c99500432534010c7390043264c010c93b004303f4010c94b00431a9c010c7f100430afc010c1130043178c010c1f300431dfc010c9b70043066c010c8490043212c249401f9312007e2ae88b68007000c4ce4011830e325a007cbed001f24e4007c09109d5000e4c58003801e000e00880039336000e02480039862000e00780038022000e4cd8003824a000e00680039772000e5f680038ff6000e40e80039796000e65c80038c32000e6018003933e000e5d380038472000e2c180039192000e50380038622000e1ba800391de000e6ce80038c8e000e001801f9a92007e4cb801f8316007e4cc801f9b12007e00f8021986200860018021801e00860088021933600866ce8021801a00864cf8021831600866c480219332008665c80218c3200865f68021824a00866018021974e008611c80218b0600864648021940e0086666802192e600864c98021977200863fd8021903a00865e58021862200861ba802191de008632380219a9200864cb80218c1a008649c80219642008608380218bd2008602c802180a6008601080278e8a009e2ee8027802a0812010caa5004330c4010c98900432cdc010c0b50043272c010c15d004305dc010cabf004300cc010cb2d004336b4010cdaf004325c4010c7c900430f5c010c22700430a8c010c32500431d74127401f9a1a007e131801f803e0086602802187a6008659b8021964200863a280219506) (q (ReplayFast.packedGroup 6 0xfcc003c02b000f29e4003c255000f252c003c043000f1e2c003c679000f267c003c17d000f0034003c063000f1174003c12f000f264c003c0af000f106c003c151000f049c003cd5d000f25ec003caf709bd001600180059316001638e8005932a001600c8005929a00162f280058276001630a8005932e00164ce8005800e001600f8005804a001662380058fce001600280178496005e2b3801789de005e0e9801791d2005e3188017835a009a002c995000b265c002c01f000b1f9c002c003000b0094002c99d000b262c002c019000b1794002c94d000b1c74002c00d000b1854002c679000b264c002c893000b001400bccb7002f16f400bc8e9002f198400bc409002f1a2c00bcd1b002f034c00bc639002f095c00bc1ad002f283400bc035002f148400bc05d00f500164ca8005803200160038005803e00160068005800600166238005802e00164c58005932600164ce8005801a001600180058c2a00164cf8005932e001622c8005815a00160168005800a15b200bcd89002f32e400bc98b002f1c7400bc94d002f179400bc13b002f0a5c00bc83d002f333400bc795002f265c00bc02f002f267400bc995002f253400bc615002f1ce400bc679002f005c019c0210067344c019c2c30067238c444402f9b3a00be3f3802f8c1a00be30c802f980600be5dc802f974e00be11c802f8b0600be473802f825a00be323802f9a1600be6a4802f93d200be0f9802f876600be590802f87a600be5d6802f8a9600be58b802f980200be0b9802f806600be5b0802f976600be4b9802f945a00be5f68bbc804f03244c1401f933a007e4cf801f800e007e001801f9316007e38e801f932a007e00c801f929a007e2f2801f8276007e33c801f8c32007e601801f907a007e6a4801f801a007e690801f804e007e003801f8006007e4c5801f8e3a007e4ca801f8032007e4a6801f8bca007e09d801f801a007e30a801f932e007e00b801f8042007e00f802f8ace1272013cd9d004f00bc013c99f004f1164013cd21004f2674013cbb9004f262c013cba7004f08e4013c583004f239c013c12d004f1854013c647004f1ce4013cd0b004f2654013c0b9004f009c01bc0cb006f02b401bc993006f2fb401bc085006f228c01bc00f006f00b401bc297006f2c8401bc731006f2bec01bc795006f041c01bc143006f28b401bcc87006f0c3c01bc907006f2afc01bc3a1006f1ec401bc227006f0c9401bc217006f08c401bcbcf006f2a6c01bcd29006f2ecc01bccb912e500be0178037849600de20280378cb600de047803781b20f42017c99f005f2674017c98b005f1c74017c995005f2534017c5e5005f04ec017c619005f2ee4017cba7005f08e4017c583005f239c017c12d005f191c017c997005f264c017cccd005f0c1c017c297005f1e54017c02f006f262c01bc615006f16f401bc8e9006f1a2c01bcd1b006f096401bc151006f06ec1e8402f83e600be009802f8ed600be1f5802f8e6200be0ed802f975a00be4dd809080270a5c009cd8900273674009c9950027342c009cd49002727a4009c1430027321c009c0330027241c009cc01002732e458b4007933a001e00180079316001e38e8007932a001e00c8007929a001e2f280078276001e30c80079806001e00680079772001e5d380078472001e2c1800791ce001e09680078c8e001e39c80078cf2001e6858007907a001e6a48007932e001e4cd80078bf2001e0148007852e001e01080078496001e0178007999e001e3ca80078072001e3988007800e004e30680138fce004e5f1801397c2004e4ad80138fd6004e65c80138da6004e36c8013962e004e600801382e6004e01e80139b12004e01b801381ee004e438801396c2004e4b380139766004e40f8013904a004e4b98013813e004e51680139266004e009803b888600ee0f88b20800f1864003cc03000f0034003c98b000f2e9c003c239000f160c003c8e7000f04b4003c997000f000c003c019000f2674003c99b000f00e4003c731000f1c74003c995000f2534003c5e5000f04ec003c029000f0a5c003c83d000f00bc003cccf000f1e54003c021000f092c003c615000f1ce4003c679000f342c003cd49000f3484003c01f000f3624003c037000f32e4003c871000f2c5c003c965000f259c003cc01000f00ec003c5f9000f1ce4003c0a1000f050c003c0b7000f2ab4003403d933600f62fc803d933a00f639c803d8cf200f61f9803d8dbe00f60b884a4807707dc01dc90701ed00e64c58039805200e622080398e3a00e64ca8039929a00e62f28039827600e65d38039847200e62c180398c2a00e632380398e7200e65dc8039803600e65d68039966e00e61e980398bba00e66988039964200e60f98039906200e612d80398ed600e6580803983be00e60158620806f110401bc98b006f179401bc94d006f1c7401bc615006f159401bc563006f295401bc845006f1d5401bcb0b006f07cc01bc983006f036c210402f932e00be010802f888200be2fc802f8e3a00be4ca802f929a00be2f2802f827600be30a802f8e7200be33c802f89f200be07e802f90d200be49d802f822e00be3d7802f855a00be52a802f8d4e00be3f8802f822600be3df802f893200be290802f8ed600be331802f90e200be036802f907e1122010c4410043) (ReplayFast.packedGroup 6 0x1c007c679001f1864007cc03001f0054007c019001f1894007c73d001f20f4007cd49001f1854007c71d001f01f4007cccf001f1e54007c01b001f2674007c24b001f267c007c011001f003c009c4090025006e59a801b817e006e40e801b8c8e006e6c4801b89ba006e690801b9336006e293801b8c4a006e6cd801b9772006e5d3801b8036007e5f6801f980a007e398801f977a007e516801f9876007e03f801f997225ca00cc007133100564cd8015801a00564c980158012005603e898a80132624004c0050013267c004c0110013002400ac005002b000c00ac0150033262400bc99f002f267400bc98b002f065400bc00b002f19e400bc08d002f0d4c00bca71002f081400bc25f002f105400bc01d002f0c2400bc6b1002f00c400bc43d002f06ac00bc9d7002f0ff400bc403002f03bc0664015801200560028015933a00564cf801584b20812005c99f00172674005c99900170864005c43f00170fcc005caaf00170054005cac100170f7c005c00b002f0af45ad401582a600560a880158376011a005c99f00172674005c25900170944005ca0d00170cfc005c3df00170e7c26740098012002e002800b933e002e0be800b85660052004c00b0013002400bc989002f001400bc003002f266c00bcbe1002f256c00bc5f9002f267400bc24b002f267c00bc825002f004400bc007002f266400bc09f002f1024009c1bd0d61002e002800b933e002e159800b8016004e0be80148017000c005c98900170024005c0050017262c005c71d00170034005c6150017266c005c00700172664005c52700173624005c99d00172cdc005c269001702fc005c1a100173484005c24b00171894005cd9b00173524005cc0300171864005c67900171ce4005c00b002717e4009c99f00270acc009c93b00270434009c04100271f0c009c78b002733dc009c1bd0e01002e007800b8812002e009800b9a1a002e65c800a802b11743a5400f801a003e4cc800f933e003e4c5800f8052003e2fc800f933a003e0ca800f8566003e125800f8906003e4a5800f8082003e3c5800f837a003e011800f867e003e288800f994e003e248800f8aa2003e50d800f841a003e2d7800f81d60f72004c99b0013000c004c009001f1104007c005001f2664007c007000500260068009933a00264cf8009932e00260018009800a0026004800f801e00564c98015912600564cd801592760056623801597ea00565f080158bf200566928015965600563c880158a2e005657482708013002400acd0d002b003400acbb9002b2cdc00ac0bf002b09a400ac005002b000c00ac83d002b352400acd21002b137400ac007002b068400ac999002b362400ac00f002b300c00ac619002b2fb400ac8c9002b1cc400ac2f7002b321c00ac0f7002b075400ac30f002b28b400ac98b002b2e9c139400f933e003e002800f8566003e0be800f88ba1d2a004c99300130034004c99b001324ec004c0050013000c004c9970013001c004c99900132534004c4f900132954004c00f001319e4004c739001317e4004c0fd00131bd4004c7050013195c004c07700131a9c004c1130013252c004c16d0013002400ac831002b07cc00ac77f002b1a8c00ac6b70e65003e001800f8cf2003e39c811c800f267c003c2b3000f2674003c42b000f06ec01f4005931600160038005800600164ce80058496001600b8005801a00164ca8005800a003e031800f801e00564cd8015802a00662048012802b267400ac005002b000c00ac007002b265400ac24b002b003c00ac99b002b005c00ac5e5002b1c7400ac00d002b185400ac94d002b267c00ac99d002b05f400ac739002b04ec00ac029002b095400ac94b002b07cc00ac043002b1dac00ac78b002b078400ac12f002b05441f040138bca004e38e80138c2a004e4a680138e72004e09d80138052004e00980158ed61452009c1f30027260c20e400f933e003e4ce800f82fa003e22b800f880a003e29b800f85921ac2003c007001f0014007c99f001f0064007c99d001f05f4007c457001f005c007c5e5001f000c007c71d001f0034007c995001f2534007c997001f1ce4007c13b001f2aa4007c015001f003c009c40900270f7c009c151025d003e4c9800f860e003e449800f804a003e30a800f933e003e0be800f932a003e2de800f884a003e0f9800f8ed6003e0c6800f85fa003e17c800f825e003e3e8800f919e003e0fd800f9a8a2ad2003c99d000f267c003c019000f0014003c17d000f14dc003c457000f0b24003ca0d000f0f7c003c409000f3484003c007001f3334007c993001f005c007c5e5001f000c007c71d001f0034007c615001f191c007c995001f2534007c83d001f265c007cbb9001f04ec007c021001f0c1c007c5bd001f0a5c007c795001f2e9c007c013001f2fb4007c239001f1fec007c583001f304c007c00f0a9500664cb8019801a006600180199336006601080179332001e4c58007801a001e0018007933a001e0028007932a001e4cb80078c2a001e38e8007800e005e4cd8017933e005e4ce80178196005e4c9801788b6005e0be801788ae005e0568017805a005e16480179aba005e2b68017941a005e0f180179586005e0988017833e2842003c00d000f000c003c615000f1ce4003c005000f2654003c997000f))) (q (ReplayFast.packedGroup 5 0xc04002c003000b2674002c99b000b2994002c30b000b004c002cc31000b2f2c002c009000b342c002c30f000b19fc002c459000b1c4c002c445000b2654002c97b000b3334002cc3b000b0b04002ca33000b300c002cbed000b11fc002c22b000b0e14002c2f7000b264c002c619000b026c002c347000b02c4002cb87000b0cf4002c999000b3624002c989000b2cd4002c36f000b1794002c939000b131c002c5dd000b3014002cb21000b2ef4002c5e9000b2edc002c10f000b0744002c00f000b2654002c989000b1774002c993000b131c002c745000b262c002c999000b1794002c67f000b22dc002c51f000b22bc002c005000f1f9c003c855000f219c003c865000f0054003c00b000f001c00bc087002f1a2c099400f9a42003e694800f8552003e1bd800f801e005e10a80178c26005e6ab80179196005e65380179a8a005e43780178ed2005e0c7852a801f3674007c98b001f191c007cba7001f3334007c993001f2ee4007c0a9001f0a5c007ccb9001f3014007cbbd001f17a4007cd0b001f2654007cb9b001f1d64007cc39001f003c00bc0a5002f16e41764009933e00264ce80099336002622c8009800600263898009888a00265328009830e0026160800988fe00264c580099326002604d8009868600264e38009887a002642c800986b600261b7800986c200264c480098e8a00264ce800988b2002627380099332002600e800994e200260048017840a005e5068017929e005e4d480178062005e0e28017809e005e4f08017818a005e26980178ade2e0a007cbcf001d00564c580159326005600a80178016005e0f980179306005e00b80198d16006647d88dc802f264c00bc989002f131c00bc98b002f236400bc983002f07cc00bc68b002f23ec31a40159312005626380158206005642a8122802708e4009c3010027239c009cbed182500464c980118c2a00464c480118a5a00462ae80118f4e00463d2801190c62d3a007c0d7001f1f24007c1970145002e4c9800b9312002e263800b9136002e09188d880132674004c3ef00130ff41f440078e56081a002c21f000b232c002cd3b1325000e0028003933a000e00380038092000e4c5800380060026004800b9326002e42d800b932e002e44d800b933a002e002800b800e002e33c800b933e002e005800f8aba003e159800f88b2003e102800f882a003e0078011933e00464ce8011840a0046008801384b2005a007c0a7001f00c4007c1ab001f0204007c56f0771001e4cf8007800a001e003800f82fa003e159800f88ba1d2a003c98b000f000c003c005000f0034003c009000f266c003cbe3000f) (q (ReplayFast.packedGroup 3 0x265a001c003000f02644c54005933a001600180059322001600280078556001e4c480078e7a001e00380099316002633c8aca800f265c003c253000f0d1c003c003000f2644003c55f066500164c580058132000e00280038006001e597899e800b264c002c003000b2674002c00d000b262c002c99f000b0014003c07d000f2e1c4c44005800600164ce8005813600162448005931600160068005932600160028007933e001e4ce80079336001e001800784a6001e5c380078022001e532800783761252002c99d000b000c002c09b000b1224002c99f000b0034002cbb9000b2e9c002c239000b262c002c647000b) (ReplayFast.packedGroup 2 0x4c68001800600064cf8001930e000600380018a8a00060028001933a00064cb800184a600061ea8001930e00060038001931200062a0800180022642003c007001300044c840078002001e4c380078e3e001e5818c14800b0004002c98b0131000e4cf8003800a000e00180078582)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000008080000000000004000004008020000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000008080000000000004000004008020000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000008080000000000004000004008020000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 77, 87, 98, 122, 175, 183, 204, 234, 242] 0x4040000001000008080000000000004000004008020000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
