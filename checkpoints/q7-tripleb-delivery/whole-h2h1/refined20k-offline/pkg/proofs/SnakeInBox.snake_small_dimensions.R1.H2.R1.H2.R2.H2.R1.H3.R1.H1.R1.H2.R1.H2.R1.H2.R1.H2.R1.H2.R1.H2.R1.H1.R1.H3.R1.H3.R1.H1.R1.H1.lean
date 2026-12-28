import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd159b244)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd212422809) (leaf 0x140850)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x131832)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x176ee65ca)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe9dcc252)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16224446889) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12689c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x144e82502)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110619268)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x2b9)) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf95eb25a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14c868)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12be50278)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(start h 4 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd85a9248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13ee76282)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x10ae0e264)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1558fa)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf15db256)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14a8e4)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13a8c4)) (leaf 0x1f23646b859)) (.fork (leaf 0x13225c4a889) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe3dc024e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x149e8c516)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19a2b44680d) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x16bed029c)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x133e604be)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1822844f891) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 40 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 53 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd4da2246)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1328b4)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1538f6)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xeddd4254)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x139842)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744a815) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe0dba24c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x1448d8)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1358ba)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x11e23445883) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfc5f13e0)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14d86a)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13065927a)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdbdb035e)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x14267d284)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10d613424)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15787e)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf55e3258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14b866)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13b8c6)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b62744d893) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe6dc6250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1468dc)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11862926c)) (leaf 0x1c234466891)) (.fork (leaf 0x19e27c4780f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1025fd260)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x150870)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x136e6627e)) (leaf 0x1e6394718a3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd2d9e33a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13a66d4d8)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x105e04406)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x1528f4)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12a824)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1488e0)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x340580a012223846010) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xdfdb824c)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x145e84506)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x11161b268)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x15224444809) (leaf 0x63e)) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1656c3298)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12de54278)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14227c4d897) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(finish h)⟩,(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12581a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xb215429845) (leaf 0x14167b284)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x10c611266)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x15687c)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12c8a8)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15e6b5294)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x125e44274)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1288a0)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14ce9228a)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116e2626c)) (leaf 0x1a233c66851)) (.fork (leaf 0x15e27c4788b) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1005f93f0)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x14f8ee)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x134e624c2)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1c22844f821) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 26 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd65a5348)) (leaf 0x1111a7)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13d673282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x109e0c264)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1548f8)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12b826)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x15a6ad292)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12263d272)) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe25bd24e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x148e8a512)) (leaf 0x1e23bc678af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x11462126a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x19a2b44688b) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12f8ae)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1696cb29a)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x132e5e27c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x14227c4e821) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 43 5 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xdcdb2362)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x143856)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10e615428)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x2022043c861) (leaf 0x18ff1862e)) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x161ebc296)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x129e4c276)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1b627c4d88b) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe7dc838e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x150e9a28c)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11a62d26e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1035ff260)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x173ee02a0)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x137e6827e)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 64 [60, 48, 128] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 50 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 38 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd1d9c336)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x105603262)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x1776e75cc)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xeadce252)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1546a128e)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1388c0)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x16228448889) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xdf5b724c)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x145683504)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x110e1a268)) (leaf 0x1da374668c5)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x2bd)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12e8ac)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x164ec2298)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12ce52278)) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a26c4681d) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 24 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(start h 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xd95ab248)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1428d4)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x133836)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1857032aa)) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf25dd256)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x15deb4294)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x125643274)) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x1b22644b889) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xe45c124e)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14be9028a)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13683c)) (leaf 0x1e2344678cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xffdf825e)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x108a0f) (leaf 0x16ced229c)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1346614c0)) (leaf 0x1ce394718c3)) (.fork (leaf 0x14227c48821) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 33 4 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 53 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd5da4246)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc214427849) (leaf 0x13be704de)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10960b264)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x17e6f52a6)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xee5d53a8)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1498e2)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12163b272)) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12781e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x148689510)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x113e2026a)) (leaf 0x19e31c4784f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1be36c4f89b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xfcdf23e2)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x168eca29a)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13165b27a)) (leaf 0x1be36c6789f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 10 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdc5b1360)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x142e7e284)) (leaf 0x3d03e0780e91cc32054068))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10de14426)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x18bf102ae)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x160eba296)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe75c738c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x14fe9828c)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13783e)) (leaf 0x1a233448851)) (.fork (leaf 0x11218f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x102dfe260)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x172ede2a0)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13766727e)) (leaf 0x1d639c718c3)) (.fork (leaf 0x16a2b4528a3) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 41 7 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 50 4 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x123896)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x106e06262)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x17aeee2a4)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xecdd2254)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe05b924c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x146685508)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x111e1c268)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x19226444809) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfbdf025c)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x165ec4298)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x12f65727a)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1be27c4d88f) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdb5af24a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x141e7c284)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10ce12422)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1887092ac)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x15eeb6294)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22e44c889) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe65c5250)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14d693524)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x11762744c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1308b0)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x16fed829e)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13f8ce)) (leaf 0x1d639471863)) (.fork (leaf 0x1c629c51883) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 26 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x124898)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13de744e6)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x10a60d264)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x181efc2a8)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf05d9256)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x15b6af292)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12363f272)) (leaf 0x1b235c64859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe2dbe37a)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14968b514)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x114e2226a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x14e86c)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x13365f4bc)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1c22844f899) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xdd5b3364)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x144681286)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1348b8)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x2b5)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1626bd296)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13c848)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1298a2)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1478de)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224447889) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x103e00260)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1518f2)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x13866927e)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 42 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(start h 2 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 50 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 38 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd1d9c244)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1408d0)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1318b2)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1776e72a2)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xea5cd252)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x138840)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a224446889) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xdedb624c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x145683286)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x110619430)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x2bb)) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12e82c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14c8e8)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c651278)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1422744d895) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(start h 5 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xd8daa248)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13f677282)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10ae0e41a)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x184f022aa)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf1ddc256)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x15d6b3294)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x124e42274)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1422644b889) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xe3dc037e)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14585a)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x115623444)) (leaf 0x1a233c668c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xff5f73ec)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x16c6d129c)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x13466127c)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1c22844f891) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd55a3246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13be70280)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x108e0a264)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x17def42a6)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xee5d5254)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x149862)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1398c2)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x148689288)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11361f26a)) (leaf 0x1de33c6384f)) (.fork (leaf 0x13623445883) (leaf 0x1ba36c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xfcdf225c)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1686c929a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x130e5a27a)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xdc5b124a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x14267d4f8)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10de14266)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1021fc3b83f) (leaf 0x1578fe)) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14b8e6)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x128649276)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62744d88b) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe6dc638a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x14f69728c)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x118e2a26c)) (leaf 0x1e234466891)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1be35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1508f0)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x136e664ca)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 45 4 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x123816)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x13ae6e280)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x17a6ed2a4)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12a8a4)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11ee36270)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xdfdb836e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x146685286)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11161b434)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x15226444809) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfb5ef3dc)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1656c3584)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13d8ca)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13e26c4b88f) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12589a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xba15429845) (leaf 0x14167b4f4)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10ce12266)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x1568fc)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xf3de0258)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x126645274)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xe5dc4250)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x14d69328a)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11762726c)) (leaf 0x1c2344668c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x130830)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x16f6d729e)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x13f84e)) (leaf 0x1d6394718a3)) (.fork (leaf 0x15629c51883) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 26 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 54 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x124818)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13de74282)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x109e0c416)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x12b8a6)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x15aeae292)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x122e3e272)) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe2dbe24e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14968b288)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x114621440)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x1ea3945a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1696cb594)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x13365f27c)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1822844f899) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 43 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 28 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xdd5b324a)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1438d6)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x134838)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x2b3)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf7de825a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x161ebc576)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12a64d276)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x129822)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14785e)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11ae2e26e)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1035ff3fc)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x151872)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x137e684ce)) (leaf 0x1e639c718c3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(prev h 50 6 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 38 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd259d338)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x105e04262)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x152874)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xeb5cf252)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x148860)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x11de34270)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a22c448889) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xdf5b736c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x145e84286)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x110e1a432)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x13224444809) (leaf 0x2bf)) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xfadee25c)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x164ec2582)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12d653278)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ba2844e81d) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 51 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe615429813) (leaf 0x140e7a284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1338b6)) (leaf 0x1ae33c63847)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x185703604)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12c828)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x15deb4566)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x125643484)) (leaf 0x10e1d9)) (.fork (leaf 0x1422644a889) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x128820)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14c69128a)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1368bc)) (leaf 0x1a233c66891)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xffdf83ee)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14f86e)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x134e6227c)) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1822844f821) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 33 4 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd5da4346)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1418d2)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10960b414)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x154878)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xeedd63aa)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x159eac292)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x121e3c272)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x12789e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x148e8a288)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x113e2043e)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12f82e)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x168eca592)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13e84c)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 28 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdcdb224a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x142e7e4fa)) (leaf 0x10e1e9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10e615266)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x2022043e879) (leaf 0x18c7112ae)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x12d8aa)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1616bb296)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12964b276)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b627c4d893) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe7dc8250)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x15069928c)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1378be)) (leaf 0x1ba3646a855)) (.fork (leaf 0x11518f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1736df2a0)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1376674cc)) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 41 7 (by decide))⟩,(bitC h 51 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 64 [62, 60, 128] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 50 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd45a1246)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x107607262)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x153876)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11fe38270)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x144858)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x111e1c436)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1922a444809) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xfbdf03de)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x165ec4586)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12fe5827a)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 31 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdbdb024a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x141e7c4f6)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10d613266)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x188f0a2ac)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x15eeb656a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1b627c4e89b) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe65c5388)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x14685c)) (leaf 0x1de33c5786f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x117e2826c)) (leaf 0x1a233464851)) (.fork (leaf 0x15e27c4780f) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x101dfc260)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1706d929e)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13666527e)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1c62ac51883) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd7da8248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x13e675282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x10a60d418)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15587a)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xf0dda256)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14a864)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a844)) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe35bf24e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x149e8c288)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x114e22442)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2744680d) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x14e8ec)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x133e6027c)) (leaf 0x116a2b)) (.fork (leaf 0x14227c4c821) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 40 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 28 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 37 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x12681c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10fe18268)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x2b7)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1626bd578)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13c8c8)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xe95cb252)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x11be3026e)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x103e003fe)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x176ee62a2)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1386694d0)) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ca2b452825) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(start h 3 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 50 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 38 7 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x33f6369843509bd33ee0d986d299f306bc3694cf78b9a16ca67ac64b085e33ce333863c99e330ec1924cef816e0ffc36d4ced83721b4a675c2f90dbd33a636780c305a631b2605c58718161632673c6d10d5212b2672cc2909360fd41f84ce381860a12670c6910cf5337e36981bf02b206d266ecc2907ea10cc1f84cdb829606e266cc6d90a42161a66bc1b90e5206ca66ac58f0eea1632669ccd30dd2050c099846899a704dc0a4846899a3049c3674ccf8d12194c35e4ccd89ce13ac3754ccb8d9201840df808c999317ec2fe8c1e998f159c2b18c22998b098418f82f4998717242e786ea9983164c2ca8c22997f10242fe83f0997b1b3c237875f08d532ee2ad86d49973089c1128c1c996f2ce45a44c7198e2267265acc71133532ce6388998996331c44cb4caf98e2265262ccc59116532b662c88b0995731644574ca998b222b2653cc591155314662888a4994b31444514ca398a22282650cc51113d327e628889c9887310c4434c9d9886221264dcc43110532666218880992f310c43f4c9598ca21da649cc4f104932466278822991f313c4104c8d989e207a645cc5b1005315662a87f2991331543f84c5798ae1f92625cc570fc531863ea8c6118961f1a643cc610f853216363852a99071b1c20a4c818d8e0dca63fc6c5007531f62e685a898f711c41fd845698f30f841f186ea98ef1b6c28986250c1531d64d789b118e714a436c4c71932230ac4c94c6f897612f425f84c1184615c42b986ea98db048c3674c6b80ae0142634c5ff0c02307a633c7fb0ffa311e1c880650dad31061cf86d8988721ec614887c98a3226444d8c4d989a103c20886d101921b72626c6cf018a031c36884130db9312644487111115311645a88b718a703b407b86cd08621b3a62cc8a7186222a262fc86910ce20fc385884098cb319442a886498cb319462f8c4f104e317440c8c59101231543fc8c53188a31246268c51188631045a38b450f11310662087969887310c3d24c5198a21eba626cc4d0f79312662487cc988b31143ee4c5398a61faa62fcc4f18ba316c62a8c57107620f44158825102a205c40688050fe61f9462f8c4b188e1f143e387c10f6a2f443d94c5f8faa317c3e84c65989e317462d885110a620fc4208c63106e209440b88030ff61c0c3fe4c63908220fc41487091055318663087b1184a1eca630cc470f69317e1e586ca989f206c617881c98bb316c62c880698b7316c62e8c4f1896311c3eb87d90fa21f143e387c10f6a2f3c3d94c5d98ae1f9a62dcc550fe9316662c8c5718a61fa262ccc550fed315e3ef8c2d0fc131563f68c270fdd314e6228c4f0fb531166248c450f9531266268c490f7531366288c4d0f5931466288c53168a2d0c3c34c5398821e52628cc430f45313e6228c4b0f9131166248c450f7131266268c490f5531366268c4f16862d043c24c4f98821e4a626cc430f41312e6228c470f6d31166248c450f5131266248c4b16822cfc3c14c4b98821e42624cc430f3d311e62287a7188e312459e8b3b0efd3126620878c988f310c3cd4c45988a311c59f8b3d0f01311e620878e988b1e74621c6c50f313106360878a987f00243a1800a987b00243a0800a9877002439f800a9873002439e800a986f002439b800a986b0024396800a9867001437d80069863001437c8006985f001437b8006985b001437a8006985700043798002985300043788002984f00043778002984b0004376800298471b1c36186e698431b1436086e4983f1b0c36386e2983b1b0436286e098371aec0054c198d6e002a60bc6710015305629e8006982714ec0034c118a72001a607c537000d303629a8006981714cc0034c098a62001a603c52f000d301628480029807141c0014c01884a001a5ffc423000d2ff6210800697f7107c0034bf9883a001a5fbc3ef00052fd61f6800297e70fac0014bf1875a001a5f7c3ab000d2fb61d4800697d70e9c0034be9874a001a5f3c3a3000d2f961d0800697c70e2c0014be1870e001a5efc385000d2f761c1800697b70e040034bd986fe001a5ebc37d000d2f561bd800697a70de40034bd186a6000a5e7c35100052f36003834f00092f2e003834d00092f26003834b00092f1e003834900092f16003834700092f0e001834500012f06001834300012efe001834100012ef6001833f00012eee001833d00012ee6001833b00012ede004833900152ed6004833700152ece004833500152ec61998008975f0c8c0044bad840600125d5c20100092ea60ff8004974f07f40024ba583f600125d1c1f900092e860fb8004973f07940004b9d83c600225cdc0db00092e6606c8004972f035c0024b9581aa00125c9c0d300092e460688004971f033c0024b8d819a00125c5c0cb00092e260518000970f01f40024b8580f600125c1c07900092e0603b800496ff01d40024b7d80e600125bdc07100092de6037800496ef01b40024b75809e00025b9c04b00092dc6024800496df011c0024b6d808a00125b5c04300092da6020800496cf00fc0024b65804e00025b1c02500012d860028023000d2d7e0028021000d2d76002801f000d2d6e002801d000d2d66002801b000d2d5e0028019000d2d56000801700052d4e000801500052d46000801300052d3e000801100052d36000800f00052d2e000800d0005) (ReplayFast.packedGroup 6 0x4543664e51985a0132727c1110d99393608b86cc9c9730a41f84e49831e1b42723c1910da1391630586da9c87183436d4e4188aa1b3271fc44f0d9938f622b86cc9c7711443664e398c1e1b6a71bcc3d0d7938d610986d49c67083c36a4e318b1a1b62717c5870db138b633f86de9c5730fc35f4e298cf21b7a713c6050db5389634086de9c4719f436f4e218cf61b7a70fc2f70dbd38760da86d29c3706dc3694cd799ae1b4a70cc3d50d95335666a86d89c2f309c1c64e15879e1b2a709c3d70d9538461e886ca9c1f0f4c3654e0d89b61b4a705c4d90da5382614d82a10dd1381e366842f0c9611526e4c6cd08ee193c22a4d9f8db619446cf8d8498ab00c41b086cc9937326c62a887110e6317c365885510b621146e48e0590520ef44154c5590aa3152701ca4f1abe2942700c1130d9937fe1028207183937f6475847911d937ee32f86389b8b37143e94c5598aa217a692cd25161937e66928b0a98cf319c3ff4db99b72203a6fbc6d70a2a17142bc4df595ce2ba46f882df0db937ce0ba871302f137c6573866115d137be49d84c3127937b6527859714a137ae49d84c7127937a62e886ca9bcf17042d54de588fe051c6118c331841378e4bb8c9512e937864a4894b127624f4497872b124d377e50085691405377625686d09bb70eec26c4dd985b21b5433682d50db9375e061828c9bab1b440c88dbd051a2dec6c84dd386e21b2a6e8c6490c75373e09586ce9b9b1b4c07581bd036d339e368839d19cd372e1ac854898c310cc21c8c1e992b325427c86ca992b1b4c0ec86d10a021b2a631c6d30382353a627c16b02d2307262ec39d079d316e0758d4e98cb09142cb86d69923084436a4c9385121b72621cc2506a93146220843b183d33be05a8cef0d99316632385ed1b59312650082231405371e6e38c4918b2314464e88971886324c6488c6518b63174627887710f2318c64a882b105221a443387fb0ffa02141e186c8992b200c40b8c95105621a440683c90d9532564128813104620e4426885510c132466488833192a317c4244c93992a317c649884d10c6319443c4c49988a23026e3c8d511a6371c4618c491189371e64e8893194a32b462bcc45117d327664e8c5718aa218c6e38c93109d315e43a8c5510aa217a62acdc7109621246318dc9991e20ba6e3cc8f192220d2647cc8f1b8e372462a8c571b8a31826e4cc671001371e6dc88109b8b371436587cf06e21f426e2c6d51b8a1b2c3e8836f0f9d371636787d100721f3a6e1c983186a26126e0c9bd186626fa6b0ca7d1ac229ea6d5cadd0c9a2b7a692cd251612367c5834d258db634945848dab160d349669286de99172ca461e8b2a98eb2cc461f8b329927324441c8c931b72317440a4c91992231d46338c8a98eb36e44094c678ff6319c36480630ff9311645a8c450da6111c45b4dbf8db236fc4d889af18ea07d436e4dbf8daa26bc29389b09b7b06343684dbb8dbe346433c4db9901631044064db78d021b7a603cc2f1841303636d8c0d180e18126dac4bf097a331a5f0cac1055a2b0a6bcc6cf08d635e45f08c229b671b2c5f48bef07a12fe60a486e89af31b3c6bc8bf908d536c636784fb080e35e26d7c1930da136b631d87670c8136ae1838da99b3e1b6a6d3c2fb0dbd369636f86a50be619e26d1c5e90bd6307a6d0c4530d99314e62984370da5367e347830b0dbd367638281769b37065c05681789b330c3c0cd81749b2f053c0284d958db60b1412f827a9b271b6c12c827d1b230a5414b8c209b1f02040418c1c9b1b09b41358c1c9b1715bc2ba8c229b131b5c2be87710afd2f9e36583d317ce0f3a6c3c5790dad361630386da9a031b642c88d010b0d360e0cc8c209b0301840444d7f958218a45614d7d8c8e18ea6bdc1730dfe05da6bcc4670d9d35de36d8297015e0a026bac0e119ad35ce1478715051135c624684890dd535be24584910dd52e365c68c209adb1a9435486dd19d21b426b5c02b0d9635ac2e886d89ad71b242e083af0b5d35a61d785b49acf0ec42d54d25960e2c2469286930dad359626484c50dd5358e48884a7095219ea6b0c5d30db1357e2d1859d184535762ff863a9ab717dc2fa8c1e9a97175c6a54d5991e2241a6abc93b033a24f26aac6d90d4a14842c8874d0b15354e2c086d699ff14943358cfe9aa316443a7858e9a9f06c43694d4d87ee0fc26a5c5030d7d35265788c3915e5351e39281b09a032fa46804d158da6075468a4d4595822b0c315862d1845350e36c85d119a9310662086ca9a83288c51a4d3f885e199c31e4d3d950e30dc5444d3b8cce190a69acb131a6934e639a82fc9a6f12dc3684c3b98762c7269acc3b163534b669686d69a67177436c4d3183de146436d4d2f8daa0b441084d2d846e1cbc11c4d2b88e611dc3754d279872349a694cac105322b0a693c2c305220b2c1734d25960e0c545844d238abe1d242ae4d218b3e1baa61dcb1718762c6268dcd1b0d95347e16886dc9a1b17046864d1d8da21b6467386a9181612cc5fd8c229a370f3c3a883d09a3312942518c1e9a2f1b642e6858e9a2b1b4c0b28cf89a2710bc3214d11825a1b3a687c6d1096e1db42574d0d875e342e2ea85ac98e731cc36e4d0997de308a683c6cd08a21d842274d058d3a1a8c3754d0384fe1cbc1404d01982a308a67fc5570da9)) (q (ReplayFast.packedGroup 6 0x1b24017809d1ce139563668e530e1e39526eccdd905a23a9a7aec0a1013e1ba27adce0b0ec63a827acc0e7183935e67538e8d181235e25f7cbef17e230d27abc35918853d560168d809ea7180c36f82690bf21b727a8c0a7017e3a22608ce43182236127a7c50f1d613d36312862718453d2e3468e20988f311c3644d818d9207246c04f498dbe0c240af8da69e8f1b5c18480591d653d1605e8e889e87099c1328c1c9e8304c409a8c209e7f01847594f3d86060c026b9cd730db9374621a8dd09e77093c2e286d69e731d143648c550b8616ec73980610dad3cde2f785f1183d333e2f7851f1d6130f62df8c3d09d6333a79ac6c91cea1c047384f338d92025c798c05d1d453cbe5518ab498cf2a5c5398c669e5b294c5324f2b94522912794ca29147d31165038a1a9dbf276c4f84dc193b627da6e1cdc31b813b9e4a08954996325044ad4caf9dba24aa655c91512553b9648a8930992f325c4834ca7994e238a6dfc8c911c53bb665388dc9de3232446e4eef9dde3bc452a4eef9dd63bbc5204eeb9dd63bb45154eeb9dd23bac50e4ee99bc63ba45044de39bc636fc4f94de39bc63b946558caf134d378e6f189dc9dcb3b946588ee712d93b967718ee512ad3b8e7708ee312853b8676e8ee112593b7676e8edf122d3b7664b8edd1211325e64f8c9711e5327e6538c9f11bd31ae6138b51197231aa653cca7188a232a6f2c47b027e3792793c5df06ed3bde35a84189a4b1ae431b4c8b8d72169a6d5c25100d5323e172803c993b32746474db9993a216c6dc8dab10dd329e64e8ca719162172779cef31a4935266a48ef69e4b3bcc77b4f23957a2b3a790cabf15993c7e55e8acc9e3b2a745574f1b953a2ab278cca6b18953c5e5258a609e2b293452f4f139496297a788ca23146d3c3e4fe8a129e1b27fc5094f0b93fe2852784cc9913cd31c64b08c709e0f258c6384f0592722532781c93712993c0649c894e9dff243c4904dc79b8e23fa77ecdc711f9323e42d8ca6993b32746478830993b20b44234cb7964232da64dcb1f196d32965908b24995b2c7c5924efb9df6239a62bcefb11c9371e77d8dc711d132a665488cc9df73bec62b8cad194a326c64e88949df732a44684ef99952233a65bcb23196d30ee58a8c3a9a4b2c146924ef7960634926fccb011bf13bd657f8df89a932b6c6a44ef395b235226e2cad71b89358656a8dc4990f2b4c6434c4b94f2312a644ca77191134f653a8d3d1ac22a0269ecd3d15193bc651e8eef944e3bb650c8eeb940a3ba64f78dbf9bc6276264cc9ad193132864d58ca0994726a46514dc1934a32aa6f1ccaf1bc637044d18dbf136537066e089c09bc7272c4e64c7192e631c265ac971196932ce4b78cb29b8725ac6584caf9dce32bc6e189691bc625e26e1cdc3130d3b9e4a98ee5927e3b8e4948ee192263b7e4828edd91de325e46d8c9f988a231a653c86d1b7131166d58c45194e327c446886b192d311662288b89b572164645c82d108532363e08c8c98eb1efc6464cb7996e31d46458b2e98eb31d459b4cb7996e36ac6458b2c9b5731d459a4d499a922bbc6d58ae49a93352457c4dc59b8a2bb46d58ae29b8b352457b4c87990e2bac6d58ae0990f352457a4c4b989635845424c4b9a7a2a42644cc891ac22a0a644cd3d151d319e6338d6114fd319e69e8a8a993332646338dbf1375319e6e089c89933272c4ea4ca1994232646df89b8993337044e34ca19396274a651cca3194236fc4db4ca19b822712651c9cb13a132ae6558ca31b7e26d2651cdc1138532ae4e589ce98e331c46558de3130132ae6e1898e996b32d46558de312fd32ae6e1898c996732cc6558de312f932ae6e1898a996332c46558de312f532ae6e18988995332a46558c9b1122328a654cc45117936e66dc8ca9194232644474db9988a22ea646cc8d1b72319c6448c4b190e3712699cd330d953b6e36980eb18c53b66613805500a1376e36984f71bb5366e614825b015202926cec197015a36746cd4d4d985235326cbcc271b2d3b5e61480f1017e029261fcc3f0d7d352e61f8d4a99ff33fc36a4ed58d4a1b7435486ab19c61b4263dcc7b0d993b4e64a81dc9da31b4c0df8cda997f30a465f4cc5998a1b7a767c5ab0eaa16ca766c6d31a9e1c6c0da4ecb8dbe0bfc39482f89ac7358c36f4c0b98161b62681cd030db5348e69186d49d9330bc03f4ec785fa1b7a762c2f50dbd3b0e17f86de9d830a1436e4ebf896a1b4275ec4b10da13aee25986d09d7312bc3684c35986a141275bc46d0d9d3ad622c86cc9d6708cc36b4eb19856142a757c6090db53ab631086dc9d57188c36e4ea98c3e1b72753c5570da93a9661e83309d4702343644ea189ba1b4a74fc58f0db13a762c486d89d37164436c4e998af61b5a641cc4d19053a5e62086c500d13a5661581e69d2730b41c44e918abe1b52747c55d0da93a362ac86d49d1709ec36d4e8998520292743c2310dad3a1611a86d69d0708dc36b4e8184761b5a73fcc3704a539f611c86d69cf730c42134e79984e014273bc0870d9139d604886c89ce702243644e7181161b22737c08f0d9139b661280289cd704a43674e6985061b6a733c2790db5399613e86da9cc70a0436d4e61850e1b7272fc28f0db9397614686dc9cb70a2c36e4e599862037272bc1250d9d395608c86cc9ca7) (q (ReplayFast.packedGroup 6 0x30b4611506b8a423ac268fcccf0a42347c36a50698bde3d3a832c52120c9419e05381c902e141962918ec0a0c7197c7f15061839e05c2609c5210a46397a7f5c6db183e3cdc7f54bdd8aa22f746098c229c2f0edc70b505f8d4e38a2709ce7316fa39c2729c8eb11da04fc0a38c209c0338045c88e529c1f1b2c707874b1c2541762e085ac972705c45c981749c771b341fe86491c75374e01c8dd30da93d265c18b7d02dd416e36f905b04da3d246c6505b8dbe0c247638ec302ba32e27a4ccb91e91416629381f50da9415e42a8c9ca0ab0c247594c678baa0eec2d44f198d9e02e40988e6a9de71b5432c8565197537d66fa8ef29f473e8c78c4f859f0a3e8c6334c879bea321a69ecfa31a793be66f88ef89b873e846e14ca39f42328a771cdf1191a3b8c4ad4ca19f423282784cfa11e11315e6f88c56995337c46544ca7991a37c46534efb9be23bea775cc8d1f4237c47758a3e9bc737c47d08c8d1bc532be6f88c8d195d3b866f88c8d1dc13ba66468df11f423ba450d4eed991a37c47765053991a37c47718954992f37c46468c96993f37c46468c9e993b37c46468c9c9dbb37c46468edd12613bfe77e8efe9e4b37d47924d499bea35226e2cdf51b8935866fa8d609e3b3e1478e4f1b9f0a3c6a644cfa31911312e7d18a6d189541467c28a98a09f3e1454d4d318a2e34c436b504d81823a22825c3b70b51412636d8c211b2207b473250479c022dbc726504581e203cc60e50439f4a1b62820c6dd207f030c723503d81fa03fc60e503b9aae252281cc4d309a2308a81bcba9184140d636a836d0cd63a9a819c93b035224f2818c6d700c20c4c743502f8dbe127c3548e28a05b1b4c0df8ecca0571b4c0728c62a05321a41ec8866a04f33bc1fe8178a04b1b4c07a902383aa386a810c6cd06ae13a471d501f991a37c464f8d59192e37f446c501d8bce38927e0cfc10db1406e02d819902f1406636781d50186373a7dbc3131f6d405e24b84990da2059c80ac1d519d9404e4fa89d713bd40464758fc509161b32806cc3b1dea34d4806500f9d721da46ee4fa78c963e326e3c4bf07263af2805c62905521b7263ac6470c813bf66f88efd18ea235c7e7900b1b8d31d662b8dc69f9f3f144614f8595263d4c54a4df1911233bc4454df59bea1b546f886dd15d23e147f24c8d991a3f3c364835f18e93e867d08fa70dad3e8e5388a6f1f46171c364500d964e32da805cca91df540265bc8b771d45401e16882c0a00b0ee41b48f56a0071b2404181c1005a39ca800cdfd11893ffe1688ec09ffb1b3401682c5016638025efc0e917bd3fee6048c131d3d35ae0198d6b1cd93fe6319863118453fde17082d30c793fd6125824d0dd13fce07a80f70c753fc62e18ece9fdf1b247aa8fac9887307c62883b906d2310a7f6c2e105a619027f5c50f1b093fa61db83b9183d3a766098c091d393e2e3668475085e3e2a66ecc1f1ab6102c66e4fe78bce1a0a5e7c6a90d663b0a5edc6cd183e31841fa8bda97bf00b47364bd797ae2f7c7084bd197a22f3c70a4bd59c322f5470a4fe58cce1b3a7f1c64b1a25341e366865107fa341a7f0c6d50cce0db47534fdf8d9e00dc36782dd018603cc6364c7b8d9a10bc63d4d1b8d960e7468d4fdd87ba0f6c3754fdb973230827cdcf9b0aa13f6610c8c209faf0c7c1804c7b8d9a11c41fd8c7b0e8e3ad273cc0671cf12f4e36981d517a53f562388c229fa71b643548be5873a38ba7dbc0611f6d2fae5f58be51c213f4655b8ac49b7323ac09e88ec98bf24ec265893c99e33e041868cf09a4b349420b4c9d993a317c6dc4fcf98ea31546464fcd93be27d27e5c8eb090e23b27e4cac10c662b0a7e3cea316da39ca7e2c8eb027223b2748ce910da92fa636c8be90da13dc636a85671ee13f0e36e8c930e6239727e0c595072a38c27dfcaa5156d3ef62668c229f7723ac23f88ec9f73244448c4fb7816605c27dac93b099a24f27d9c0b31cc52fee75d8bfb1bb9361e325863a97db354c5f68d869f630b843674faf82c2058c60e4fad82aa055c60e4cbb8daa3a343b98cba9f570d947464d3f8c9634fa7d4c8eb08f623b27d3c99f1a6226827d2c6a506421b727d1ca6f1e7629c27d0c99f0a2e26825f4c3971c622fc475d4f8185263e0274dce9b17d238ba7cfc1c303761ba27cec3f31c953e4e25d8f929f371d1c2a74f9990d2219c7cbc097013a30827cace4b183d3e4e26086ea9f2328c47c7ca4714b539e60298e789ee70e6c60f4bd381ea33e25eccbd917a638427c4c6cd1f121b347b986d297b738ec5ed8e3c9f1b318431d4f719ee21b527c5ce071f131d5c6d04e918a4a19747484f8798ca30827c2cae705c22ba27c1c6651c553e0614886e89eff147c28785e91d613df625f8c229edf3dbc36e4f7b8c9610bc32f863c9ef310a42168c1e9eef24644974f75891e38fa7b9ce3f1c8207146298cd69ee33dc43b986d506ce199c65d4f718daa0d9c3338e8c9a4714fc6914cff86da33fa684c6d90d960e747188c0b1a1238627b7c291059a39727b5c6cb0bb23daa7b6c6d91982308c28e8e9a9ed71b2c1ce836d1c292ffe6c28bff1c713da63698cf90e3238725eec54917ba15427b3c6df02b23d961848e1e9c2f0e6470b4f63885e110c63186cc9ec31b4c0dd81d319ad36a618b8da89bef1b5c34d8df69ebf) (ReplayFast.packedGroup 6 0x3782642d059180a32128b9cc4d21ae186c7e1517189860684368516f83520694610516d8886038c367516b920245a4481503b8da2249c499903aa2d3056c36984a102a61b425b8cb711841458683f8ab89eb303bc7ac4d9d9b3a45828b3cedf22cb3b9c6e15163876617042d651619b06308402f8178a2bf24ec0cf893ca2bb09741828fb2a2b70754369515990d2219c1f483e70dd53e0e2eb8f82a2af3ac460f4daf9b0636ba82bd0571c0b38143655155923624bc725515386da17642b051518b763b3a8a7d0db13f13ece36d82c51f65453605990fea2971b6c3238e38a2931b5c2dd8d529daf3d0c76b51478da606f4369815918b54516659894512b1450e17982ef1a9d45065cb8c20a27f3fa48564cdb8da606f466d5139a27238a289ec0c11b3532ce77d8cb29b873bec6e14cb59df632d2783cefb1e0d31c677d8c709bc73bec6f14ee99df63ba289dc6db062602cc73387391d1544e63b58e24a26f31347305135875e17042da51339b523892898c5f3222319743204d678b82359c88885aaa25f1b4c1978bd2a25b1b240178f34a12f199c84b4ce199c21b7a895c0b3037a3eb402c8170a18b17ac8624fb9929237846f78fb8a2530c4c0b851279b521a340b85125a0fa402c6104bd38da640943838bd29edb23ac24788ec9c97355c4a25073a01641ca7b5cf6b09f61b2a7ffc4fb081a12e27eccfe918e541b65608ac30c5a41b2624ca01140631247ec4eb59d6a1d1c71e4cbf997e3ffc7254fc19f823db2891c4e309ca1baa890cc33184541ce83e90729fff1b746268ffe9f2b2eec5df842907ee101c7ca511f83360654374511da1b21974671511b8da603dc68a5119844a1b5c36591178b763b3a88ac6450cae190a889c49b093a307a6c5ca011b16280a888c3b318d1443688686dca21f0ee4873510d85ba338a885c19900b64302674c6cf03aa03d46744f018dbe179c780510989823af277dc9671a3e259278ecf1d1df63ec44704efb9df623e27d8c8eb11da236439088d6a0db2b048368ac2a1b343647d886d50cba1b727cacf371f29441e71387771b0944161ef83e51845440e2b482190da944060a68263209943fe03081c902e243f6391816ea1f70e745ea4ce38dba0c7c67150f98bc2197c32386429ecb1b7c65c8f649d5f1b6c757876f1c8543de6108d8300be2dde8588b8116ee3b2267dc6410eca18e26a3c6d31a8e33ea87ad0410b5143ce64a81d51d7543c652b8a591bda28ec79450ef8cce344a876c6d3037e363c6a74d218b3234826e9cdd30d95416682c86d89d531b74206865f1d5143ae0308170a1d305dc3828178a1cf17442d450e59276069449e4ea586223a92780c68b19453e363248f8c9e0b3c14780893b127a24cc493872b1249438e2c185a8a1c31b6c3468d84a1bf16ec2da4c199b0a30647224ca38dbe38843b68e24a02b1b4c07a9014a09f02ac76b4dd59baa1b727d1cfa3209d312e625904e9e37312c78d4cb39966328a62bcc5711f13c7677d88faa09f413c78e4c99a09e2aaa650cca11f4232644f450dd9942279286dcca113c543667d886dd0cbe0b8c36750d78db21acc19086d09f630b7c36a866f1f6141061de86ca9a3f072c36681cf09da1b22601cc031a3d417e36f815b20bd385e1c78e169e7f1b5c1898f3e987f199461f4fa58d521b443528fa5208140162169004a03b407436f4dc79b8e1b427b1c43d1ec53d4606f8f509baf1b7418f8dd698d72d2c6354cdd97863372836c2b120d9386e70d86d297bf020c5ef4f5b9eb61b4a808d01111d936fe77c8dbea1ab325427a8cd69e633cc4364500fa01e1b42869c6a51c4943463548e22a19f12647104e959b1a3a52866c68b0dbd432e29286dc9aa3354436c4c8994d23222864cc691c51431e2f3868b1c4943161fc8e4aa18717cc36f50bd8d5e42f436e4f9d88023e727ebc1651fad43060ac90bf837e05d285ec6b30d523b2c12b86de99bb2efc5dd849319b942ee6d18daca1733e8c78d50b79afe1b7285ad0a921461ba2859cc9f192e35647e288d6a15f42bc36c8ded0dad374e6e9836f0d9d2dde5bb8b7b02e934f652b9051a0a2299c69e4d6f91d635bc4764b8197022e1c0ba50b196fa2e0c0ba4fd588ea3f52857ca4f04922942814cb5f16ba3e6436490290d9542b62ea85a8a15716a42e686d8a14728048518a02a153280c500821d214f377c36a50a594021ccc50150a38ad2088436a4f2d9e5a3e12850c6e9059e04dc6684e8d8daa17541b68e8ca13f1b441cb84cd213b3aec3ae8ebca1371b7414b80bb1f85426607280e91839425e6288638a12b3e0404a809b1b21424e0b88b7f02ed424636889251bde423e4978944a11b0c4c030817aa1171754365508998fa1d4c67b50878b661d4c2d44c3f8a0630fa6c1c1971b0542167608ba51cb9420e3688bd517f634226f5c93b127a37ac26786ea99f30eec6394de192963784492892e9c37386c3838cf898e717442d44e6d983a363c7364c5f98be3ed46115039927640e449e5059a0b231ca840c141028a1ba2836c299055e1b74610862b20d941fe8278aa8a0fb0a9c31486dca0f70f041df8c1ea0f31b5c0f68e80a0ef33bc7134b8d9c9a411c5c64e818dae3a043808e84a0eb170c2d55071a0e21b6a623c063188d41ce7fc8c2d184141c675787591c7141be0558170a0db)))) (q (q (ReplayFast.packedGroup 6 0x3c4a922cbd51a11490e6c1821b223d49067a0812ea463347c918523f88ea390291ec1f1184148ee1ce86d096ef360c5bb8c20a1a31b7c24f90d0a473360c04d911ea46f04ec6104ba197562e8291ac09b184148ce152829f0dd12e865d08e60a46343f483050c7a18e1b7a917c6e9223e071c0ba4b95972a05ba600c5d1077616a27e8c6dd156634a47e84c91834e068c6104f5182ba3d4276cc15f1db12e9e5d08ba719212dde02d8b7697fb2ff46008eb89ca3026c728522d9ba638527c8d0db1f2136f6368831f018636f281fc6d1063e40fa847c919211e46ca915c4f518b93326664906a9af71b6c0588d7b1736398a914c6dd01720a5c7e15227832e02c46bd5225928a32d28b7c4cb224245ba909d0db24253e464fc8f909d770e7475d522397023082910ca0f2329414e8298caf1bde459290fcfb52066472a617cc49185e362a8c7c51f231d48761ce8e309c57173c35684fd1c55354e7d690eca37f277c8df4cb7880639ea8bad175196d3dae8208f6a97bb42bc7964cff8daa176467f50358daa14942ec9034980f32c46038ee297db2fb45ee8d52993743744fc4f91941e3e428f4d1e91b1534de3a78d36a203039c880508ba082422c2d84cad995a326a848d0912365486e434910510cd486639d8e1ea42f44146e98e10a42b3274778521393f248465079198a41f28e479450238da60384811520d9fd23daa6fbc30900c205d27aec8691eba219a788c9d71e2139d673a8e711e6a311c6fb51db9222246477291da9be31ab46f8520b91d6050c4764f119b8247248cd8ddf13da3b7a829c9111dc245948c690529943165474f51cba39623aa839cac120e62b0a7cac6a91fcd32364758c8d11d93b5e0b48b511dad44ae5a98b4b22552f0e5e184a31f29413e12d8155209d3c1e7838ca098e331c46504f099e0e3c22652cc711e1145d68ba8ca4995b45d46565195a32a3c42904d195146546668ca8a3098af315c8cc4f1d9e3a466265ac95f1969465e47b91969b87370c36f4ec39d861b7a8c7d18f0da9481e364802f013a39d28c4c5d10d95431624990c49f07140c7c1515da2ba1b6a7cec4291f3932066e98c80a3df47bc8c4517b970e45ea6e1c30919723b2a773cee71b85481618490fea3cf21a443391e71f31414e8298dc2a40736f45bd8e46a2ab251465851efa3de4552659ca3914853b8e7718cb2a4031b6c32385151b0947fe2dd91fd8ba216ba761c30319723b0a8c9c6d50a4a464a8fdc3b10766307a8fcc5cd210d47de2b383670ac147d66ac8ee49dcf32bc6ab8ee6a3e716ec2d94d698ba235a2754c6dd0d5e14842fa8ea8a3e31b44357839d09f610348074f91a32a3e44644519b941a466a8cfc43d233d47be60389449fc31b542ea8fe0a3db3df475d51c790d2219c8e38f989cd31b6c734870f1cc947ae2db85cb0b6547a66188c48980f37bc49351e3a3c6370a6a2cac11586351415882af180d479e6199104a3cb42646a74e4b9c961b4264ccc991571478e6fc8ee6a3c31b4c6c78c62a3bf27d48e451dd90d2028443351dba312355c4a251d9805a307286fc5d51fd2437a8ebc099212939660d28e5899b7075466d51d592ba32d28e9cac1224a2b0a8e8c8f5232d473e31e87790c714736072913ca397379447651c99416466a8e3cc31220947167788d58a38705740af8c1ca38316ec7674c4582e61c340ba4d359ab2246a6fccd591955321e6438df91a69459e8b38c44a37f27d452191bd9416466c51651bb985634628dccfa11866317a8dbc8eb11da394c6178c8ca313246c8c4500da0fe2bf48065189924a42444979188a36b290c69e51b392b232ca8d8cd59123624ba8d7cd8302f5403655c8ac91ac2403263fcdd318fd46b62f08c74a3572b048c58ac2a323464436d51a99dbe31128d3d041215a1b2a71bc4eb1c6d46962498495183d468e1ca8d42a34334ac65e5171927645c449e505f82b2052c82f86d09f831b642ec8fc0a33f13cc270519d992a386a777c8d71dde1b3a862c43b080e4312777ceed1ddd30ee6e2900c9ddf3564800916a9be3176c7154c8d88f611fc6115101814e4402821d043063e38927d0c93b22de24f27c2cc2f184536c6367836d1b613bd677a8d34a1670ebc702c5d10b6145ae8b58e0521653bee50b8e0522d63bec7c28fa1191a37c47778a64a03f45ac702901e988b285c6224ee39c0a45ac7714f11942e3c426a0ca171a81329e7028ca69dd7285c702916b1df63baa657ce0522d632ba770ce0522d63b82776ce051dd9414e702916b20a5325e702916b192d327e7028c9e993b381464e4d59a2d6356276ed16b1c0a3b7277fd16b1dfd3bf68b58efd121e248a8bad175187534d68ba8d34a337285c50f5199a2d624328cbd16b1215465650b8a20a3271b542ec836b1d4d3b0e36f8ec30e4e387a7bec4bd1ef9464605983051d15463e2ec8fe09dd30ed42704de3a2d6285c7028de3188a4294774500da2ea3524806518d9aae24928c5d125185e3fe28c4c947122232aa893d185224d461e32484350c75461634580610dad460e8928e609af30db45f38d78a30317cc6fd4cb1996232ca867c6df0d1a433a8bfc0ab225145f632385e70c7545ee5d69179973630828a4c515229145de0599128a14b27ac85289eca2eb1b648ba86dd161e1ac45885175961e435c5884de1926a) (q (ReplayFast.packedGroup 6 0x2b472c4f0b9e163c3485289f8a2a714948a952e99a6207b489b86da9de3415c77852e7887a376a725ce4b23654b960ac86d298131b547f0866718123a32971c8e123a138e671c86daa26701840ba8df72265489e18992269dbb2d7c5b08b5b0db60c0c76e4ead830a05fc0974fd784ae3f5a700c1d103ae1ba2883d1070db5384e0a484790d9939c67388e131c013aae36e8eab0efa3ab2970c6670c794b7e2e6851f1c5d2f465de86cb09f6310c2e88bd0a5bb146c2869156a39f199c8e752db89f60e7480752d99266252296bcda3180d4b5627885030dd5467616e919ca5a7410436c86cb0ba216a28efc6d513d6377c8ef52d18dbe05949604c5d8d9613ec62e52cfa5921b62966c8eb11da11f424086eaa0ef41dc36d4f859eda3e12965c6470c8541de67790770ef63912964cc010d954b1e01a8135025d4b1636880c316d240fc6de8b7b25414a2e94586dea48b1b2c27a839d24894b0e1ce85d118152fee36884f5073a2fea960c6df063e34e295fc139090e1b3295ed06b183d4aee527824114a149ce7a09272a5731b544f68c491e1d38e671c875b1c894ade3238c6ea52f4a5c36f4b759e862dd46de5267a4ce294295ac26f04e205c2959d1f90db1411e6d483031c41424e8499046a5631b440618dd4a09b02ac8265007840e401a8b8d17122c940e62e18ecea2e345c481c52af9fd216b2956ce5d21ae38a28e1c6c90d9a2d5c5ad802f1c0244b2752c24d1d492d560558b5523860c148494b718d960db46d9519d818639828afcc251f5940e66f790390da230b48af8c209b7336e48ce900e97332e645b852ab8dbe435c3578ec702ca1b426e7c6cf1b9e1bf4688525d8db20e74357925ca5534aa46308c6ea55317d43204e498dbe0c7436f832b02ca3b1a5bccb79170639227c2cfcb1f0a394a953c63b254b412c634515b885e314c21a86cf22b633b294bc5e7252d4a8e7018c2d1f0d4a868a080b9184144d62ea9134a53f17348f95299a5321b7a94ed0d70d5234e294dc06124d14a6679b92978d1a388294ac6550cc63e4a7d5c6d50ace3eaa949c1ed18ca3a1a948c6df0606095c92a528f8dba0c7c12b909aa51b1b4c84c8c62a4771b2c64a81d524763852762d1691d894a2e35290d30ed638a2944c6d3037e3eb46765287a0a2483e9078a5897a30e745e84ec585e238a2893c06102e2449c1848e249b4f410426a8ceca4331b7c90c8da69dbb1b6c12b8fdb8db630846c88fdaa4f349e42a84fb783923eda777d0571ddd45ae0a581bf2035407e80f916b0d99467e24f919ea1af435c36e86b10db1486e5e58bc924361b2a6accd571f6a1b4262bcc5711d63c7465488c511861c7c4764ee19dc2356264bcc971db9498e64b926299932f04664506b8bca41aa928d2510db548ae91586caa293452436b4d398dbe34e4762509da13a1b4269bc6d11a6e3afa8b7c4cd22dd37c627f8df09daf2d3476b4f879f0e293a869d0d30dbd4a165ad8b571ca547165b08b5d1ca53ade626811d1d6d393662a8e72a08f398c8238e4c96d7179c9374e359c6a2dac71950cf8bce433a79fc1eb1e7d496692c86de97cb1b643578be4986330c47015283a5061b5a777ceef238945066e78b6922814a0e18481510dae01847598e8317262ea45bb52818d923f1c9274d958db60c4c36d81eb1b2930ee5628afb187549fe36e8e5f0e2e396a93ed09524f93a961638ea4a3af1b6c2f38e2c9fb707b473450fd81660c4c87e91769f0f29448578f86a08f411c7ed5095a12a475c0498d90a4fb44b47988d90a4f704140818e7299a332546e98cd0a4f31d142a651938daa19748c94e6583d63992938d2710db9449636d8e451d62449482c8e6096d3373c5b48c6ca4ef0eec2ea85a898df31bc31e50d1a1a21b7a817c5e7230d36be6d786d0a1a343443bd902ea4eb3cdc36f4e959d2a3072939cc1d208a00dc097527183e24432622c05f1889361e21a8d869c5b36a41848e2ca4df191c6d6526d81d610fc36951c591ae1b3c36688c31bfa4712875c1bf06120564875526b94a2293c27384eb24cd49a60ac83091725499e2cd85a10dd541ae287906aa2a719ac8a9525fa4be1b2a77dc5e30db53cb632f85f31fc53bae7758f2d1df649966f68a24a4a71b749298c20a4c73b748d950ef98d2192c8774d238b9a33dc28f8d231d61498652c9050a4bf0cbc3698c010db1432e36a82d3219549762e88cd8a4b734c40f58d850ca21b6a88fc215223d48de3468f370d0536e636884f5201d365636d80b31b29495692a86dea26f191c2a44c6f8efa18ea92bd2570ad631ba742c6c900ba092c04a8e769aeb1b4c0e08d749f73246481d89351f713a9e36a85cd0a4a3a9a5bfcb8716fe3a128fec3af23f947be60f8fe91ead3b7682b8ef911c2474448d8edd23de3562704ce09226d301e324863a9dc33b84603521d8db2174490e4e5391d623b472986cd1bfa1b3c6dc9236a4b3127c7144e019caa38045b84d698b8235a2658cc610c8546368b4902c9dc7439c3654ffd8d9a07247fe51db8dbe0cbc7b34d59a0ae3be447091d11de235648ed89111dc23b8c8c68cb0a1cb43948f352579f2615b46375255863e33aa929cd9103e2397a928c0b1052e3992927d22716ed49362dd8ecea497302c7be4fa59f4a1b62922c5d12489492636f8e211c4a45a47d252479a82) (ReplayFast.packedGroup 6 0x36fc80f52dfa5be1b62826c25b209936fe82b8dbea35f054418291aea7031b7416e9380992741646494ca7994e474265dc59d238d331e36a8cc719753c566a08f14a21b1b74132910ca6ef380c2419376a3bf275c8ef4e8f8daa17647474ea79d4e1b529d3c5cd0a3e15829d0d3a1053a3e627adc3bb09ea3d6a9d2cf7f183d4426368869f22113dd6366835b1ee94e8e36e8f43221a307288ed395186148ae36583bb2455366e0b48d9a99771b5465d8e8f20b244729d0cf9905463d725bccb791e614cc677e9330a73f170c685521393ae1b544f58ddf24254d669ac9164a3bf277c8ef512195822b0c7e482a923cd478e49291e29f973f2c7b691209afb17a46be539d925e36fc9c78d34a7372f2c9cb91c6a73324f497f893aa72f2d845af8c48a72b2f145e38d8a97972f2c5e68d8aa7272d5c5ac8c489b5736ac0f05121a242394a9c8cc4923514e3e8e291e6a6233bc46fc9310a71b380c69e5241a40649029adc6cd11863f2c9ad538ba3ea4da29c4d19b14594d3e470934ea70f193c6d0536b924e4dac3685385944a4842904d1c924113bde77b8374a67b170499e53838c8e368c31d5381a452494a9bbd3771c053e563468f94a6ff326c809537d949e091c528535793be4d5a9b5cd3526d54dee69a91f4a6f309147295377890a499a9abd34126ad4dd61fd8eb4a6e74b3c4a853718b8616ca7d2c6d11b063e929b7cf5322da0af431c4ffd8c9a18f27acc6cd183a3d647fe536d8c9a0b146d651998da2249c6ab91e2a6a34d445525013a0264662847cd57211d4dae49793699aae4512828c91126a943c687890509f170d6c7c5536786360c6437453258dba0b44992505580c24152753c65d1d4d4d968148e52a6c7111431d5361a65624447dc533f93be4cfa9afc3af18e5429e36c85d917c937064f08dc0a41f325470e5191858a4642878d0f1241d2e5636e8e610e76396a5cdcb9b172938de32886990b7e38da7a5cf4b0dbd38763698ced0e3a3872667c50f199d49b662980fb0d9a49b43674c499892429a9aed05725e623129add2151bf131160cc8c449e17235c78553599f0a37e29abd211233242944fa4b6796de2d9c72b4c07980e1b6a6c3c1c9037e1b346c386d29ca31b4c0ea80811da1465e1dd90e6a167170485951838c26460a82bd05723a2465c7d88ef09e833d047288c20a6ab47d48a291b326a7355c9a25351a0a24a8c52b534fa3a23f3c64e534d9bf23f3c655527f8dba0b4493f4ca18db20e54650522d9bd248b288fd11f043e360a921d1d525f5447e88f9242a0773abc81d534b8dbe0cbc9685349863e054498553478b9a16a273dd2ff1cf54d164928df89c170d742e0854aa63f1b4c98f849f1c154ab636e80c31bae4ab29a1c43d1c15327664e91d1232e3ec490a4f0ba65e23848cb92f3118a48525f6cdbf1a6a23146fe8bed11854bc677f92f0a66f3b947578f0526564cda958d2b10db9329e9978ca6a33328448cc5209942248228caca112329437686e8f0aa68343744fd50dba1b63c2a99fd0db13f532d64a38cb4a367251c8d94c5798ae2472770cc57123d3bf662b8efc9e3b3c7448e4eaf9e3a247a772cf1d1df9407e80f8ee49957407c6554dbfa03e246a82bd0571b7d3be682b8ef8993b32746df4d239a461b5296ed2dd183d2e965d286d0a48b491436c52c5a58a1b3a950d2a10d9d4c0698086dea27b426489e51e5a3ca1b4a838d0711d5d4a4e94986d6992f325c7705315a62a1b62975cb5d25d54b0e96186d8a09b053482652ab8d4a4aaa752c1cd1d49369e8b48da6a19f433c36f4d9b81be366a664cbbd199144e689c86de9d8b3d4c7624b55969a2d5299ec5d10b694cee0ea8ed0a67317047674e8d8daa199c74652f19e0a4bc297ac1c125e94cde8ea8c70a5e34bc46385335885e4cce325863aa6631b444938d571e054cbe64e8ef89ba3179c6e8532d8da2249c6ab92d8a6571b444928def25b13ffe1ce86af1ffd4ca662b89111dfa2474782532796be2d845ad90d70d5e494a992c6dd04aa3c32991c65d2359366e05f8d9a9d6b3ad436653218d923cec751531d80c20c2498e531f87761b2a98ec15d20cd438636d864721c14c6e0309066a1e33cac8784e659cca1b6a98cc4e718694c5e5af8b57037e360c02d814b1be5385e8898e169ecf1b7c65c8f669fcb0e547ea511da23a3f9297ed2fd0dbd4c561ce85d11c5d4c4e1ad8da0a11b02c46c1908ca623355c8b2520f944a3cac907530f89aa16aa96dd2db0da14c365608ac30c6241f447588ed250a3e148d586cd08fe2fb67e286ce97ff2ffc5f6512980c244a2985c3091dbf497c1308300a33747248cd90a51dbd46e69428f6d23713e261ad8f8899cf1b4427d840719cd4c2698386d8a21b1b740f9910ca60f1b2c2e88c5ca0e31b6c1fb90710a1e307a982cd5f0db144f67d7913d18394c0e0308d98a6031aa468c8e28a5ff132c0ce86d0a5fb098496052fb9e16275c86d52f9842e447a75dc6a91d754bde2f9905ea5eb03ac6a34c4f989e0cbc76d4ddda1ae3772973d2e70da54bce36788d71bfa4b8a978cfb923a94bbe86b82eb1c5147960de91e4a5db175482552eb96ae2d7c87b4eef9dde32aa618cc311f0d2e9636786dd1bae338c5d292c4a4cf499c5274f0d8dba07c414a927e9e8f1b5c1138f469ea3099c7a84e598262))) (q (ReplayFast.packedGroup 6 0x4ee436990790dae4f041138225208a1b7436c8db9253a099c8764db9a0f21b2c9dc86d30dae4f041138225208a386c0ea86d9073a36e462693310dba0b7498a9059172a413c9dc86d90ba23cf490e93b90da6386c0ea86d9073a36e436d86cd0c920ff464a85d11a3e2f5c8f68495092616a41dc8fe925be368c2878e3917fa3fe46d9846119063bdc6404f3d9a9e41042d453c38da2075488693c31b1e40b2827c6d7278241e436e93b90da6089c1129045209e06fc369504f9a9e413c6c753c1a7821b6c83c86d90dae1b747ca830924314f069dc86d320f24f0470d81d303b6075436c86cb073a1b5c2e893310dba0b7412b83031e7a4a7470f83191b72125c7e98c4d249641646168b95179e0a447fa53c18db21b2c36b90790dba4ee49e086db1f2a0c2490c53c18da6038436680f501e603c407b86d70ba24f04887864b254a18ea83cd3b902b21b4a9b2cdf926ca4d329d7cfe90b513d767ae8c3922b12f3e36b86dd0db2095c1818bcf262a487482c93af1b2241e2748d10f254d464e54f8fbea5bf4b7c8d2924aa6631b6436586d50bb24ee4369933123263a449e486cd255207540b28d7520824d1c6858d5b0a8244bc88852a98db2429c36853c98cba1b6436593b90da6192c9e486d102ca44bc9a392a8a6634ee499888550da603847e28ab30dba1b5436c86cb0bb225448d391351aea210464a81d503b64f2c368839d275a4ee40ac86d2a75b318c197832715a2298c94f93470b661b5c51285c30b7e16e469b86db1dba095c9d686db1a522a844f586d51bbe275c4a88925265e1b446f78ee5194a3c3c6a0884119ea23649718eaf25b247549098e3f145a477c8488d351dda360405993a1021e340a9d6c8c5275a1aa424b9294a75b2a8451c89eb0daa377c4eb8925265e1b446f78ee5194a3c3c6a08c9d1d5e4b648ea92131e2e42e436e86db1a522acc36c900d275a28b464491df1f1e42445278a51197636fa94ac6d903aa1b441ce86d50bb2492c87992951f5534de36886471efe4e946d193830c8246945f992951a6d3a3e1178e689c7f28e436c8ad1201a31a435492df1f4d4cc636593b90d9a230c99886d50db24a7c36586d50d9a1b6471f83650ace3a3c28f91ef0c960d6c2a585b90b7e17645e28bc717b237c41ce86dd27721b4c5ed832f268e44fc6308fa707ea2fd47208c071ae2331c8844bdba772469c36586cd0db2192c7668d1f268e42b41dc8bdaa66327ac36a8ddf13ae254436986d102ca44bc67a88d92662329478781d50dba36f46208ad1063e030c654864b0db2176451c91a720ae40ec8ea914f244234541958a63253e4d1c85686d7144a0ee490993c71e2e1b6c55090b904ae0c0c7b7911b18563fdc629915b174a3e7c7f68f8f278a4eea7fbc6dd0da20c7c0b281d51fee4a9c5d28ecb044e411288dc3b90dba1b4418f816503aa31847f48ff7254e30a45d28ecb01e632e268ac6dd063e030c3698165225e192c36c8d1522363fcc7fb8c071d824164717867525a24a7c36b4e3f944a1b2c36c86d51be20e744618ca90d9a2acc36e8ddf13ae17644f58a392772254436990571d5e3c146528f0f1a8238fc1978cf515a2298c9a390ad0b6623641dc85bf0b723bc49e386db154234a49e68497234a4b7c34f84ab1ade4cac69a91d52122484c9d853cd8dae1b6436a86cd27721b4c71f832f0d964d1c85683b9278e1b6c18186dd1a522a844618cf511b23bc42ec85b30b7216fc5318ad1144a27ac6ef89d712a232a482b8eaf1e0a32947878d41234e2f646f88ab314724f341778227044a41149e7869f1ade34d46f091d52426403451691df267642429e7c6dd0db24d1c85683b9278e1b6c12b839d0c96176496f92c31c5e3e9c89f8c611efa41645fa8ff719c63af29e6c6d9268e42b41dc93c70db60e7485e92df25863e9c89f8f7d278a2fd49488ebca763477c9d853c79efe4f1a71fc6d527721b4c8d38bd9037e3b328f7c49509264694630836b23dd2f669dc81590da547b636c839d258647b25ebcbd717b238fa925d24b21e537c63318df0a79717641dc836b24754f2685386d8a78f318496b53c5a21e31a29a3c3b7268d301e7a98257180d4f0e36980f102d2386a9e0c303197248628bcc6dd01860c7c6eb908522f14efe8228e1aa77b10bc8e74f89847a090c37453058d9a1684982859b1ae23e227cfca4f14a209041238f9ea6a32acc36e8ac915962b045618fc9156e0aa49a853bb99124eb655086db0dba2acc69493ac9e330b7478c53b98db2300436550a78a4a429a9dbce9b1f954ed67e792e2a76733c48ba53b1945a403678b8a4321723c0c8064ca7993a3f3c653500d9e3e322480650799cb602e483c53af8dae01741248d2ca0f330841229078a75b41fc8064f219e4641fc6948ab0a7572a949d552b19f5e4ac29bac9eb0daa377c78753778a3e3f4a701c6cd1c064ddc9ba4f2f9e5e2b1a83fd07f1e414eae83f8aba9e07292452e4f17948e3c5a772cee51e053bf677e8f029dff3bfc7814f059dca3c129d4cefd1e09474677f8f049e4b2bec7924d4995f6352277acafb1de92f4657e8f24a23f2bf46a44cf195fa3bd2850d0a10d9d2ece5d98cf0a67b0ebc99e5183a1ae460a846cb5921193e5624b8f94a323464436d4ffd858a3ff282ad0550dad4be697c911e97772ee45dd8bd0a03f) (q (ReplayFast.packedGroup 6 0x415a6b0cad11ac133769dc86d319ba49040ea8d7520821b2c63986d8a4834ee43698cdd0d96490436c80e103821b441ce86af24ba43542e885a8a1ab1b448208fe921aa102c8074cdda7721b4c66e81d50d9a1b2c36c85d12482192c99885a920823b4266ec6cd24821b4466e86d90d96174492e8fe90b514cc607a80f718dd490636c86cb0ba247cc96992410d961b642e893a5266200b47f88d810dad4cc69dc89510d961b6451c93310dba2acc9e186d3065e1ca41958327180a1b6c54f92411f8a070442a80e11ec235d464a81d50da24cf463a88c515a24f2c9c186d718d6015c64e86472176236490a8d352122275c4ef8a25265e3abc99591d526ae17449d28841266e43746a086d11f2a24945318ad10b663fc42dc85bf20123f1c69b91d313da40344fa8a2d1e224724829921b23d14e0e7ca839d0dae3d0c9c18c4d017e403c65c90d706123b2a9c1c6db1b464e0c32386d90da20e7436e82dd1e863a2436886dd185607cc60f91a51d822fcc6ee4e89983a30a47448c1f19de143c71c8c191b461b6496e8c1f0c8e42ec36885d10b6616e42df8d371d223d3a9d2c3af20b93a4683290d71d214cf62e883b70b5131d69dc86d327860cbc60286db0c920ff49208d7503aa1b4464a80e11ec21b5c0e08a9f15a20c9c19586cb0db2174499886dd05ba2acc51c89511c6e4f2c9c18da3217610cc2268c6118ea4b7499e93a51856143c2d98ff11c7230642dc8c171d22435c3568f930dd64c647998f5f07ce44947518e75017e015c8ec53cb83aa1b447ca839d192a289436b8855265e03847e28a630ba20ee45dd93cb22c616bc9168e1911b23c644f685c31e663d7c9718c491f0e474c757933726564ae48ea8d411e2642e478f8bd122ea33c46b08ac922c232247c7921113ae453a920c6cb0db217448f993b90da64f0c39493310dba490436881d5221a40fc60381ad01062dd46c7816d1e89301e9dc86d327861ca492086d103aa301c0df8cec980f4ee436993c30e52490436e86d103aa0c7c0619203207e4cc488686d7065e301436d86cb0db20b740d59045184e015c07b86cd0c920ff42e886dd180e4b5c8bc83b9204216bc2e18fc6a4834b4c36b92410dba030c9dc86d303aa1b3460286db27860cbc39486cb0db2174499882dd210e38ec19786dd018644340ea86490e52174416e80f701e203cc0d590451fe6301c65c8c2700ae39e42f48da30bd6375c9388bbb07723d5c9578dd326422e6472b4e3b99da347c71d83b70b5138ee36d86cd0c920ff436e8e3b087210bc6308da320322da42878f4f1eea38e482c918b1729490636c86cb0ba2490482085a8a4834ee49208f610d961b642e893c30da60cbc6de8c050db63e5451288c319521b3432483fd153e298c568832706564cc436e82dd156628e44a885a91c6e37542d983b7085e10cc63085b920ae368c9e388d925ba143c757933718ea3d3c71c89ed1de230649958c1723aa4bec6a089d719c63a4435685851ade294469a8f13212242e49bf89df1f1e27d464491611e462f448ba8cf11ac22b249a88ac11f92290c8058c2f23793a4636c839d0dae174436e921d201e3a445fe8c832466105c20d824119163c9c2d28bc5190236ca671c4ef09fe1baa920c6cb0db217449e193b90da60cbc60286db0d9a192407b8dd49b7b0ee42d44dd58b5218ec1db83b91b4530169dc86d327861ca436586d90ba24cc436e82dd04ae301436881d501860c7c7868dd5006a47cc6de80e1248136f636586d90ba236f482085a89b7b1b5c366933127721b4c60286d103aa4f0c39486dd05ba095c18f80c31baa00d46de8c41064e0cac6eb90950526338c82c8f6f207e0cbc36586d90ba238bc74f9255174a3ab47b08ced085e11e45b98b6f1f023fd468f82411cfe082c6b590871d6a39bc67780571dae4e8a92ac6d70606095c07b80f101e632e492a864b0cea18ea602c6cb0db217448f98c049b37184414c8c12980b4ee436993310dba30146cd93c30dae07040708303064e0cac36586d90ba20b742d490b31fe241046ba90d503aa49f474890bd197200b46c04e918db20e7498a900f20b231345ca4c05980a3a4496993b90da607547684c05980a410436c86cb0ba216a2602c6d70db24ee43698c0526621b7412b90d724520b749938f990d5a1a7c35489251d22230c65486cd144a34a49e18a63065e0c9c19586cb0ba228e44a890870b5216cc7f88841076e0ee42dc85bf20ae35bc75793372656475464288551b7e424486e8d4113ae277c9ab8e5f212a332a72fc8c30d9a2b4436e82dd15663f0c72f812120b223648298f11145a403455092d71b463d3c6304c85a7721b4c9e18729037e33b271dc6cd25ae0d6471d4c05a7721b4c99893c30d964c5482c86d90ba2421c36b8ff1073a1b74193832b05ba301464a900f189a2e5484a8cca980b4ee436993c30e523a440df8cec9d231b3436b83030dba095c9dc86d327860cbc39486cb0db2174499880f701e21c6c07981ad197242f43258e911fe618f492a86d9073a17442d4921d25864c542d983b7077230142a98c850b7216fc8d28c1f0a5a2fd46459109201e3af46e385a509fe12f498253c3a7861b2c36c9079208247fa83cd3b920f240b29e1d07926624ee436993c30dae41e436e93b90da64f041138225208a36e47a891e09b73) (ReplayFast.packedGroup 6 0x447c6f093b2995b45846f08cf09e07290c7818c8922c235fc5e88cad19e237846b0907321aa3efa5dbcbb7176a2eca9dacef9276a4d729a7cf0b265e4d3a6a4cacb1a9135865658d609b8b2b2c6e2511f9592447a6f0cac91ac13c5e5538ab6a68327849a04c8795a2321a5e8cad117a13c965688f249beb2b446fa5221a4423c5a8cad1951e2d35066a08f169e2748847894dbf9b7e378269acd351bc1466e8cd8a2e9c9b39343644daf9b5e1b3a9c3d3870d99329e6538ed0a6034c0436f5051994e4142960d2c10dbd3f467e886da96c32d848464fb5858a3ed287dd0fb0d953d6e7ad86d2a69b4d347774d7b9af647f28e6c161239930fe2ed8c3e994f329c5f651f5994e23647768bed23ea1b3a9bacf0726e947d68fa8fcf203d3ebe342869d0d0538ae3328e2aa52f17342d451e58612479411392189c8717441d785a8a50f191c9434ff38b8216aa620c25727012fe647588ed24162fe27d2c6df0d0a1a747124daf8da2052c0ea80c3186636bc7d28c41181531761b48c5c994f329c9ae50d5a15e34f296ed0c51b464b728c9c5e724dd41468288fc5193d42de85b919299071b7c6418e28a72b1b7c2f38e28a35746ac8e993952066459a9b2c92526c9320e3bd8e22a4e74e4c9ca91aa99234e5c64852ad96d61b7a989c6df18d24c4a977d21126ae4e5c5e591b726d54b1e6df892e9fa31b745598d291e3e3f426a3cfc50d99499669e92651e55405e3688397097e42729b1c5eb26c52de662890f8a50f170494385aaa5833d0c9604e63a16e2a7a943c3b121753cae7959286996732cc7814fbda5fe3ef270bce170db133868198ce099234e4c64890b4a6ef1b642ec93769d773aec36850a7a14e1b62745c6db05923a2c7318bab055630826b4d029203d480e36880c303aa0c7c9014e0b8c96382a70bc6a924394d5660086d899cf339c3684c9f9222230c82b89190d9a407c64f9145206624449aa914519c335647e5511da7264472849c3af21253b8e2e893a4a12717042d5515da16230828c8c6db04ba1b348c8915d17560b14059830502b203ac0de9092a70f34ac9c386eaa3fb1b6436486cb0b8247f2673c4a319cd32d648891a9272e4e4c6248fa11969404e9089013272e4e4c7d09144996b40a46f14fb58c9a36b290fc91126ba246446b86cf0d9a2314778921ea2ab24449868df922aa3ed48199072a6a748949a98cb49fa31b6c5508d291fa13f7e112822720794c06634930098772b2461d530ba6ce4c2a9c5c6670bce344e3248d129da3487c768938b2002407a5eec649085e18fa6bcc6cf0daa35e43654d7fa0fe3c8c6bf8ab2a16f34a485b4c5b8da606f462d4ed1a6d2487e492892f0da2451490f9354a6bb3be49ae4cdd8db2337436f8ed10db6179c34693b90da62f740ea8fdf038203847108da71dc532c63248cb09da3337436f8ed119c217fc36c86cb221e385a670ccdd1da24ee43698bdd03aa3f7c0e080e119c2369c2d486cb0ba21b6270bce1727893b4666e86df0d963b442ff860124ce1b62768ced10d961b5c36c93b90da62f740ea8fdf038233749459313227231cc6b486dd1fe2435c82080c316f13b4666e86df1da217fc30086d924ce1b2a768ced120821b2c63986d89da33b447ef93b90da62f740ea81c101c2337436f90171a8e33b40b08163258e4a2c36c52c783aa038436e80c305ba4b1c6c892ef255a398412c81f124e53b469dc86d31fbe03845ee81d50daa469c7684bdd99ba1b7c5ee86010bfe1b6493386ca97bb337436893130db130ee83f8c3aa4c349845528ab7159635248ba8ef51b8a2b147978bdd23a53f7e7ef8cdd25161b627efcfdf0db21b3464186db0c9243547a993b90da63fcc36e80c303aa337436f868d07fa390c94b82dd1c4245a424b849d1f5e386c5de82bb217644e4924904316d2480c8c181f125413ebe7a99169093a386c15d8f8c9fbf320c66e86df0db61a3486a8f530da2125c7104c838dba435439c825904aa4a5c16e8f530d9a33749dc86d31906075406186d9262644e486b8e6103e2192c99a8ff31fbe2da47d792032542391a641d0d51ea6337436893130db14a5e9dc86d30daa43547a986cd0c963fcc94b93b90da6320c0ea86cd0c9643547a986dd1fe6096c12c8d8f1da14a5e36d86d919ba1b7c9dc86d318fa4a5c82081bf202d320e66e86d121aa3d4c98986d89a4b349464150d599ba435494586d8a1ab1b7486a8cdd0dbe1b6c34686cd07fa179c3248e0327721b4c89c8f4b1946435c8b4849d09361b440ea80c31c8e480c7f69085228210bc689845f1c820d647f54fd1954a2b247e88d491b8a3bd48ba53138dbe1aa489c50d599ba1b7c36c90d50bfe180493386caa1ab1b3432590d519ba1b6494586dd26260b7436f8e0327721b4c89c90d70d521a8c34e8ed520b207cc958842f1fc64454231845f19ca1b2c9338ecf1d6216e42a38ccd1b414ac636e80c303aa0b747ef8b692561435666e86d90dbe1b4435491390bfe180493386caa627380c9dc86d30daa469c98981d51da14c4e36c8cdd0dbe1b542e685a90da21aa489c85ff0c023fa43654c3f8d4630fa945c6df0be64a2a701ccdd0dbe1b64366864b27721b4c07b80f5266618046ae86cb24cf3fa4873526b8d9a49ac9338e0309124c4a920cef522e943ee2e890fa986b13bc61a53b5a76a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c96d83030db2337436786dd25a6095c77e816526964a449688e49044a089c1938e690dba3bf436f92db04ae4b4419381652522089c11283031c921b6496990c5251e070489e802d0d9617449d28ff11e6a400c84a8e8ea51f431455092db0dbe3bf49478cdd0db21b749a582571a521b3c559895113ae235c36688c31bfa33d4325842f13da18f486c8f0d1f324abc7e686cb0ba24e94420885524c54abe66e86cf0d9a33d44f68dfd1186275c46b86d926ba2ef46528ee114c61b2c2e88ecf23e628947788d3523aa436c8a793b3140630bc2a183fb08e2381a734c6d50b9a33d495993710b661b340e0913d184a00b48018f35045e1b2c84a8e8d268e39a42a090baa18b1b7477e934b0db23374367926f0bd217ac36593af8ba24eba77ed2db0dba28e46948cdd0d9e4b4c55989510dbe1b644eb8a6311ae1b444928def1dfa329486286d513d6377c71b8f0f144a4abc67a8f710cce1b340e0935d1dc24d848ea92131a82479466e86d1218a1b643678fe10d95479655090b91e3e2f448ba8cf1016647946f0832b064e45846448f8f25764df4618802f2102393c72a84431ff943164eb895119ba1b446f7892525b61b7451c86df04ae34a49698ab306061b6453192af218a2a847c581c11dba1b2c2e893a523e621045128fcf25ca451403080b323ca05ec1958327238e21a4433902923ba3e6404f92071d1646c28e3c855258d3f3e4a88cdd11ae1b446f789251dfa32944208fcf26ba4d848ea90db0dba1b7c76e8aa1147234a43678ab3267e4d5c6a090b91e3e2f448ba8cf11bc245846448f8f1966293c52890af271216742d18e53238e47a49d98fcd13da33d4462885520a54b1e9ae88d70d9e3bb496351b183461ba27c5c9d711ae1b446f789251dfa329453186cf0d9a230c6fe8cf50c9632a497189ed1f163b849b091d521b6453c36585d123e6289477891b1228a3f349ab9209232a4e4c85c8c3121a9431666e86d9255e1b4436790c524de17a472186caa55f4b4c96d86df0dba095c8ed52db8dbe337436786db25b64abc19786d9178e059487c8f63208231cc36552af8cbe46b25e3c6d9178e4b6e36d86d919ba1b3c36e92db0daa4abc9a5926f239e17a462893470d954abe36c92db19ba1b3c36d86d10d963f8636a93470b9a3f848628e8d0a3e4abc2a18c429c6f17342dd85b2a5b74b6c36d86dd26963374367926f0bd617a436c8e430d954b6e36892db1c6d479636f8159243208948f24f03953e42e436d8cb31e06290c6258bc9178a4e3271bccdd0db61b3c93785e9218a1b643658e438ba23fa42d452db8da2337436792d30dba1b7c36c832f04c21b2c96d8cdd0d9e13ec36c85d1073a0cbc36d90c51c8638dc0e08edb02d205ac6ff8bbb0b520edc7f492dd1856313c0168bdf242e3cd28edc6df065e06fc8ed81591fbd38de36d90c50c8e38ac2e886cd1f1638dc21783fd200a16a476783b71fd216e46d192dd0a1e445460c8f7d18461bac6668d2b1fba30d28fdd1fb1fe5495e8e38ee69b7f34d46df91c524ad3a4e2ea90f518ce318a92bcfa923cd31ae90d91caa6971b7c130934aa11b46f46448a4322c234f47e85001a00a4bb487752c7a58e40048d8539da73a3ea48d84ec980ba08fc76452fd8dbe059497e52198dbe0c240ac9218978f337436791f10d954c1e36886cb260e339c7f44bcd979a2f245e384fb21194a760ac8edaa5b71b4420192db02b24a72946c6a9258548fe1ad923e9d9302547644f8b9f161b327b4cf69251a062c6355171a37a45c49c4504da09a43b27efcfdf1a9d405e36884970db2405c36684fb073a174475d92c31a3a12ec26092571faa0d8c1ad8e9307c631e49c387571b91369e6d38c729c0b410470286ca9b4f0ee41db8da725314d6636f868d18e60ee41db929909363faa9c7c855118648549ad938ea73b215464e939d0d954e3e42a86cb1bf24e3c9a64de7a3f6379a920d397179649049ac4d49a37a49048b24f179e2e3c8c6a48dc522e9352e3508d4a9b8b3bd46e28ac51cc63cba8dcd14523724d12731ce6315414ea67e793a8a493315c9d44bbd9dc24ea27e7d3b51dc12fb69a78ee0a68b4dec9b4d369268a46ca735c0371cd549069cb93931f4149c67c78cb31bda49c2625cc8918953c9649386d11aae3b9285bcf8f20fd37d68de8f8f1be9312e62590b698bb3174365506da422488485c91bd276632cc521906d191242bc79250739e3e3224839507fa172322483f5073a2c22f446f08cf122e92f7632f85e117b948269049221276642e45128f1f1bda41ca9bccd41248e4d5c5278a51215e4de49b551af816646ba6facc891486312c792cd3d216f42dc79286daa71337049c44f2595423c8270fc27104ea387a83fd16120fe3c92790d3ab1e422f446fa91749e4b3c946f092409beb33c46f08d611a522ac47df52c5879a0f2c66a5171a72e2f2c8b8518fa31e3142643cc891e5645847df8ac51e46358464353b3a41246f48ca8cb3276549c651291bca21b1b4436781d502ca1b7416e910d24e241149624c87990e37d48ba508d9efa308c20184b89da32b146e25195947246525d9d37b26a54ece85c8c8927652ed66448f2b216d32b66598caca16f32647918bd122ea33c46f090b71ac1435678f90739f1e2f44656cc89195a45d2653c911194e327a9d9d16120fe) (ReplayFast.packedGroup 6 0x36b43658fd91d9e1514664534b8db20cbc9a592f523e2405c3668cdd1e5a1b3a97ad2f5177b410463986caa6971b649a5901792a21b648f889d714c6337446b86cf0dba2acc80b91930db62a849ae8d29177a32949898951202e34d40e089d719ba235c36c91f126ba2ef46528ee10dba1b3c8c986db1a522a845598a631dba095c1818e2b0d9631cc9af91171d9e0edc4208a25278a4cd46d6936d118a15046bb8ef114063e6442a8dbf23aa436c96391f1092e337436786d923e21b7480b8d351c561b2c7678c73076e4f146d685411d1a151432285bf0b7241047f88c3f0ba236f49af831f02ca464c36d825703821aa427d839d1f2612e462684071f863f648ab8c2b20ca3da416d832724f94b1e49392c71c964cfc9d3921111ae249c9638e4b1f9a46f48ca8cb32172321c8d48ee7250a46bc72953138d9631cc2e88dbd187e445c76783b7262631a451285b90b7e3be481d93351b5a44e48ea88c50a821a7486d8ef114064b349b5933f26ae41fc9d38fcca0ff46548de907ea74f27b41b68667274e425a715d0170db247c466e86cf0da2125c71586cb18e63b3c27d83b70b7216fc75d93c51f2619146d64d3599ba1b648f886cf0d9a4cd42ff86011fb21b2a83fccb320fd405e36c91f119ba1b3c80b8d35038203ac3658c7320824bd492f832d0652369c7678ff1275240047678c73076e3a349e2918f0a8234ea800c5bf0b721b74168836d058a095463983b720824d7c8008667278a470c89c90d70d3a426c9298f3117062e1404a8093212a2edc374927f22e630e410492d519a6349a9d4c6cb1a6a254480b86d918e6410497a8da70daa28e436e82d1264a27b48f880eb04aa0b148e08a250db23b3c2df85b91fe2275c66e88d726be21049d48ca506520cb492f935d1df231cc1db83b92082070453186cf187e4c4c9e28927207644e48ea90d70d3a436c8a7909b259a3e6442a8eed26f24bbc9b59299222634ac36e825521360b4463983b920824d7c9ac90692386304c92990951e6134ae55090b91a56470c9298f31212a0c4c7d952998b7216fc66e86cf0db247c489c869d259a4c4c420935d0daa4c9436e825521ae426c7cc88d71dda4dac77c903b23aa27b44eb914f25de4ea465290db14724de449382d101d60b140e08a632532411c55090b91a56470c9298f31212a3eca695caa11f9a16fc2dc8ab314c61b3c695864b085e44546668d5722e2358c79c845aa2e33bbc8b891651966290c64491611fa234f479590af2721369e66e91f10db20ca4196925f18e60edc1dc80eb03821b7436786db0d1a4d646d392991e6e074488990431e9e348c36d8c0320b2143c34686dd05660aec870914b20ca49fc67782a7246605f40c48ec9171934d680b89510db247c44eb8cdd11ae1b3c36688c31bfa32a49718ee1177a32943658ef11a6a475486d90710dba1b3480293590db609545508c73076e30f46fe8ab314c610bc3258c3f222e40046349313222a44e47678a250daa27b49b5926b21ae1a742dc935721363f3478a8ccd147242e463d8f8f185e42329accc73076e1a341fe86511e6e4a649ac904322260954834850f1806366a838d1f10db21b2c66e86cf202e1b741978165063e41c41818fd72232089c81e904ca0e331cc1db86cd200a174461e86db0d1a0ff43288f3720e23fac6088d85093610a47ce92371f5e48fc3518c231a9a1b5467b836d0b72151c7798ccd1a0d35361ca86a3093610a46a683fd0dba098465f917320b218bc74f8d2109ce11cc2788beea02f1b4436c90170d9631cc2e88dbd20820edc94e9312a02f1b643688cdd0d9e38ac8f886a90d9a30f421790170d954a76197929ca47f48fc36651f1a3e21b6460086caa3e347c477e92db12a21b644eb8a6319ba235c367865f20c61b3446291b7235a2a8436588550ba24e94785921523e621045128bbb124e4e74725929115624e6c66e86cf0db24b6c77e91f120c6197c36691b7235a1b2c9488ab113ae254446288d710aa485478585d1274a21045f68dbf23aa47cc5128bbb124e4e747259357177a329486d8aa114c63f346e089ed0a4a454c8fb85631472350485c91a70382018436f830302ca02cc0bd819b10822544631832b064e43545278a51257609145fc9256a1ab43545608ac317c23514157923922594e6e67f8cdd0d9e231446b92151e162fb46df91d526ae4cfc5de8ca521b61b348ca939b14722b04561862d05624a8c6178df4a7371b3c46b92151e162fb46df91d5267e2ef465290db27664e6c5e54c638dbe0594631902b26de03a476152918ba24e9436681c10dbe059494891cd1dba3fc46de85a9044a089c6c78cb9076e42640168d5b26da39c25ddc9d712a2337446b86cf0db21b7c96d8efd23e2418c36691b710aa3c2c5de8ca50d96231490a85d1274a21045f68dbf23aa436c8f98a250cbe46b455081c102ca298c357839d177646942e8925d17ca4ebc30a843b1bf546965588ea9234a2f347ff84bf1b16498c99f8db513da3f3451c906c9b6b36d48a95263a4c62d848f3526391ae1b3c9319285191a472c61991af80ba46ba8dbc6df065e4bd436590410ba216a2831d0630bea17dc9d786caa3e33bf436c8cdd0d9e47c43654bcba67e235c3679357276646549cb8bcb217246dc78f8caf17a245c4656534b99ba1b3c8f886ca9dfb)) (q (ReplayFast.packedGroup 6 0x49b42158d4ea43f244490f4e8584963a1491a8e76a28b46cc8a290e519552d4e5a58b531aa54a5e82083bb1a9d37be36586d51bde1b3c94b905d24ee3a4c9c586cc9d27056419780eb1d2537be82e815924ee1b5436585d5252e0cbc07a8bd30da240d46f78edb1c2a0e7436c4def865e17540ac8bd30da20d946f7849f21ea40b26f7c32f02b203d42ea8bd30da240d46f78be98da21b641ce8be8a06b325427a8e1a9db741041dd902c97a74b3c5e9505d8daa1b248fc86d8a4ef1b54365927720ba1b5494b8159065e47f48d3902ca0bb417436b86cb252e0cbc36a91fd02b23b6c81a9297065e47f40ac922b1d4e0c7c1308cc50d9e1b54365908b252e0cbc8fe815924563a9c18f82611d8e36a482e86cf0d961b545f391a71d7d2f9e36b86cb0daa0db42ea8be716e22fac1db8e990a223fa433385eb1961422e84581590daa0db41978c9509ee386c936903d0cce302415c8b9f1faa3adc760508ba4ee47f40df86cb0daa422c93686d50d9617543248d78a117353c82090ac9db71b3493b8edb0b76422a81ac6cf0d9640d436c4ea78dba1b2c36a86cf06da3a9c36c522ba52e1b440ac832f24561b648fe86cf0d961b440df86d51ed6353c936903d185648343338db0a4571b3c36586d506da175491586d8a0bb1b5436585d5252e4174367836d23fa4acc19792fd25c21b72959c6d125661b2c85386d4a5671b7413086d924563dac8ed505d82b24a5c36a86cb0baa0cbc8fe905d208216a282ecc67205940969649024a5c31b3c36590350db14a7e2e685b2a52f4a5c36a929f0db14a5e32386d5252e1b3c9708dad0882368c36c93470d954a5e8fe86d700c24a5c0ac81bf0daa417495982252156411436c91a71efe4a2c8a18ecd1ce61b2c17482ed275e0edc61485eb1b863e34997505da5a64d8a997c02d0d994d8e36c86d50b9a47f480b8159037e1b5c94d830926c61b542e691fd202e1b5c03081bf1a624cbc8fe905d0b820f1489b532fa6e240da9b1d37120a940de7418fc7170240da94bc6d5252e1b642e6864726c618ec2f4907b0b514a5e26b92970db13f9e24f8fe69f233e44488932f1e3a4d3c7dc8f051e123c3c92390b91eee45846bf8bd122ea33c46f08d6122423efc7768d3d22aa46fa6a3c9111a8d2dee5ce817f16f63a5c6d58ed2a43f46f49208c6a9e17235c46292151e161b3c488921f1aae35a275fcc9509ee337a73dc19d1f7a1b427a6cf4d1faa308c2028e7aa5ff1b4420192ff1d7d33869bd8ce0975f2e745d78bb10dd1496636f8d3524b1344e2f1865f1a2531a682083bb1c393a8675086d3202e06fc03092691a6a31a45c88b931b5240725c8cea10da6405c03081bf22d231a49348d35272931a663486cf1d421b4c80b81bf00c21b6c0588313225205bc5c88b9b171e069473381570db60c4c3678f530be6399436e8fad208a0b747354e679cce405c0df912922d21b3c69a803701e6344487986cb073a1b62733cfad03d6399c326915f1b9e03dc31d515f8da645a469a90f30d960e7436c4c699d421b4c80b81bf00c249a469a91930db602c4189912902de2e6c8b4814b034a42747148c6907361b62634c6db06263d4c6348e6522bd3846365839d1c22346c8824ea19d4248448fe4ea1893e3a8436784f3087a33f469a91d7263e3d4c2f985e70bfe180436e91fd0db6494483d8061016244a40f59343233e05bc9188fad034a309436c8f7321394c7e24f8ea10d9e13cc21e8cfd263e01848fe531f9d421b3c21e8d35093e13cc98f8e2899fb347c67e8ee90d914c7e934931e971f2e3c5c5816e9d433a8436553b9a77247f28ebc31323ad3a868fe849f2772018427a83bb1d4234d45ca8efb0be638b436680ad02de2e3c87f86d89c5b127c27a83bb1d422e4c82f8f5a9df70c4c77d8e2ca1ff4ee403080ad0be638b45cd90ff1cb23aea5cad1fd2772018436e80b905ba13d424f8d3507763a8498a9059172a0a5c5cd86db0612320a5cacb951cb63d4c7144ea19a3e06fc7504b9197222e5a67ec1bf19f934d635486d8a6a71aa436c506f9f5a41bc60e4d4799c2351c9a94bb398ae4d3c7dc91d512a240bc36688c51f8a2eca67ecd1f039233f436653138b824c829a1c6d309e64d0a8adc14b22b54bd680b8fb703d63eb2664d08726e239ca98dd01702aa4c6a5cbcb9702dd2ffe36b85bb17fd3a961948ea4a02b052c80a518190aa1b2c4889345228a3bb4872d39921c94d2e0aa917e99c324449128ce126a52ffe36d851517fd2ece90a8bb29bdf1aa436c4ee59dca3c146f789111e394d0e9a186d29ad323146b486cc99bb32542798e1ca3e345b48be528b9fe21b2a768c061039a0c440ba53b9a02e4ee4369511fa2c2447a908d01727721b4a852d37f214a484288fd11f1f7e3b449454b89971232e2932d2650db142de92390b6a51733c48ba4c6b93ae4e226ecc6cb077649125f4cbe91a3948f636c86cb241a147c98a5105a20a332a83fd21120fd49fe2ff860124cd3f0e36e8fc324fe02ec91e520da41a1b2a649cc931bb135a68a28d6918d6451280fc3971d7131ae9a28c6b203d41ce5318f0f26fe35047c790b920e534ee5598fbe9af31b5436786cb0cce35e41dc83b71b4634ea80bd0170dae445c36550178db2405c67c86caa02f1b6480b928b202e1b648f88cdd0d9e4d2c8c085f30876) (q (ReplayFast.packedGroup 6 0x1b3447688eb1c262fe4700832d2592373279dc6cb252e31ca956cfc516d61b3a833d0490da2419c6d485e71945419e368904921a22dfc7e286cf1bfa1b3447688eb20ce1b5c8fe80611f8a1b3c6fe86cd037a405c0ba904921a2482c47688eb1c262e040d38e83255a3cec7fa832d1c0a316a833ce531bca0e5c5b58fc50d9e37f436688eb037a47f480b86d700c205c40808fbb0da24a140ba916f20ce23b47098fa91d4a3a046af8e170d953a068fe901702ea1b4436e86d71d063a041258f3b03d233dc6c786d519da33741688baf1a1e31345d04b7fa2d2052c9808c82a0931b5c8fe8061202e1b747e286cf1bfa1b340de8fbb238a4a1436d9177016643f4189916902b205bc36886df26a645bc7148ec5213a18042ff90490736307c5bf8f6d984a4bd25aacba920a93f167e286cd16aa1b6c36c91fd1eda23b447592bf1daa311c03086d7198216ec6c44ed5a7723b5436f815916aa1b6c36c91fd037e47148a48309211247e48448ed50dbe48d48fe93b9229243ac67783091f8a1b347c28b5f1f9605645aa86d911d623b42488f6d257e40446ac8d5f23461b6c32485e118de33ec945844b0cb63a1c6908d3125d2306c88351a38dba07c436585d11fe216a47438e831db62eac17482ed1ae535667e286cd1f0a2d7c7e586d91ab2468c3654d59a38a3f1436692351daa3e145af8fcb211228949dc8d5924364e5c5aa86db261a2a7c94286d91f0e28e46fe8fb11222315c55986cb10aa17441ca8dbd269e421c2d48e9f1f7221041db83bb23ea4b5c4a8922518c24bc464f851f13da41ca8fcc6d51bde17348d391f9044e4dc4901d03720a945267e286d90dae1b3447688eb16aa1b6c248901122921a5c34a8cc323e545267e286cd0db21b5c7b688ed11d64afc6608b5522921b6a7c2d3b91daa1b7c7e286cd16aa1b6c32486d923fa23ac4768f6d257e394c7c29203181a47f436f86d91b5230448f993b9037e1b640ac8c1121621b5c9b885a9210e41046654c0d981a33bc87586d719824522606c6db0c921b646068c111aa230546078e26982317443655203a772056436d86d1240645ac88586dd19de36a42f08c109dab47f47e286cd27723b547e286cd16be3f2c619923516aa1b6c2f391fd037e23ac47684911bfa3db495f9011250a4ccc22486cb086610e436d85e70db219242e883951d9e412c7ec90f50b7e16e495e8feb0a1e456c68286851c8a1b447188ce3231618d45f88d251a1d3b567298f851daa1b440a58c7c96ab2d543654cd599aa3a7c71886dd20b2435c6c8938096ab3f143668b5516be3f2c36c91fd11d623b42488f6d257e404494285d1072a467436a9347198232847e0929f23d6350c82c90d70b7a1b746828d9127021b7a9a3d235250a23b447592bf1f8a1b347b691fd16aa2d7c7e5919d0daa1b649a383950ba21b5c030831303da4dc4818929317462eb468b8d431c62147c86b8d731ea63e9a9c0c2571ae5467636c839516be467436c83950ba233046508d431c62416436e90d71b220b749c08e6104ae030c696519d98821b5c0f6831300c21b641ca85d1233a1b6436f85d11c2e4dc4949519d8da24dc4818929317462eb46a18e310dba435c8ce4c418dae0c4c03086d90ba22d7c9b892931a8638c436e90d7188134b636f93530da12d5636c93b923fa3f143668e531f0a4c5c3688ed50dbe1b2c2e8839d23e64ee418281bf02b22e048588b55262e1b4402d86d71a5a06fc1128ffb1b1e382c9b88f309a5b1b647408d2d217a34c42e18e9d1f353b569a992c30d9542268a886caa16f298c83f90b71f9a28ec84489ec99af41041dd8cd69c9b39342a653019a6a1b42786c6dd05ba3c3263ec1bf238a4a145af931722d63e145bb86db19de36a432485e71821388636f8c831c421a1c6825089999e3f628c6c0811bdd409676d86caa46b48d407a86d9204a05648fe81bf0d96174494b85a8a04b48d48fe86d9037e409436f86d926a6463436550258da2052c812518d8dbe49fc2e890f51c5249648c65235865e48d484481bf0db231f498092ed0d954c06368814b03aa31a436552ed8db2173436f92ed1b7a4ddc98050898d92422436c5235865e1b7c7e286cd1bfa3db447688eb257e1b5491a8d331daa41641068fd30db20cbc36f82b701ea07546748c6d1ada31346808eaa9fa71b447e986ca9dab47f43658ed5222e1b5a76ad11700c206fc91a8d33065e1b7c15b82bb0db23b5493f8e251c5236a48b48e3322d20adc15f8fc50d9a3db447688eb257e4c549618e171f0a438c6af903918d23a1c08d8ba69c671b440ea8c690b5148d615f86d5246a1b2c47582b71c66046c19786df05761b6476a85d124fe47f41978e2922d206fc63485a8a46b0cbc36f92350db6179c82c88eb11da3f14366849120221b648fe8fa5037e434c0df86d90dbe3f143668dfd250a07c47c290c71a6a43dc6d750d38dba1a9486990c70d0e2d7c66193b6a1ef174436550c79f8a1b347c293b9238a4a148639395203a1b5c8b48da921ee46ca91ad059065e1b7c9dc91fd246a1b6482c86df1f8a1b342f9905f0d4a434c6d4924f16be3f2c8c48e9aa46b1b740f88e53262e1b449a993150d95493e9dc81bf1f8a1b349428f85249e46ce36592c30da146069dc891110aa4d3c7bb918123663f149c74d658da2100c6b28eb8a4db) (ReplayFast.packedGroup 6 0x446688c925f0bfe18047f486caa4071b5c0309202a4bf484492f8e83269247f436981bf0dae4a6c0309119208205647db86cd060a4ccc629914325161b2c82a9093206d446692f86d7242247f40308e830da606fc9a5929b02b20c1483a85ab223217046c78e731f8e3a8c8588c2116aa450c5b28cb89d073a0c0a88bfa9d0748449a491fd24be1b5c7db86cd086a4ccc2ff86010d964ebc36c51198dae47f488c81eb20a9497e88b86caa5cf40b43675349a6924b9c5fdc6d1093e34d45fd52e78db21b4c97381590d96497c8fe8edb21cd2d565aa8e82a5cf1b645de86cf26924b9c5dc8bc1260d4b9e97386d323fa056492f81bf1a9e0ad476c91fd25ce1b4c80b86db04ba0c140ac8d7b0d964b9c369815924be3b648fe81bf1a9e03f407f86cf26921b6c18290172322339c80285d1183e42cc615903d00aa49342d986d70b8632e47a352e7a6921b4469a849f17f71b6436583bb17f53b663678ed90da64d24368849f25ce1b2a76cd1fd1db248447ad86cd037a03ac0ac86cf26921b4469a925f263a1b6436584fb252e33e42e8839d21da420c62e91ba9db33b6436b4f5b8db24d243688f5b0d9e4d243688d1309f61b2a689ced90dae48448fe830900c2430436793490da234d4689849f25fe3762689d25f0d9e48440ac91fd037e4d2476c86d700c20c248608d130dba43ac677928d24da1b4469a8c5b1a9e2f0c07f80fd0cee32e497f909f16f6194491f8cf718461b5428982d11b963cdc613839b207a37fc68e909d03e634cc71a916e97873b6436b921123fa43ac6778159037e344c36e86cf26921b445e1925f18b6353c66f8651247e03fc07e8cb9242243ac67780610612430436793490da234d4365923d0ba22fa498a8edf0daa19cc82c903d1bfe496c74a4f5b8da6127c7ad86ca9e8f40dc7a3528d8da234d482086cb21f617441ce928d1a122ff47de8471196d2dee36b80611726170c75985c1206d344e68986ce9e772e4c81b53498db24d243698cf90d954d268fe93490dba3cec07586cd01ea3cb43674f3b8db206fc0ac925f1e754d2692f81511db21b5c9a482270db244648fe8b7b207a06fc365929718e52dee36c86d319f21b2a908d21123f94c1e36c86cb0ba21b449838d351a3213ec1b18be89db3445c3654edf82b23b7c76c831b16f5491670e8e1b01fa363a5fdc6d10d962fec9224b7796ee25441dd86ca96ef1b343678dfd118632a497988d71de24d1290fcfcd243d432686486de96bb2d5c5ae8b5f16ed496636f85e724b13f9e3458d351fcd49e693c8e4ca1970b5c8654f4997063d246f98da922d2388a905d20b22a21b2a980d3010dbd482e90591fc9a9719a46a5520ba4163f1436b4b7f82b22dfc36f4d9580c2405c36681bd0db63654189934b22563d627e2c061202e3f143678dfd0d9a06f436c90f90db645dc8b481591b4943e67e286cf0db241ac87c843b275e1b2a905d20b0db136de79b8db6a4171b5c8fe8061202e1b747e286cf1bfa1b340de920b11da23ac7098fbb20923ec480391c5049a092c116822b0b862ef467b86d522762dfc8c9817505a2394c8fe8061037a405c0ba92eb034e1b447fa90d1065a316a729ce531bca30cc0f88e7b19ba4c0c5fc4cdd81d62dfc36e81bd0da2434466e839719da316c6878baf065a38228e2cfc50d9e1b5c8248fb1200e47f403090170dba37f436681bd1f76471494292490db645dc05990fd062645a40b786d126a645bc7628e29213a3f6c30085ff07362e1c60f8f6d206144ee6fe86cd238a4a1447586db227602cc7da810b02de3d4c7ed86010bfe2e0c6f38f34a4931b5c8248fb124923f143678dfd0d9a401c5bf91fd00c2405c0de88ed11d611f424085e71f4a330c2f38fc50d9e37f436691fd1d4a03ac8038b7f00c2405c0de88ed11d611f4240928526062fe461b8e211e760aec15b8bbd1bd2041489390e91b3a435c68290850b7e05f49878cec99871b449a98ca3224e1a1c0828bbd198633226f4cde9199149267d88fc523261b3a803d1fd202e1b746fe86cd11d6056498e90eb044e3edc65c810702021b6c6f7900723253ec68249285238a3e1c7d891fd202e244462b92490dae018455986dd1f8a1b3c6fe86cd1f5223ac36f8159263a43ac1138fb71972041c0808a390db62a7c612930d1bde401c9438c2f13ae244451286cf24de4dc42f585e91b4617442e6935d20ea47ec42b89ed1f720efc4208f0912a23c2c8ea9072a50f4a1c8015007865e09848035049a3fa405c36e8fc50d9e37f436681bd0dae482c47688eb1c2641245c090490dae47f403090170dba3f143678dfd0d9a06f490588ed11d6384c83381590612464c752930b04962ea2833d0490dae47f480b8fc50d9e37f436681bd11d62dfc8339303255a2d7c622916b06221b2c0828e8523254ab68fe904916fe405c7e286cf1bfa1b340de86d720ce4c0c90588ed11d6384c95680eb22023fd41968f3aa2033f1436788ed11d6384c6fe86cd0dae47f48248b7f20ce06f495686dd22023a940758e5300c2482c79d832d1f1239f40f486cb23fa363c0309017037a30049af8ced200649ec60e90e902fe365a5c0c6df24320564184832f064e2e04125936718b233aa5c0c6d7061201845d4d0551d062ea45c08e529d0b01847e286cf1bfa1b340de91c517f24d7c7424bf99bfa)))) (q (q (ReplayFast.packedGroup 6 0x724030864121b21b6436585ab0ba20e742e18f971c1e334470c5363a59e4bdc36b921123fa4d8c36881c9263a1b4c8a686cf1aea020c8208cb91cee4a0a8a6d2f70dae484418491fd229a1b6c93786d90bd217ac9d786caa6c749649b18c490db24bdc90891fd0dae1b4c0ac8fb70db6018418490c121d6072498e934f24de4b4c2f485eb23f645b42e185ab1fd21b2a9a7c6d324162544908891123fa1b3c46c80e10d962154771934f10824d148c08ef1124a23140ea81870212373a624d2590da6275c97b921123fa1b5c0ac8fb7153e1b6c94d8951061224445318a25189227b49918cf30dba2acc36788d918ae4ca465286cb10aa34349a788411f72475486e93570db228e47c38d41217247f47c78c891896458469e8bd114862b0456191d322424e2483e903322163bb49b291649893496497b921123fa1b5c36981591f6e1b6c0e48061263a312493792d30bd217ac8fd916d0b8616ac7f486ca989349643658c4925ee48448fe86d724b21b4c0ac8fb70db62ac455991ad0c32185c98a4c499892210477186d89893254462b92f72422244446c91fd10aa4d3c7dc91d5229e490c7e686d70da605647db8a9f0db64a6c5318a2518924bdc90891fd0dae1b4c0ac8fb7153e298c4a88c571222236442a934f24863ee48ea914f1f9a28949ab919521721b6c18490292066442c7768925269a45946358f1b196646ac5da4c499892474c83f4cf3a5ee48448fe86d70da605647db86db0c8e0724030931d24de33cc96985e917ee1b648fd85cd26e245b29b1d2f7242247f436b86d302b23edc36d8def044e02049b150cf944a1b745598d2920fd496636c8c010d9545b60ac86d70612400c65c8f3a9e3728949c48dc1196646546448f1aa5ef4bdc8b686d124b2254486789111db6359c8b48ef50da6482c36b920116d623643678ef925c64bc48fe81c910aa2ecc3658ff1269234d489c80ad2266249487e8a9f00c2289476786d925da170498985d1073a3f644f692fb10823f1c5c18cd92302275c7c38c4923a62acc64d937f216d45b696792f71db645b466d91930d9d45b68b6917c9acf4bdc76d8d6726021b448f886d919b630043654d67a5ee464c3674cdb99b61b4a980cd35272943f68fe90fd219f33c486786d2a1fb3edc03081c922d243f49808c82a5ef4bdc96786d2a5ef1b6c8fe86d719e23edc0a586d11a6a45a476d92f71c521b7492f91971ace41d47f486caa0eb1b6c6788fb702961b4469a8313016601840df85ab20ea4c4c7aa8fef1f8e2df497a8d929db71b2c8208c730db1378636586d90ba216a278dcf1b1bc139de2e185aaa45f17342d44ed19b063b449174f979f2e0f1c73b511f9912447a706c3bb1c194efe3688151259e1b4c81681d501024efa856c6d90bb242b482083af1db64ed471b86d6a76b1b4c9b88cca9db725443698cf1122205648208ef5075e210476d832f0cce23649da8fb923aa4bc436786630caa298c8fe81bf0db2176451c90d915661b747598061061237dc94d90b118924dc42d98fc722f23e1c61086d1124a42148c080bf21ba370c7aa89d7271e47cc2df85b9267e28946f590a51e2645947c79389236a312a759c6d91c6e1b5a76dc6d302b247f476d86670d9d46e67bb91b89e773cec75952f782b24bda5a8cb5116a61b4a94dc1bf19e24a6a80bc6d3202e47f27c8cf9123f94d8e9b186d2a0ff41fc88c93b2a27344e489386de96fb2df47a44db79a6a36dc36f5245a48a1b4a837ccf120dd476e369911923b536ee69a8dba9aeb35d43694f559eaa1b2280ad0150da52f4e0a58bd2a0a341446534d879b0e47f27b3d1191ecd370e88c8dc29b2b36548fe4ea1a3fa3a8436f534b99e24d2a90cd119243149c693886d8a21733c488550bf99e242fa860ccf12181351e9dc8d46a24344848fe531799e24c5a875ccf121d53b967728f249deb1b4c67889111df23c72670c91119c1490e7dc92f12485329e46b86cf1dda329a6f0d16117a33c7c5e88de11dea45d2994c8d927724ca262bc8d92772244462b4cf1a02e47f277acef5223233c285bd0b70dbd447e88c911e97672ecc36f4f91a2323e4269acd350dbd47c68f886dea4ff49fc36f4f03a2323c0a6a5cd4b0dbd312e88c8c4a976b44645da4e1fa232387a5e8d11917a13c8688c8f20a327464c36f52c1a2324b02898d1310dbd385e70b86dea6ef4ddc36f52f7a5ee1b7a61fcc3f0dbd40be81786de999f333c36f4dd19ba21b7a83bd0770dbd3cb679686dea2fb45f436f4b6b96d61b7a69cd1191a7149a65b586dea1df43bc36f5185a30a1b7a7b2d1191ec9359e6b386dea0b7446482d4d559aaa1b7a6aecd5d0dbd346668c86dea32f17fc36f52058bde1b7a900c4a30dbd4d262f386de9fcf1a1c36f4bff8be21b7a92fc6010dbd446688c86db0bce497c36b868b0db6191c5ff4d7583aa35d292fd25f1fce1b34908934923fa446436d8cef21d640bc369525fa2321b6c92f868b0bce48027f3d1190db6497c345921123fa179c7f386d321d633bc9004fe7a42247f488c86db24be1a2c2f38fe70da248146779200a4472e4c911525f8d963fc48fe92110612497c365919702b206fc0309269240631cc36c5203a42241041d79202a32f1b4c36591970db1497e8fe86d905e60bbc36585d124be4d2488c91930db5497e3678edb0b51) (q (ReplayFast.packedGroup 6 0xc4c8fe806115422894369895124164a6c86089d725c632947dc91d521b63bc49a293570db23e1c78a90b914723e3c6448f211a7a290c9c486cb23320e7462089111f42360c8f15285a50a3b8c36c52859b5a23649b188c3250a47f45ac8b5b1f324844488884126e6215464b5373a6e636b446c93630d9a192c9088d2926c61b348fe86d700c210d436981bf0d961b642e885a91fe241047e34d2998de18f431d8d290dba3d4c18f89d70db24adc36d9363118632a44888f1d250a4b8c7dc91d10d9a3bc46708f0721ba4e4c5318aa1267e433c3658fcd180242b44f64d29a50a4d8c36692111222230c6d688d91de2249465492e31e3a3ee46708a251a52275c9ab4d29a6c61b34908864b1b5a23645318c6f0dba28e436c92b70db634a455992851222230c7788df919523c749718fb923a2338478390dd16b22a845128d4121722f448b08c891f1e4a8c9cc916526823c6a771cee30d9536b69b186cd085e36b49aa916902b2376c3655355a6c61b3490886d723fa192c6d6842f0c7a4d54232845f256e1b6c18980611c7a33bc87590610da638343654e3d8d9a192c36c842f23fa018471e8e071a3e31549699017a02e33226d6d3630d9a192c2178dad1aba497c36c8fd90d954d56365935526c6230c65486cd2422244478e92f31f7247446fe88d71ef61b7432592671de233847838cf525f610bc31e86650cae298c3658ab313da1b642e8912316ee16a2891d2b70db61b5c36c91fd00c20c4c8608d2912222a84512937f1936448c4a889d720fd4d569aa86d29e374adc36d86dd1a522acc55089d71e35448e95b86db1a524d8c366842f154247f451286d7253643ac6778a391a8242e45e8916119123e3c5278a51254616842cd8471224638f2933c6cb26c61b343258dad24be10bc6ae92670db14d2e0df934aa56f47f436b93b900c24adc9a493630d9a1924651902f0c76361c369928b243a4adc9a48d8726c61b3481786d30c9218ec8c3915b177a1b628c3c6d9230e4adc9a491fd0dae01846c386cb26724a2c7e38bbd0db1461e95b918723fa1b5c9dc80611ba2328c9a48d8726c61b3481786d31b4a31c4324863b16fe1b2c76785b919f634c483b8c1719de09dc6c28fe718321b446718d3508664ce44f6895118ae244446c88c31952482c9718fb923aa215490a937b26d2326c512937f172608a45278a9f2516469c55992430daa2ef41ce8ccb17fa275c8588c2f23a642da90ece870db22dfc5de915b0d961b4469a9339243a3f1c12292229b4b4ee45bf817098e34adc9a493630d9a40bc36993b91b0e328c36c8bbd16fe31c28d3d3630d9a4adc81786d30c924d2431d8d87234e4d8c95b86cd0c924d2431d84391b4a1b628d3c6d122b62ef436c4da59b4a41ac68c507784ee41da651cda9256e4d249b186cd23fa1b6481786d3037e2ef465186d122b64cca6e8d2b726924d8c36686490c764d8c3668439256e37443249349234e1b446dd93770d95469e8fe86d3037e18ec8d3915aa037052c98b901b16ba33bc6cf4b6180c2065c5c98b61204e367a8c3d193256f4d8c36692b7230e4adc2f485eb20f61b642d490178ba21b2a95bd2d30dae4adc80b830923fa1b4c0df81590db231c68fe86d700c21b2c7718ff11e754ade95b8c710dae47f403086d321d606fc9b186cd044a089c17682e90db237bc9738a9f269609cc6c7926f0dba405c18491fd00c21b4c94d81bf02b235cc0f886cb0ba23b8c7f893b51f8e4572937c6cf085e49bc6be85eb275e1b2a973c6d30dae089c6f78a390db231c41768225256e2acc36e832706564d8c4618ca9202e244478e91fd00c206fc0ac8df714c64a6c4a886cd0c9228944eb92e7208a4a2c36588550ba23b8c64e8dbd0b5221047dc9041076e335c8ea8f611f8e42ec6d18fa703aa32447c388d9221a3dfc7c852e78db24d8c36686cf085e49bc6be85eb275e1b2a7c8c92513da3e4295bd3630d9a1b6495b906b08664ebc3654c71a6c6230c65486d7202e244478e86d32416254436691fd0db231c48fe86d3037e4b9a638d2e31f7247546388ab1156648645ee82250d9e4b049df4c718dae4d8c36686d918e247f403086d3037e0564875934b1c3e32e4112808321da40b462986cf24de35f42f593af0d9531c680b8911118632a478e91d112a231c497d91fd0da606fc0ac920b26c61b344618ca914724ef44f692e713ae4b8c8a78ef1153e1b648fe86d70da606fc80b81591bee2444531920b12a228949bd934520263f3483f8d411e0649cc8de52e78da6056446b92d31d994ef68fe93bd234e4b9a83fd3630d9a28947e68f1b20fe4e5c9c992411b062492960c6d302b206fc76686cb073a174482080830102405c1848df715622acc90c92c11e864aac11292c3262a411430e90351d722f547de5363a6c64bdc90891fd0dae496436981591f6e1b6c0e48061263a49bc2f485eb25a647ec8b685c30d963fa42d55363a4b24bdc8fe921126c61b2c36b8b570da243648208061039200bc3aa8cc896af1b4c36780e102b23edc36d8061061243040178b5b16b22d5c0e48d9903aa06548118e5106560c9c6f792f9006a3d0485050d9a5ee49648fe86cb0da6484436b81591f6e1b6c86c85e90bd64ebc36c50d9a6c61b3c09a92590da6038497b91fd24221b5c0ac8fb70db6191c0178b5b16b2) (ReplayFast.packedGroup 6 0x40749458c690db2385c9bb925d219631947438bab05760afc72d811f174d40e6365911723fa410461d81bf22d21b2c1d78cf10da21b5c03083132072332c7e38b930db24a4c70b51698d960ee41db86d11a6a45a4864501d8da23c067808daca4431b3c91086d923fa192c21786cb1d9e16fc2dc85c1222e1b5c80e8ff1187633c403086d11a6a3e0c27d81bf177a0e742e8927f1e724c4c7398fc71c523f8c88a91691aca05c45c98cef021a30cc720845d1c2148868fe8c3b19e24b3c36591171d9e170436b901d1fe201846d686cf037e1b4469a86cd244203ac98d9003272a4d243238b7f240242fc61586cb221e1b62615cd191856363c94491e126263f1c5ce832d057e2e4c76986d9247a077c6918ea9191e143c93c81f1220631fc697501d8da234d46d48313203a1b6a5afcb5f16b61b6c54f91d327563cb469d52cba692314433392ca98774b3c3694d3b9a7630ea5c9cb9322b9378e6f1919a9e5b37b479650ef9bda43ba6dbcded1b6d43266f690c89a6b37b469a527f9bda49fa6a5cded1a953c5e6f68f169f4b37b47d251939bda464a641cded19054e566f693949c2f37b470b53779bda4dda61dcded187549866f69260987f37b461f4ccf9bda333a934cded24d146166f691849e0337b4780501d9bda407293acded24e935566f68d549a3337b468c52059bda4812900cded24014d266f6934897ff37b45ff50cd9bda4332714ce291bdb37b43658c010db137b66f686cf0da605648fe92e3065e40b45a885bb1c0a1b625a8cb510da647f40ac8ded0d9e4b8c197912f0da24b0436992e3065e37b436791fd02b240b42dd8e050db14b0636b92c10db12d4636992e3065e37b436791fd01ea2d449088159205a020c6c68ef9122244bc4928f771c36325482088550d961b448c6932912a2275c6528c571f72475486d920b1bc22a7c46c905114c61b5c512929b1a723d9c36c8a3921ae4c742e8839d247643ec605931521661b344618d0918be15544209215268a3f249ad916513da487c99f937f196a404c65990f121723c7a971c6cb1b5a16ec7674ef98da6482c6f688d91df24b8a6f0d1fd1bc237bc8ff8dad0dae05648bf4de18da637841dd86ca9bdf37bc36986cb18021b626f7cded0d9e37bc01b8b4b23fe36b45a68dff16c603e45a78e6d23f937be36a9051169637bc3698c670d952d8e36c91ff1b5a09745b186d723fa476c60086caa3ff1b2c8ff875523e547fe8ff86d8a31b37b436790510da60564197918c9de349c46444f13a1b64cfc7895271947249c28bfc1bf065e09748bf5345865e484448893451de2235c5e99144a2ff4844030917f1ec937b66f692cf0da60cbc8fe81bf1e9a1b340ac92d324da387464a8d4f01fa03fc87586d70b763b3c36550eba0a23d343668651259e1b4c8fe81bf02b248448758df7270a3d9465c8cef2432387c91f8f5318ed3d3696786d30db23d3419791470d9641042e885a89e9b36b42dd8ecf0d9548fe36c86d10d5e103482886cd0ca248fc7a68e7b203d486636981590dba4b4c90c8b891a9d4e1690886d3037e05646fb938520b6060470d924501fa09ac7b25271a4e244747c750a980c242a4851939727263b428cdd19b24c9404e8098d40a31b4634816514590aa24947bb9144a0a3414484486d6a0a342248fe80610db636b412e90510da6476c19781592696020c7b24f1f9e3e447a828c6d918021b2a9a6c911269a41447e68d4918d5487e4889345243d3c4e36c8a391e254e163658dad0b763b3a6f6cdad0b763b3c36552218dae36546d6526594864992789cf13244237b49c2508f8da2249c8474dad9b5a1b5479d93630d9a33d48ad925f232e44fc3654cf59b5a1b549b186cd19ea24949b186d1277224446d689eb11b232a48dc92cf12a146e68dc89d71f9932a665492cf12a132a649293630d9a1b449dc8911118623647788dad0d9e32a482b8eaf26c23ddc6a391b91dca4dd44f58c9b256e1b6c79d86d51542192c6ef913114c6433a79dcf3b0d9546e646186cd20ae3bc48dc4f3b9b5a1b5479d8c670da53cee95b86db0dae0c0c6d686d526c61b348fe81bf21d602ac030864b1e7632e43658f1d18de444421984390bea356c7f48c27273e3cfc8374f1d94c636b436a89d726c61b346ef8cf511b21b2c4f58cf12416230c65492e312223c747dc8ef119c2453c8e88f091e1e4adc55086db219e3f3436c934512a20eec9174f3b9b5a1b5479d8d0d0d953cee8fe808319e21b5c03081bf02b24adc36d83031e7647f40418dad0daa4d8c3668cf50d9e309432586d719e201840ac81bf1bee4a6c95b86db060642ac36c90250b9a0ba4176937119963f1c8588c2103da4a4c8188cd522f62e8c5f18d731ab6444279dcf3b0db236b436a85cd26e136b69b186cd242247f436b8061256e1b6c6d686cf250a4b3c36981bf244e1b5c8fe92b70db64d8c366921100c24a1496786d3269606fc1898d351d42424c9999285232e497c3658fd90db14cce9998e29087245a46dd928b18561b2c6c78ccb1f8e42c461086d92526385a913c6d10296489c0ea931722b63d4c86186dd1e1a1b6416e80c318422ef45b39016a2b74b3c36991fd037e4ccc8ad8bbd0db1424e84986caa50b1b649428c010d954a169428a631b5a23643679363118632a490889111e3a474495b86db0dae))) (q (ReplayFast.packedGroup 5 0x40e48fe8bc1177e4b3c3698bbd0b9a052c0df83b706da0e6486f8e15241e36b28c9d1931c3a1b2c67f836d226a3f1c67886db199e4b2a678d1fd20721b740a581bf19e24c5c6f98d9104aa05f40c08c931cb9464e81c91fd259e1b4c6788061029606fc8c98d3f0db645dc366504b8db21b2c2e8904b207247f496786d3037e33c4030814b216a1b6c8bb86cd0c9610bc36c8bbd1fe2174463990b32382443c6ca8ded254e1b7a85ad1fd2072298c9678951216a1b4c678814b0db22ef477a932d23aa355c48889271dfe275c6528a39037e4d249348fa51c3a405436581d721524d742e88c3f21664704767910f211e412c51285bf1e264d5c8358f7f259541ae835903923fa210446b88550d96275c36981bf19e2052c9818d571222482c4a88ea52072235c4eb86d319e2355c4888951085e43bc88a89ed22b23bbc776934d22ce43c2752c6cd118a3a949888f5d1b82378a835c9ed20d63f347788fa2a0d740e48fe86d9259e49a436585d1209641ac55989d712a242d43698cf102962ef477a932d23aa24440df901526ba423c8e08a2526ae3b3c2dc85bf1fe201848598fc7108231cc61f88d71c3a42a40eb885526923e945318a39124e355c62891fd20721b6496792690d961744825906b1566275c4a890b50da633c40a58bbd1dea4cb48ea8911037e40549ae908f238228949ab8ecf0b7216fc7f8806121663f1c4208c73187e235c70e90a903ae4d247d28a63124e3dfc28789ed1f9a49c46448c991e2e3bac64a8b5f20362d846104c51a59631444f691151f9a456493891bd1dde32245219165193246a47918f171e523bac9308c95153d3bae81c91fd10aa1b2c51c86d90da606fc678814b2606355c488920b12a21b344628ea51eba3baa835d06b16f132568fe90391b2a4b3c3698cf100c206fc7e3814b1c3a325436590150db24c5c18991291be64ad41399281252606047e18d55258a352c7bc91a09b2b47f481c92cf0da6052c0df8e1d192a1b2c67890150db2018436d8d9506264a049498c33264a35549628d431ef23f9465e50b58d9642d482090e70db142d68fe9039259e1b4c678814b037e42d436d8f011c3a060c80a86cf0d9634d48998c8317fe48147f48d1906d24c2285ad1fd20724b3c369814b19e201840df8df3030642d43658dad1c2e15dc76750b5a07247f496786d3037e052c70e86cb2082439c36c50a9a3fa40e40df8cf102964c0c0eb81d121520c4485a50398d9640e487386d8a07347f436583b9076e40e436d92750da248849679041187606fc8b48ecd1a6a320c68c8f4f20b233c41d78db7230a3b3c9908da9219a1d546648b6d1726) (q (ReplayFast.packedGroup 1 0x4054365904121ce1b628f9c6d923e6174436551f3a3e636b2825d03923fa1b6482586d50b9a4dc496786d300c2052c0df8bbd23261b6482586d50d96) (ReplayFast.packedGroup 0 0x23fa1b5c88b86caa3fb47f481c92cf0da606fc82586cf23e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008042400000000000000000000000000044010000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008042400000000000000000000000000044010000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008042400000000000000000000000000044010000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 76, 86, 90, 202, 205, 210, 219, 235, 250] 0x400080008042400000000000000000000000000044010000020000040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
