import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1322240c809)) (.fork (leaf 0x14e25c47887) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf75e73cc)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xccd92242)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x124e42274)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb4561234)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10ce12422)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe05b9370)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13be704de)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2744c895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x101dfc260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd7da8248)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12f65727a)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbf57723a)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x11862926c)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xed5d3254)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 36 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x7a0d416825)) (.fork (leaf 0x19a2744688b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd2d9e33a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x129e4c496)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba56d2d8)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x112e1e26a)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xe6dc6250)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x148e8a288)) (leaf 0x1fa3ec7687d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a4688c9)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x108e0a264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1346614c0)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc5d84306)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x11ee36270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x12c8a8)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x161ebc296)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 2 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 28 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3205c0a813)) (.fork (leaf 0x1922a44c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf95eb3d4)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xd0599244)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13b8c6)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11b886)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x10f617268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x142e7e284)) (leaf 0x1fe3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d638c35863)) (.fork (leaf 0x16e25c49887) (leaf 0x2b9))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x105603262)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc257d23c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11be3026e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d93b0)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x15aeae55a)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 9 2 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 18 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x820fc1e83b)) (.fork (leaf 0x1a625c49883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfe5f525e)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd55a3246)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12ce52278)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbc5712e0)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x114e22442)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xea5cd252)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1468dc)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xb155b2b4)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10ae0e264)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x12689c)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13866927e)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xc958b240)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12163b272)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf55e3258)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x168eca29a)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 35 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 16 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x12223c0880f)) (.fork (leaf 0x15226444885) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf85e93d0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xced96242)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x126645274)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xb5d642c6)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10de14426)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x12789e)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x142854)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1021f43085d)) (.fork (leaf 0x13a25442815) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x103e00260)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xd8daa248)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1306594b0)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc157b2f4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x119e2c26e)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12b826)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x156ea6290)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 1 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xfa1b41e82d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xfcdf23e2)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd45a1246)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13c8c8)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbb56f238)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x113e2043e)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1298a2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1fa1f43a83d) (leaf 0x1458da)) (leaf 0x4007e8fa1d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x119802)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0x10c151) (leaf 0x109e0c264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x13f8ce)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xc7d8830e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11fe38270)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf45e1258)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1656c3298)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 3 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(bitC h 39 0 5 (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x13225c0c817)) (.fork (leaf 0x19623c45883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18220420831) (leaf 0xfadee3da)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd1d9c336)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x128e4a492)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb85692d0)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11161b268)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xe55c3250)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x145e84286)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x63e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106e06262)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdadae24a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xc3d802fe)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x11d633270)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf15db3b4)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x15e6b5294)) (leaf 0x78070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 21 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 2 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 55 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c24847)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f925e)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd65a5246)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12de54278)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x11d80a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11662526c)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x12a8a4)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14785e)) (leaf 0x1fe3dc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xb355f2bc)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10be10266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xcb58f240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12363f272)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12d82a)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x16c6d129c)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 10 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 29 2 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 0 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11e22c0780b)) (.fork (leaf 0x19222443885) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xf7de83ce)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xcdd94242)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x125643274)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb4d622c2)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10d613424)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe0dba372)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13ee764ea)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2744a885) (leaf 0x18c711620))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12fe584ae)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc057923a)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13783e)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xee5d5254)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1546a1540)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 20 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x7a0ec1682b)) (.fork (leaf 0x19a27446885) (leaf 0x154878))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfc5f13e0)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x123896)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12a64d498)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x11c888)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11361f43c)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x149e8c288)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1e23b4688cd)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x10960b264)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x108177) (leaf 0x134e624c2)) (leaf 0x1181f7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xc6d8630a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11f637270)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf3de0258)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x14c868)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 25 4 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1322540c815)) (.fork (leaf 0x115189) (leaf 0x152874))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xfa5ed25c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xd159b244)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x128649490)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb7d68236)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x110619268)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x1438d6)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13a25446885)) (.fork (leaf 0x16e27c4b817) (leaf 0x2bd))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x105e04262)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12581a)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13e8cc)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xc357f2fc)) (leaf 0x1161a5)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x138840)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf0dda3b2)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x14a864)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15687c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xff5f725e)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd5da4246)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x12d653278)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbd5732e4)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x115623444)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xeb5cf252)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x15069928c)) (leaf 0x1fe3ec7b87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb255d2b8)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x133836)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xdedb624c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x1408d0)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xca58d240)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12263d272)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf5de4258)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x14e86c)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 35 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x15e23c1780f)) (.fork (leaf 0x1922a444885) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf8dea3d2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x122814)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x126e4648a)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb6d662ca)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x10e615428)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x102a03) (leaf 0x141e7c284)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1aa2d44a885) (leaf 0x2b5))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1318b2)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xd95ab248)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x130e5a4b2)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x11e88c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11ae2e26e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xefdd8256)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x157ea8290)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 1 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 36 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xfa1d41e835)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15587a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12f8ae)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd4da2246)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12c651278)) (leaf 0x1e23b4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbbd702de)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x114621440)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xe95cb252)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x14ce9228a)) (leaf 0x4007e8fa1e83b05e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb0559232)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10a60d264)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdd5b3364)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13766727e)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x120810)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x139842)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf4de2258)) (leaf 0x1ce35c63887)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x14d86a)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 16 3 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(inc h 44 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c628c31823)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x153876))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xd259d338)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x12964b494)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb956b2d4)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x13583a)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xe5dc4386)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x144858)) (leaf 0x1fa3ec7a8ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fe3dc5f8b7)) (leaf 0x115197)) (.fork (.fork (leaf 0xc214426849) (leaf 0x132834)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdb5af35c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xc4581300)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x11de34466)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf1ddc3b6)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14b866)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 2 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc21742884d)) (.fork (leaf 0x16a2744a893) (leaf 0x188f0a612))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1308b0)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x124898)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x13d84a)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xbe57523a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x11762726c)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xecdd2254)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x15369f28e)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11a884)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10c611420)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdfdb836e)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x13b66f4dc)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x121812)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf6de625a)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x14f86e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 4 1 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 29 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 20 2 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd212414809)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xcd593242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x124e42482)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb45612c0)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10d613266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe0dba24c)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13e6754e8)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x16a2644a885) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1025fd260)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd7da834e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12fe5827a)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xbfd7823a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x118e2a26c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 33 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 11 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 4 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x15229c14827)) (.fork (leaf 0x15a27446885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfc5f125c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x123816)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x12a64d276)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x11c808)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11361f26a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe75c7250)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x14968b288)) (leaf 0x1fa3ec6e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23a46c8c9)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc214424811) (leaf 0x108e0a412)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x134e6227c)) (leaf 0x1161f7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xc6585308)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11ee3646a)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xf35df258)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1626bd296)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 37 7 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 19 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1a624c29813)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12e8ac)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x128649276)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb7567236)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x10fe18268)) (leaf 0x1fe37c6785f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x143856)) (leaf 0x1f63ac6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19231444885)) (.fork (leaf 0x16e25c49817) (leaf 0x2bb))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x105603404)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xd9dac356)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x13e84c)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xc2d7e23c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11c63126e)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xf0dda256)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x15b6af55c)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 2 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [103, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 11 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 5 3 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1a626c49883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xfedf625e)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd55a3344)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12ce524a2)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbcd722e2)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11562326a)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xeadce252)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x14fe9828c)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb1d5c2b6)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10ae0e41a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xde5b524c)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x140850)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc9d8c240)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xd219431825) (leaf 0x121e3c272)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf55e33c4)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1696cb29a)) (leaf 0x5209404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 10 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 35 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 3 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 16 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 19 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x13e23c0f80f)) (.fork (leaf 0x19226444885) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10613f) (leaf 0xf8dea25a)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xcf597242)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x126e46274)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb65652c8)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615266)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xe1dbc24e)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1428d4)) (leaf 0x1fa3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1021fc3085f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x131832)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd8daa352)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x130e5a27a)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x11e80c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11a62d26e)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12b8a6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x1576a7290)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 1 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 14 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1a625c4a893) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12f82e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd45a1340)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12be50278)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbbd70238)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11462126a)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe8dca252)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x14c69128a)) (leaf 0x4007e8fa1e83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x119882)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x109e0c416)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x136e6627e)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xc8589310)) (leaf 0x1ce2dc53887)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11fe3846e)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf45e13c0)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x165ec4298)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 3 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 16 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 67, 115] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(inc h 51 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x13a26c0e81b)) (.fork (leaf 0x19626c4788b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfb5ef25c)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xd259d244)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x12964b276)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb8d6a2d2)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x111e1c268)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe5dc4250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x146685286)) (leaf 0x1161fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1e23a4588a9)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xc214427849) (leaf 0x107607262)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xc458123c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x11de34270)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xf1ddc256)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x15eeb6294)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 9 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x19a32c2684b)) (.fork (leaf 0x13a25449885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x130830)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xd65a5348)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x12de544a6)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x11d88a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x116e2626c)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xec5d1254)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1478de)) (leaf 0x1fe3dc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x11a804)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10c611266)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x13b66f280)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xcbd90240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x13a844)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x12d8aa)) (leaf 0x1b232462849)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x16ced229c)) (leaf 0x9a11406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 17 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 7 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xda1341680d)) (.fork (leaf 0x19224444885) (leaf 0x150870))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf85e925a)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xce595242)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x125e44274)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb55632c4)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10de14266)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x12781e)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13f6774ec)) (leaf 0x1fa3ec758db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1f23643c859)) (.fork (leaf 0x1aa2744a885) (leaf 0x158900))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xd85a9350)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13065927a)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc0d7a2f2)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x1378be)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1488e0)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x15a2ac1682b)) (.fork (leaf 0x13a2344280d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xd3da0246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13c848)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbad6e238)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x113e2026a)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x129822)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14585a)) (leaf 0x4007e8f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1fa3b46e8cd)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x10960b414)) (leaf 0x1151d9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x13f84e)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xc758730c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11f63746c)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf3de03be)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14c8e8)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 10 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 3 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x13a2540e815)) (.fork (leaf 0x13623c45883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1822042083d) (leaf 0xfadee25c)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xd1d9c244)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xd219424829) (leaf 0x128e4a276)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb8569236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xb215424819) (leaf 0x110e1a268)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x128820)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x145683286)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a31446885)) (.fork (leaf 0x16e25c43817) (leaf 0x2bf))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x106605262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12589a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13365f27c)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc3d8023c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x1388c0)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf15db256)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x14a8e4)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 27 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 5 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xa213424845)) (.fork (leaf 0x1a62cc49883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xffdf825e)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd5da4346)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x12d6534a4)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbdd742e6)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1368bc)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12a824)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1fe1fc3785f) (leaf 0x150e9a28c)) (leaf 0x1fe3ec5f87f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x1338b6)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdedb636a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13a66d280)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xcad8e240)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0xda19431825) (leaf 0x122e3e272)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xf5de43c6)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e8ec)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 35 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 63 [55, 47, 127] (by decide)),(inc h 45 7 (by decide))⟩,(up h 127 [125, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 19 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x19e23c2780f)) (.fork (leaf 0x15222442809) (leaf 0x151872))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf95eb25a)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x122894)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13b846)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11b806)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x134838)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x14267d284)) (leaf 0x1fe3ec6d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ce38c33863)) (.fork (leaf 0x16e2644b893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x104e02262)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xd95ab354)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13165b27a)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc1d7c23c)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11b62f26e)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x157ea854e)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(prev h 11 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1a626c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xfddf425e)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xd4da2342)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12c6514a0)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xbc571238)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x114e2226a)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe9dcc252)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f42e83d) (leaf 0x14d69328a)) (leaf 0x4007e8fa1e83b06e0bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb0d5a2b2)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x10a60d418)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12681c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x137e6827e)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x120890)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x120e3a272)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf4de23c2)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14d8ea)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 10 4 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 16 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [46, 30, 126] (by decide)),(inc h 44 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 32 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x620b414825)) (.fork (leaf 0x13a23445885) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xd2d9e244)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x129e4c276)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb9d6c2d6)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x1358ba)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x1448d8)) (leaf 0x1fa3ec7a87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1a2334648c5)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc214426811) (leaf 0x108609264)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb024a)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13466127c)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xc4d82302)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x11e635270)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf25dd3b8)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x14b8e6)) (leaf 0x7e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 9 7 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 2 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 18 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xfa1b42e84d)) (.fork (leaf 0x13a2644a885) (leaf 0x15787e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1015fb260)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd75a7248)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13d8ca)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0xbed7623a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x117e2826c)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xecdd23a2)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x153ea028e)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb3d60234)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10ce12266)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe05b924c)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13be70280)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x121892)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x124641274)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf75e725a)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x14f8ee)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 11 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(inc h 4 2 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 1 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 33 2 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26926facdbd1bea26526dec9871b7a26226facdf51bde37cc4c1898512de25c46fb8917126e318c4b38df992aa206c4ab4c6398c625326fbc97112de243440b890e9be737bc6f9891c9bdf37bc6f289069bdf37bc63488f69bdf37ac6f788e69beb379c6fa4deb9bce37ac46a4de79bce37a44604de79bce37c46f188ab115a228c4528895110221ec3fb887c9beb37d46f58def1be63794634896d18c625344b5895712aa235447388f7120e247449b891712322434487890511ea239446988cb119a031423f87c898c737cc6f38de91bd637bc6348de51a06318c6f6891b115624d4460894f11aa24c4473891711ee241a6f9cdf31bca24226f9cdf318d223e26f9cdef1be623a26f7cdeb1bde23626f5cdeb1bd2230a6f5cde71bd622c26f3cdf11bce225a6f8c88f1b6e22426f6cded127937d66fa8de518d237cc6f78de91bd625444a9893d1a0624d4631891b121223e447488d9118622bc6f6c8a310022292631c93d121a20544874d03927a248c40c89249beb37d46f78df31bca31a46f48de7127224ec49189251a06230c46c88e911f2242448d891d121a241c47b88e711aa23046318897115602844514c63911e318c4484d039bd6379c45788b1114a225c68188909beb37d46f28c691be637bc6f48deb1bce378c48f8921121a242447c88e911ae236446588c3115e22c44518899002221ec4404def9bd237bc4624de9917236e445d4df59bca37d44854de591fa370c47f4df598d237d447d4c6991da36ec4774df59be637d44754df39be637bc46d88dd1196231445c8c69117537d66fa8df311bd37d66fa8de5119137d66fa8de9116d37d66fa8ded114137d66fa8df1111937d662b8c5510f137ce6f28def118d37966f48de5116937a66f68de9113d37b66f88ded111537c662a8c5310ed37be6f28deb116537966f48de5113937a66f68de9111137b66298c5110e937ae6f28de7113537966f48de5110d37a66288c4f10e5379e6f28de3110937966278c4d10e1378e6268c4b10dd377e6ef8c129bc330446efc7db181d374e6e98af89bbb374c57b4ddb9ba62bd26eccdd315e5375e6e98af09bab2bbc6e9c7d115d9374600488510015373e004884f00153736004884d0015372e0028845000d37260028843000d371e0028841000d3716004881d0015370e0028813000d3706000880f000536fe000880d000536f6000880b000536ee0008809000536e60008805000536de00087fd000536d63ee87d30fd936ce3ed87d10fd536c63e987dd0fd136be3e887db0fcd36b637a800a9b571bcc0054da98de2002a6d3c6ef00153696376800a9b471bac0054da18dd2002a6cfc6e700153676372800a9b371b8c0054d998d82002a6cbc6bf0015365635e800a9b271aec0054d918d72002a6c7c6b70015363635a800a9b171acc0054d898d5e002a6c3c6ad00153616355800a9b071aa40054d818d4e002a6bfc6a5001535f600586a3001135ee00586a1001135e6005869f001135de005869d001135d6005869b001135ce0058699001135c633c80069adf19dc0034d6d8cea001a6b5c673000d35a633880069acf19bc0034d658cda001a6b1c66b000d358633480069abf195c0034d5d8caa001a6adc653000d356632880069aaf193c0034d558c9a001a6a9c64b000d354632480069a9f191c0034d4d8c86001a6a5c641000d352631f80069a8f18f40034d45800e18ec0024d43800e18e40024d41800e18dc0024d3f800e18d40024d3d800e18cc0024d3b8c52000a69cc515000534de258800a9a6b12bc0054d33895a002a698c4ab001534be254800a9a5b129c0054d2b894a002a694c4a30015349e250800a9a4b127c0054d23892e000a690c4950005347e24980029a3b10dc0034d1b886a001a68cc433000d345e21880069a2b10bc0034d13885a001a688c42b000d343e20d80029a1b10640014d0b882e000a684c4010005341e1ff80029a0b0ff40014d0387f6000a680c329001133fe193800899fb0c940044cfb8646002267cc321001133de18f800899eb0c3c0044cf3861a0022678c30b001133be184800899db0c1c0044ceb860a0022674c3030011339e180800899cb0bfc0044ce385f60022670c2f90011337e17b800899bb0bd40044cdb85e6002266cc2f10011335e00482ef0015335600482ed0015334e00482eb0015334600482e90015333e00482e700153336155800499970aa40024cc9854e0012663c2a500093316151800499870a240024cc1850e001265fc285000932f6141800499770a040024cb984fe001265bc27d000932d613d8004996709e40024cb184ee0012657c275000932b61398004995700141388006995300141378006994f00141368006994b001413580069947095c0004ca184aa000264fc169000132760b38000993705940004c9982c6000264bc0d5001132560698008992703440044c91819e0022647c0cd000132360658000991703240004c8980ee0012643c075000932160398004990701c40024c8180de001263fc06d000931f6035800498f701a40024c7980ca000263bc00100c6000a63ac00100c2000a639c00100be000a638c045000131be021800098db01040004c6b807e0002634c03d0001319e01d800098cb00e40004c6380460002630c0210001317e00f800098bb00740004c5b8036) (q (ReplayFast.packedGroup 6 0x3ac436887d89ceb33c46d94d11884a1872758c7e10f961d443a0877b0efa211c75884d1098a133c3e38d111cea3ab4292802b0ace114c0544d118fc21e0468887c10d1e0b92756c02b02420c643ea8d238cba19646d84eb18fc21f2c3a887410ef61df46e68eb11a463ab46888e751d4a36c46a486b10e021f62752c8470e821f2c6aa86590ac61f542798319006a3a940534d118fc21e043e08d610f5e20f438787d69d5b348c6e6883d0fae1c3c35885c90faa099439887d89a47211c3f082e51a461f5432e86591b621e0434787c09a47373418c8d230d6217ec7564d238e021f62756cdcd0d623ab43eb85d70bb21f1c01882409d5b0ae415a87a69c5300bc20787c69d6b175c3584eb385ca32f46628dae9d5f0c647514eb18f96149475885669d4700d40904ea783de07a40f68e99106207ac753816f0fc21d043e587511d463abc3c08eb31b6a373c75a86cf06ea0c6418a877d0fb21f5473a8e290e3219743de8db11d5a149427484eb0ace086c69184531a22345475880ad0152038c2a2807d0fe21f243e384c71cfa1c2c7378e130a3a16e43f2841f09213ad675187e11d5e1e047598db50e821f2c3a88eb50a4a362c6a680e31b1e1df44238e750cba1f5401a8121014e02a427a84f118f6158c6ff8ebb0e321f6275dc7e10f7a0b2c17282651d731ccc3ec4d8f8d8a1f626c5c7e10e821f2c3a88db11c521df46c58d8f1d5a1ef2714c7e10f9635546a785631b2a1ef26a6cea30fc23abc3c08eb31b6a1d043e587511a9a158c27084ef1b1e048c3be865d1ced35363e587e11d5e1e047518eb31b6a3ad429385251b9e1e143c187410ea215546a6877d0d8a1f626a6c7410fc21f2c3a888471cea19746a687d5006a02a40538c7b1bfe027c04c85431d42067c09683771c520d9400781050206324466481c69d6b1f843a087cb0ea215a42b38d9509c213bc6c787bd02521df46ad80e31d6236c46a6854a9d671f843a087cb0ea239ac2918ea90ad2159c6928eb11d6604a409187f30f8e152c2268db11aaa00d43be87d50db21f62759c31b06321df43ea8d550cba36c2757cea30fc21d043e587510f821f0c75787d71d6636d473585231d5215a42b38d251ab63ac475a831b06ea0c643be87d50cba36c43478eb7907a0b9275ac12902461fcc3e3854b089a11146d887c91ac20aec3d54eb38e321f62757c7cb0ea23abc3a087af0e0e1f62758cd110a953abe3a087cb1ac21a047568d951b6a148c69285670a96356c6888db09d471f843e587510efe1f0c38a87d89d5b1f2c2b485630a4a3aae6ad8db09d4f1f843a087cb0ea21de43bd8ea702de1f843e587510f861f2c3a88eab1d5a3a8a755c8630faa00d47554ead8e2a1f62755c8630faa0c746c587cb0ea2048c7548db50e2a1f62754c7cb0a46139c2b44ea78f961d443a087790ef6218c3ea87810efe39d475182a1063a00d43a080a702de3a9675081209d4739ac3668db49d433804071819b0a8539d63e5865f0cb636c4292844f0acd3a663f087410f961d441088e9907b21de43bd88630faa1f6436e86c50db639d43bf8db50a4615a42738035024539d63f087cb0f861c546da85230ad200d473a4e9f9cd63a762708db49d333a643e54e9b88a6159a74cc7e10e821d441ec877b0da21f6274bc6cd0dae36d274ac1e904023892749c3f50f8d3a463ad87530f960d7c3f04e8f85760ad43e484290fad3a3626484b91b693a2e3ef87410f593a260158081014d3a1e1a0834b1d0b1eb43ef4e838e421f62740c0eb02a939fe1bf87910fc139f60ae8e7b826a04ec6d94e7982020c440944e77806a1f5273ac4e70246207c0924e7387821f82738c507026e36d46e78db29cdf1f6438c86c50e6d39b61df87e09cd71f2c26b85230ad139a62dd87ce9ccf091c3ea4e6598923162702ce0516e1398e7028b6e9cc338145b64e5f9c0a2daa631cc63147139766318a369cb7318c51a4e5998c628ca72bcc63146139566318a2e9beb37d44e34df79bee26ca729cdf7136139466fb89ae9c9f37dc4d64e4d9bee26aa6decdbd1325392e6de89909c9336f44c74e479b7a2632722cdbd131537ce6f989809c8737cc4bf4def9bde2592720cdef12c537ae6f5892e9c7f37ac4964e039c06244a71ece03122137966f289029c7737944804c6998d223ca71ccc6911e1379e6f388e29bfb37f44684e379bfa233a6f4cde9117d38d66f488bc9be337c444a4e339be2224a6f1cde3110538c66f188809c5f312c4364e2d8fba1e52715c7dd0ec138a63ed83609c4f1f6c0c44e258b821f3a711c0190f8d38862908e1d06aa1f2a70fc7cd06fa04d40c381cc9c3b14842968e1b836e1f2a70cc4bf0a85385e0f881ed0f961f3429085449c2b1d043bd4e138c5a1c7439c4e118e821dd2707c4db09ca36d2706c7d5045209741204e0b8e1a1cc2704c7090e160374703c16f02a938165b38dc116d1318e5158dbf145937ce6f789691be6318a6ffc09d013e1f2c6d784591b8e36c26f7cdeb1bde37fa6f9cdef1be624da6f5ce031bd624526f7cdeb1bde2462701c90d121e380603f87c9089202143e34dff926625244a58d03125937ae6f58de5120937ae6f58c6911e937ae6f38deb11c9379e6fe8de711a537f646588cd1bf7015c3e4842700a61f1a6facdf71bea26d26fbc9a71b8a26a26facdf5132e) (ReplayFast.packedGroup 6 0x16ac3e54de386f60efa6fec5490a86148c3a18f409bd31b6c36e816f024136f605d8dae9bdb37b44a24df59bea37de6fb8dbd132e268a6f6cded1a0638fc4a34ded9bda37c44548de91bfa379c6348de51c06340c4944df19be2378c717886b10d238c443d87ef10f936f66de8df31c82255c4aa8e4312de206c4b85041947605cc51e503fa07e1f3482087cf158e07bc562503fa07e1f8456385a9158941065638fa1158940fe5638f9f158940f65c48dc7171540ee81d87c9057e2ec281dcee3176140e65ea8dcd17ad40de5f387d90dba2f9281acbed1ba22fba818d0310f9a40d43ef8c2f1cfe30b281acc2d185e40c4819c78d0f9940c66178f7b185940be60e8e91183d40b63bb8d5d0c0940ae3ec86d90e7140a66658daea04f3a443a88e6ca04b03fc07b87e2a0472bec2e68afca0432c3c58885eb0bc21f9280fc02b0241407604880950fc5406e3a88778a03301e40418fb0a02f00ac7d650159f4e048a809c48109063ef2808c5670f95403e3eb8627090a188a801c7cd0b2a400a806c7d7084a172c311500b9b9636c2804c527030a1f2a803c47b08fa3ef2802cc411885400e2908ee8a00330543a38c169fff14847d44d619ac236c27fec1cd0f993fee07880ed0fc53fe611e87e29fef3e9c0944ff581e604046d94f6d84c23db27f9cfc110b61ce27f8c32f1b653fbe06e815c9fdb1f6436d8fd69fbb3f743f04feb8c5e1ce27f4c15f100e05727f3c9c909c6272a7dacfb502b93f963eb862110be187a7f1c299006a029a7f0c3ef0f8d3f7e0f681e903de1f843e58fdd8ea23f527edc7671fa9399e12187f51ccd3f666f48dfc9faf1cdc3ec4fd58f861f827e9c7e30052049a7e8cafb0bb62bf27e7c5cb0f8d3e0e7c187d89f9b0abc1598fb11b5e3f2e14682e49f933f247e04fc59f8a3ef27e4c2650fb23e0c3ea4fc78ea21f127e2c7d710ae189a7e1c5c10ada15227e0c7350fb13efe3d487de9f7b18843eb4f9d8f7e1f827d0cfa11f393eee15787de9f730d2c1a08fb78f561f7a7dac7f902b13ece2cd85a10f9a05d43e54fb1858e0b3c6d74f2589863c927d7cf9b1d9e3eb67be809b01513eae05a80b71b5d3ea63e585950ad132263e681c9191207327d3c0fb01de36ca7becf6b014e20447be4fa582ea06142a44fa38c16184c3f24fa1840216743e64f9f83f2081c3e78f9d8b461f2a7cdc08d00f202c27ccc7cf07a207c410e4f978bba179479d4f958e121e9a7c9c0c11dbe36ba7c8c0f501f21f8a7c7c59b0b7d3e363e58f67036e025407a87e29f171f1c1fb885307e13e26015807901553e1e3e58185036d3e1637d8db49f071cdc43087349f0312443e44f7f80f23df60418dae9ef73dec1c587e09ef71e143c887df070a1f327bbcf770fbd3de63ef877f1eef1bdc3d64f758db63a443bd4c7d9d220d543bd4cc9995e332463e8dae9ee71f2c7b3852d030a1f327b8c6631ea13dbe7a08f2f1ce53da616782e51ed23db631887d69ed702a43f880ac9ed309841724f67836a1f2a7b2c5a10b361f2c3e6818503693d8e3e58c7f18f606d27b0c5210a4e3d7e0e587cc9c0f037c7034f5d8a32147c06f81549eb714642e24f598fc21d442d087c29eaf1f840f883551cd93d563e4848f10aa12327a9c15502be324467d8db29ea31b643ba4f4f897a14a42a54f4d8f9614842d385689e971f843c1859b0f853d2612087d49e8f1f24247885909213d161ea81e304353d0e0ea81ed04493d0638c87151b693cfe1a083430a853cf60d987ca9e77119c23787e49d3b135c74e4f398a3216ea79bce010102152279ac7df03ca0d041d84f338f8e10942e583ee9e6320fc1d84f2f8e361c5c6da4f2d855e1f7a795c6db0dba048a794c7cb040e3c72793c0dd01be038c3e38f25888a150a74fc7cb1d3e15a2791c19d0e8e150a790c4450986152278fc66305421f5278ec1b10f953c6e3e387fb1e3300543e34f178fbe1d0475dc6871d753c3e7878b969e1b3c345f04f159e1e2e62789cf0f17353c467868be29e1f2e4c6e48b949e1b2f746e78bde9e173b9c6d885250a9139be27e8e6e9e130abc3ef4f0783e21f2c0f881ed03f21f3429085669e0b1f2c2ca852108e23b9c6aa8d530acd3b167628baa9e073b145d64f019d8a2eba77fcbb905b62eea77ec1730a3604aa77dc2af0fbd3be63e48ee71b6211ac2454ef782de04aa77ace910ea23b6c3f04ef39b9a0bf2778c49b015d3bbe2cd85c09ddb1f6431787071dd7146c3984ee98b1e1f32773c43d089636c2772c1b90f953b8e346868b0fbe0b043eb4edb9b923b6a770c36303193b7e23980c30f993b763e7849b0b753b6e167828a9db309143ea4ed7852e0a446d74ed58b2a1702769c2990fa93b463bc87751b1a1b446da4ecf852a0a3c6d74ecd8f9e32de2d085c0996b1f8465a8cb7077d3b2e3318661015d389e3e687cb0a62389a764c49b0b753b1e6e6833105f93b165d38dcb17513b0e3ec851b0d921cc2738c5031ce13b060f882249d7f086c3e74cf799ee33fc0ae4cf999f234040ae4ebd8e661cc46c88d9b1b693aee38987a69b1f038c0ce85429a9b19f43418db09b17036c077812a9c271f043f04e6f89f636d2752c5210f9a07b470f4ead8a42151a758c5210a8d3a9e63d8caf1d653ad66e687031d6935a63f087bd1ad21f0a74cc1ed03d207bc74c8ea702de))) (q (q (ReplayFast.packedGroup 6 0x40f45e04de79bce24a26f5cde71bd53f666f38fd8a0ff30ac83f4e3d985241fa818cc272061377e6068dde9c07302c6ef4de198123782844cbcf211139565e69088a11f2e0484750b996fe423a702cb651c0942de5b18e049cc72d8473150a596be398a730cb5d1cc1428e5ad8e609cbf2d6472f508396ae397a855d0ab162938e671c8b02a15738e457f4dd395d6374a81fcae91ba537765738ddca1532b946ee4ddb95c6376a6ebcae11bb5376656f8dd8a12b42546eb4dd595b6375a71cce391ba9425671c8adca12f2ad484b50939566425a84ccab1213142065579098a1372ab484d4f0f9556426a856caa9215942be55390ac9e2b3c5485750a7954642ba71cce39214d3c5671c8aa4a13b2a3484e4f139516427284fca89213d3b16543909ea1432a148504f0395064282859ca81216542d653f90b29e033c0485a50b194f642d271cce3921613c0653e8e399c72297a81dca631c7338e4527508d9c72294a631ca2718c5422e5148c629cbb289472e4f0d9446397272dca211cb53c4650f8e5a9cb3287472c4e579436396281bd0371cad410650b8e569c7338e48205037943238e671c89fca10f280471cce3913c540d64f38e399c722732842c9d11c7338e44dd4e4f9c7226fa729c9a11ca539464cf8e50a00340047274e4d9336393a71cce391c99400671c899c9c9725f47254e4792f6392a724c9791c9141f683e8e469c8b25d47234e399c72391283ec9771c7338e44ac4ded9c7225726f5cdeb1bd938fe71f8dec9c7338e449f502f928638e671c89269fb338e44954df19be23f62732cc471cc938ce4348e32a0f721ac7194ddf9bbe41ea6f0cde1205d377e6ef907c9bc337848005089a112421281cd039206942268449086a07340e481b5089a1123c4281cd0391e1942265e99088a0732f4481c508fa11e422a848d091211940f681e903aa11f423c7805091a1223c0a81ed03d1d89423e8478ba4a12342445d1503da07a2e82847d08f1e2542468488f14a07b40f4787508f970e423a848cb85212140f65c1903c9bab2b646ea5097a12e420284cd0992125426e84d9094a15b42b485450afa15e40fa853d0a7154242aa858ca792161318e63190829cbb39748514e5b9cb6429272cce59216d395e72b90b8a083410450a8e549c9b26647264e4592e639126f3cde71c0538e671c8e3c9bcf379c6f24e399c7238ea6f3cde718d138e671c88e11c6e229c71a4e339c6638bc43f50339ef640ca8a0cc45188e399282fc05520bd3f0e7e187cea0eb133483a4ebd9d7a1f62752c1e31d4941be220906ea0a307b48284eeb9dd61f6289fc2bb0fbd44f636c87d8a2773e3c3e74f659f423d927a2cf450f9d44e676a87cea26f37ec02c51358b821f3a78dcf1b1c4544ce0e787cca26307243e6512f838a1f32896c3bb0fc144ae2c987cca25316fc3e751278e721f62892c5c30f9d448e2de87cea24316343e6511f84861f5288ec7bd0fc1446e24787c8a233005c3e351178ac61f2a88ac5910f99444e2b587caa22315a43e5510f8aca1f2a886c48b0f91442e3d387dea21336e420e51078c4a1f5a882c61f0fad440e6e284b2a203370c21c4dff811e37fa87fcdcf0d8536de6db8402a1fb372414550fb877a1f8287cc1c70f9943de1dc87e0a1eb0f0c3f050f38c461f5a878c6090fa943be6e686b09c573a447154dbb9b76019a876c21d0f9d43ae11187cea1d308843e750e784361f3a872c21f0f9d438e1d887dea1c312343e450df89121f2286ec3f70f8d436e00987c6a1b3180c3ea50d78c0e1f5286ac6010fa934b66d38d2ca1a71f64130825d0e621b4c3ea4e71828639c2868c17b0a621f2a867c1df01d2055266dc15902aa04ec09a8cdb1b6543363a186d10ef5432e047807b0159432630e87d6a18f020401680a69cff3dec73f87cca18b023404d8daea187371c32250c183d207c43e687830fc142fe38e871f0fc934b66ca8d2ca17b12247c08d471ace415a6dfcdbf02d542ee2908f729be337c44545041a08228fa85cd041148142de8208a42a16b2a3c54950b3951e2a52858ca8f152142be55b8abaa15b2adc55e50ab956e2ae281fd03f159542a681f8acca14f40fc564503da07a2e3281dd03b176540e681c8bd8a06f40dc5f45035a06a2fc2800d001183140be8178c20a06340c461850a5a0822912851d041148d42865478a96a13f2a3c54c509d951e2a6a84dcab7157d426655b8ac0a12f2adc5615095a07e2b3a849d03f15a1424681e8b8ea11f40f45c8508da0762ed2845d03b176d422681c8bdaa10f40dc5f55085a06a2fca841d0411491420681f8ad2a0ff40c46194df79bee271283ed001183541ee8178c229beb37d44ef5079862203ec0945077866e0ce46d950758ba21c14358507387c20f743f25071806a00dc300506f9c021114053906d80561f1a835c4cf097a36d2834c6dd0fb13bae36d8eeaa0cf1d443bd50658ef6155c3e550638e621f62830c5471a26150a82fcdfb20ba3e0433f9056a0ab1a1c82a505d9bf60154244505b9b2a36d282cc0871b5d415e68d8db0a0ab1c1c3d75053815a3234112505183d207bc3f087cb0ea21f02696cd2d1b69413e38387d6a09b1d242a1504b88e23ba2824c5230a91411e3f0837d0f9941162908548a08711ac2388db09c87131425a8f409be70fcc3e34e3183e6) (ReplayFast.packedGroup 6 0xab46d7524f9dc61a243e482b70fad45366ea8b33169a42948598b2f16924532926c4c70f8d492e7c9846d1b9236c2924c6c5224d491e20287e4a0eb373483a52458d8a490e3ab877aa03f039480f52418b9e430a91fc0351dae029a91ec049009a1f8a91dc09f1b5d48d678f8299246a1dda91cc74f208548de7c98f5ea46b1b843ea4e319c621f82805c459201636ba90ec4ef243937a601280a918c204aa73bc0dd0db239dc6f451bb8f8e172c8dd8f32a437486c3ef5233a0d204a2918cb3f04962cf28afc5b122be38aa917cdfb00aa4432916c43b088e36c2915c3e51f1548a665d8f66a44f1f8477491211a66466a912c7551b69488e4e58ff513913aae6b58eaaa4432ee45dd82cb05a636ba90fc0352332048290ec4e71b693b8664e8c970412389c770820aa4371e0c7db521997fe41dc5fe5217865a36ca90ac4450f8d484e3e387c91b62410c21d8f80a42302b49058f710fa9483e3f0920d83da1f32905c0ad0ffe02c2904c3e52201481e23a846d1b61481609a8ffca3f711948fd4ff99ff2447a901d0eb106a439a900cc69229d47fe57d822b15f947f64fd813d13f147ee23487e4a3f31b6c3ec51f78a4612d42a351f581021f1a7d4c4dd09be3cea696c7cb0f9a459c2908d2d1f5147ce70e8f870f9947c62cd8fb30f9a080470d51ef81c2035c7d39199024547b67008e22a3d7141c2818db4a3d3360c3ba4e679cce1f528f3c43f21bd47960188e0ca3a71b6c8e9512d8fc23e7c8964f659ee63d947cf87e0a02b1fcc0739014a3c731ec6618daea3c31f248218f80a3bf1f248218f46a3bb2ffc5fe833d23b70cec3f151d9914600dc45251d79496402452651cb96f62d248518b792396423c72a8bcb1c762ee434a8bbaa38b2cfc59e91c50c1a1f928eacbff1e5e2ff28e9d0690db2048401a87d4a3a3272c07e89c8a39f1f3409a818122653fe611c8ff8a39b2dd47b68b72a3972df45bc908f1caa2f2c71d909117722eec5bb869321061f948e28b42a3933db483151c792ae02e44aa51c5967e185c59e51c3962208fc58751c19ece33cc77251bf8fc21d447ac87290ef546f66948d252221464e8c98fd6a37734ac7494eab9a2a3aaa8dccf6d04ba418c36c87d4a36f3e9c78e4df38f8e37cc42b90dca36b1d4480851b3992639d28b4cdfb22d146c62e590d4a35f1d646d851ad8d961b546da51aba2e638928d4c7430daa172487751a79e82449a7edc7291fb536363f086f90e0636d47a08eb91b1a3f528d2c6f91b69468e5dc91891775468606e8154a33f1dd46c68778a33736d47a0919aa33b19847a8519b8e9a3f528c4c6912311466618b83131b65465e5ff872117f946566d98fa70626049a75ac7430da23ad28c9c8651d71463e1e483d7231e1f828c8c62f0fad463e2cd8e24a04b3d047e051618faa19843ea85cb0db2102c8b04ffb9ff640946d9518d9d7a1dea8c5c5e70bbe1f928b3c7cd1cfe45cc8b351898d1e36c28c3c16f0449461616b82dd0fc5460e0c98e1aa3032cfc3088b3ca2ef2c8458e914b22ed442688487e4a2ff183c6d8517d8d8a1d343bd517ba0f239f28bcce7122cd45de59a8b3116962d1c852914da1462dec5bc914d1c762f2c72a5175a0d61f1a8b9c5950b42411a8b8c7d90d8a3f5c6c88776a2df3d043f0516d825e36ca8b5c37907021f842cd87cca2d314440aa51678a4244528b2ccef1b65358e7d38128a1e743248798d471ac636c28b1c37d0fc23d047ea51618c5e43526f3c1731dfa200c09450018f96444c88b85210ea2411a6cfd1071b3e432283ecb2b1689393e5958b40a1672c045894e399c722c626eacb0116313c5678a8dd4a14f429c6ea503ba07642ca842ca61216542c681d90b0a06b29848585037a06e2942820d04114a142364f289fe9e0327945025095937a273a726c9bd13a939167228e4ca15742ac71cce39212a3c5678a8f01207740ec8469037a06e421e8439035210a393c83e9000a0eb1b4c83a507d9bda41f27cacf950fbd37c66f88de6a2a337c48a84deb9be237aa817cdf1205d42ae6f890aa9c7337c471c50959be2425278acdf11e293c066f88f00a07737c481d508d9be2423281bcdf1206d421e6f89086a06b37c481a50859be24212727cdf11c9d40066f89000a0fb37c483e4fd99be23f626f6cdf11bd9454e6f891529c7f37c471f515f8b661d928aec6970ccd456e34b8414a2b31a5c22e51578f321e5a8aac20d04d137be1c6818a9bd737ac6f7502f9bd6257a8a9cdeb22a538fe71f902ea2a338fc8a84fd99fb2256a6f3cde712b5454e7ec8960a05f40bc4b051519bce25826f6cde71bd938f671e8c3ca0ff41fc61d514f9c7a30ea6efcc031bbd380e6028e0298d3300c7015089a1122fea72ace5517f5423e8478c68a17342e4634514da11e2f0a702cb511c0942de5a890b6a2972d3c85b5149964a2ce28a3cb23167145165928b3a9ba7374c58650979ba62c2a81fd03f1615427684e9096a12742748494f139e26424a8a1ca5b14e138be52d8a7298c7283c6314e479422318a845ca11211537d66fa89f69c9737d44fa4e419c82392a6f7cdef1c8d3f667ec89409bcf379c4a0502f9bce40ba71acc3f188538ce43d8e329c6f21f4719507b90f641ea6f2c87d20f540e681c8bf8a12342446f24c69a1222f1271dd091177d40f681e8bbc9bcb)) (q (ReplayFast.packedGroup 6 0x4dc682191df21c219f47735147a28e45da9b7c0dd1d4533767a98cdd02a94db691e815aa6d71d2c1c890331d094da63e7859522514d9e3708774a6cb1f847cf8e6ca6c701440ad4cb9814e32e405853298f9605d499451b7a36e1f2a9b0c29d05361dd26b2ce8b1aca442a9afd1ad0ef94d7659392a721654d6e6da933f1a52444a9acc2d50fc5365e6da8d970eed4d5e3ef87130cf63efa92dd25b0f954d56731908f16f24d4e8518e61252e2d0a9a8c7550eed4d3e1aa8376a69b209c289534b9c264d261699348a36b46d43e55349859646246e18daea68f1f343c19114a45332f491451e5a3ca1f529a2c2bd05760ad43e487d7084a367a688c7d70b9634429a1cc811b5d4d064f591d121294cfe6c38d251b694cf68888d5f22254cee86a8d0521e14ce601a829901514cde0b790e699e333cc6788e729daf431476b80a8a66b00dc054533392ae255494f8f930f994cc65e4932fa0723002996c923011e2492995ce5126014ca68628f669eaf331c6628f56a64f08d43e35325953e161c54e531393f613fc4fc508f96f6423c71d9312a63b4c745885307855a4c647679306a64700dc20687d505324c8675380a6a63f1c243ec531d8bd22c3a98dc5290a914c661588daea62f410c3e6531582ee386a8fac7c9245a47d28ffc4c7088a150a952d2a523fe1f1a989cbcb1ca94c464e5921d139141b626584c720da0482926c02b2499475e5258a4d23ae14b43e6530f8a52151a986c7cb22262174887530b8f9614848895191866646443ec530983d20892983c2cf05c94c167d882e4a6071d1c1a0910a9edb3db43ec4e538b2a166c3e583550fc13fc61958ff098c710fc3e44d67a1be359c7c04e75992239d2855c299005a02ba8a6c02d218a02ca96ed06906e21dd27d6c02d1f593b7e3f0874f0d221e0c70952ff82be4bfc0aa51d9a3b23b7a96dd2db25ba45328bbd2db25ba45da8e5d2db25ba472a848d2dd21214a3694691d92155421e8ec928d210d392e7258c629c8f392c723508b9c96422a6f8d1d91be145468ec91509fb347647ec4deda3b237b271fd1d91c7d39369468e4c9bd737ac729502fa3b240ba85cd2dd217138e694691d91c7140ee94691d92075423e96e908ea1134b6c8445095a51a425272ad2db1ca940e696d90389c774b7471d503da5ba40f2858d28d23b242c278ad1d9251a3c5281bd1d9251a40da980d28d13814bf694689c29bef37dc4ee504f856e413c97e52ff99f6325c6d952fd857e0aec8854d679a2a359c6d852fb8e124b340aa52f99f3e1f842d0859b0f963a543e6526b8fb21c249354e9b9d361f2a97bc7df1f760acc6d74c9d82aa05746338c9d0fc54bd619a8fd6a5e716a42cd90eca5e31f24821911aa5df18bc3ec4e0780a2381a976c7590ef14bae3ef874124a54ba628d85c4a5cf1f843a8911c9ceb33fc73a52e5888a130c2a54cb5996a32fe65f8ed8a5c737ec2148154a5c308bc2e687d4a2db04cc8b652df967e185459e4e4181ae03846d94df98b8e430a727d2971c9d37d633f878b1f7d43460bf90d10f99392e6fb8e4b13c237d44e48823139537ae8ec8deb12e225bc6fc8e40a52f2d4c94b8b54a5bb2e7414e8b9ea5b71f645fb92cd17e937de6fb928d936e038c4dc4df593b637d2720d02f1c8147fe8ff928d0fa94b666b28db0a5af1d3c6d852d58252200c095529da3fa4a743e6515382f2454a82dc6f920b6464a969c4b70f8d4b463ef8e7f21c54b3e57d822f15f9454e0468f669a0716542e2507ba0f60f8c7194e3f9c7e340c8a952cd866a1c2c3ef519ba3361f82965d1211a3644526cbcd9721e14b263e68e6f22294b1e90e9110a58b1dec4318778a3d333b470d4e319f3e38c26bfcd7f23d14b0e1ab8e1aa5831d5c3bb52bf8a56151295ecf1f05c949fe18a927ea5770cc47a95217862a0c4490b92b6a573346474952b7862a0c4473e50cf80a2433a95acd4b1aaa410a959d0771ce53a7e2908e9ea40b1f340c09204a5633b9c7858d4b0a853a0e5ff8e8317f94abe0458dae9d4f3a9c054525185624942956c25b0fc54aae09d8ffca55332bc862520d9e9a4832953cb1110722c3a952cafb046a2bf28fad043221938a6714840d23ea029a872c1f121c94a8e0f490e4a5431d047924edfa05e255c4aa84751dbd4a7e4ab847312a94a764fd8e7113f13b860dd8ee0a537248c04e89249fe73fcc3ec4edf927a454476f8922a533009c04b80a8a52f2cfc41d8b3c9dbf24f48a8902f124a255476f9270a52b1f846da8f410ebe3f52949c13900920562948c09f01514a3e83d83e71c654a3657d85d315f94a2e3ec8db51e821b1c89352898da64a1e2e890eea50b1f5418c803501523304941d11f106e3b62940cb3f167a093c12487e2a4ff0c446d95269806a49a293ecf9d1b22384a93dc3591ecd49e6588823b161d49de1ef927587b61f92929d2530fbd49ce8578b791bb2428c5828b49162e2cb2938c4531bfd49be83d83e91c6549b66728cff1b6549ae7a08fd6a4d30a7c053520f8f121dfc907526783da1f8292ac7cf24aa05bc8755265898a12d46da5263811e36ba930cb3f049a2cf292fd0c5015949762d2925b8ea2444292cc92308a6249292bc7cb218a3d9c1ae8daea49711d492552558f9e495441a816f21cd49563ef924f0f9e1f843a08e990f9a494e3c18fb6a4a3) (ReplayFast.packedGroup 6 0x3cdc0f290e305760ad415982af06561f243eb87d9271638940b9938d01ba44f473b91af00f6444c76792911b5d3cde3ef82af0f9e16d475987df05760ad43e487d7271a1f7c15d87c91dc60acc97c91af0f9616543e681db21c64b3479b910d24964e740c98f5e9e6f438c96687df056a1f5c15d87c9084a1f1c79b939ca7471d0470187cf1d661f7c2a0853f05760ad415787c90fae4e8c97b91730f964e348d752f79c0644d29d1c7410fbe0aec3e48ee3056a1f5c1c982af072e1d1c70187cf23963acc3a285410a7e14f42da93a3221a4e3497b807b1e6536b66d68fe4a74705cc971842501ca1f1a823d0470f9546be89f808700f6431476780a8a27b0cbc06e81a1024204ac6758c931b6544fe05380b1011a3b3a7e7c03700563f3c7f0504788b24042759c7df09360aec3e44e7786660cbc19587d71fea4e3409551cb8e8221243ef539f9b46384a99dcdaf218a027c8da525b820203ec92d507180563f3c8384ed78f96431476b920b18fe3d9a872c3cb21c9380e70187410fbe07841eb9336a7334e043f04e038e8214fc29e85b90b6e380c9cc807d010e01ec79b87c726764e7c8e587d6a73f14fc2a087410fbe07843e4939f07ae14f43a3842525ee1f6473b9063239246443ea82991d6602a297bc7c90e821f7c3a292f721c637241478ee30152443404f809b208646d4823533b8e821f7c1eb87c903c21d142a0853d0e8e4b348e592f721c64b443eb8dc91dc6109488690430f9a0df43f0933b02de08929ccc741273244fc3e44cb9a3221f529ccc7470e821f7c0f08e030b6e1d142a0853f0a7a0f5c9cc8cb9259a438c89f8fbb23963b8c3eb910d271a3cce15980a701623ccc78f829b053243143f087d5227a1f2c1be87770eb24c5a65cd39f014e02c465c8299052a46bc3ea53a18db2418a8d7c7410e8a44fc7dd91cb25ee3b8c8628dc3011e44347f287cb202235bc8d7539fa3964e343eb539d8fbe438c19987d7273a4e34053539d85321f5489e939ba322418a9ccc7df07ae078423d939921c60ccc15787d7084a1f1c01580e9014e02c40d08c851d9d4e666fd83d71cfe3ba41be83830fc23ccc015816f0f8e08942118425037e05646f9c3330fad3cce05380b1052a3b3c8629393811e46d299dd05103d23aac8da51cb8e820ad43ef52cda59a1f62701c7df09360aec3e452f18f923b8c9785039a072380a6fbcdf713e54bf66fb89f09bd737ac97e51cd9246249494d92710f954e4692782c30fbd36364328d8ca05b196481652f78e824bda82dc70320b54d6e6c3935aa647102499151f18b4247c26f3c51b1bcd409681287d8a17b42f43e4538d80564e329bbd3770f914dce9b987c8a60314643ec4f399e721f3a6facdf50fbd38a62088e28a4bb49743e551c9a59a472296ec74725b945a60719168a327464c3ec4eb5899e3ad2937d26f0f8d39468048ffca7031f340f6837d1ff9392e36d87d8a34b1c0c8d252a98e063d02830c70722154e269c488210896038c3a28542a71320840719389087a41842a4852b0f9a07743a087dea7134e240ee87cd03c61f3c95487e10b36468c54e882123ae29740a88a13028e27e472591432702265c6f592fd1bee079c4b7929f205e3924728930113b227cc5058f0d14b229b4849849b127a126424e8bc715aa053c0718b530fae4e444f080df1e4e27b43e38a07088a3f447888549207e295c2908a690f9629dc84f8f03253647448408f0f1be2274c8548dd71c8a27a45848b07212a280c590908d1cae45148208a55206a299485390b5215e37645828b1d1baa2cdc59990b7169a42943ec91cd232e39947128e350a2e472c9ae933b07a6301c6349394a6772f1c8e68b7b16a62d248518b791c762f2c7328e350fc2465c3eb87c7088a4e343a38c07267602a4634939527260c643ea8f33080a47145a1908316ee40f45e490391802378483f8741186d4e4e9c981229a0b34146838df2a72f2c442f88b0ea6bb2cb4597935d1651472e5a98dd516662d3485287d725b6423c5888b0f16f2428c5a39181238a17c46d8533ba32e47345a987d705360a6414e93950faa2c9c63486d90c5e172c596933b23954e566128741186e453a9c9c1ad06ed4e469c481dd0f9a078c3e792a90fc2166c6cb87d8a71f0abc15990c49b2f1f3c28d9134a5534e049c481e30f9e126c95487d6a5df166c9b2538b8f9e146c89a52a9879207743e6882101c6037c3e384451e4e15243a385210f961d043a18efb25524e349c58e91056643140548299053a1f5489e8776a7170f240ee87cd0a421f2c77d92a90a5214b406f87c701c24e2c14c8295053a1f5486285cb1e7a3e9c3ec92ef1ba21b646cb538b9df607743e6852127161f2a9c6c037006a3ccc3ea538b81520acc86252a985360d541bb8113014e4aa405453898fbe1d0479353878e0e49ce3178d10a68340bc7248e5126021f2c53b929b1e0637c47878e451bae39349a08b0714062c6c72b8b3114aa2d3453290a5216a49cc84753818fae4e043ec53859aa61dea9bdc7cb0b2a4dea9c1d0d71aa2435274fce9f0f954e069c086870e0e037c3e3937703ce1d0488553818fbe079c06f87c7057a4dda9bfc7c7088a1034799537da1f620bc87a537b8a424cf29bcc7cf0a3639a29bbc445084a437a9bac0df0f8d408e95290230fad4dce24d844121bd)))) (q (q (ReplayFast.packedGroup 6 0x49fa7c7cf8f0f9d508612c825f0fc54d7e330935e9d03038c9b18051104a3a026f5c9971bd54b3e25f8eb09fa33f4496787c6a83f37248215225a3024b7c9128db0a83b11042a1541b8a4a1512a0cc7470e82438a6b0cd9b1ac23ef2a0bd2df1b6950563cf92d0a8271f7c3c48fbe9ac336a46d28fd49ab335646b05049896a41229bfc7c709864dfa6f2c7cd0a42410c774530d8a464c3271bce37001a3792a08c4770f99503e8fe8a02a54f2c8459a8b37164e4a9c58d540d94d23c0a998ce3b207a2f2c998540b86a639b29a1d32f228237848188c389d1f3a3c9a152898e92133c9445407a80e1f7aa04c7d90c5e1c1c83152b3a5661f82993c5d3264d501e67c832b21c549ae834926aa80b2dd47b68b72996732cca01d0c5015150069f481a0a7ff4b343d092d09be710946f953fd8f9643148db51b9a3721f6278fc7c921be3c7c7a353fba21636747db53f98f9e44a49b4859d1c354fde3ef8fb710ce3a1266ccceb02aa33647a953f5a4fe0cfc77953f38c5e0ad43eb53f18db200d43ea53ef82e6146487353ed82de4dba9f5cb1721462ccc5a351c186fa075c87152a3a5461f3a906c1f12419478e05391e301514fa69f491c102de1f3a9f4d1c1105a0e7c87353e79cfe0df477453e5896a13143ec8f41222b1b6c8c94da79b4e368c88a53718f924dec9b853e38f9a492c87c53e19a9a37e2980c7cb1dca20bc79e4fab99023d7a99dc02d0fa94f7e3e685950a42400c6d5cdab2255431e14c90c69e3f1a0c82151a98e2246a28e0c3410e8e47043ba8f1f0db61f6296ec6db0fb13c7e3a3834123821dd478f87d50db21f6278fcf1f033e4b749da849b1fc54b7615d87c89e3f47040ce8f1f25ba1f5278fc34123821d1c3ba86d90fb147068e08f1f27be1f2c1a7819f015a0abc86251c1a7be1f2c1a791c1055e43128e0c3410fb21d1c8ce87d527be1f2c416819d069a470499d87cd0b3a3eac28d85c509360aec3e44faba33a1f5499d87cd0b3a3eac28c85c509360aec3e44faba33a1f5497c92d501f63d4c6fd9342a7af3ad43e34c8f991e327299dd2f91d2a146c28c92d527ba03ec99d51c186821f643a3919d0faa4f7c3e5838f105a06540ce834d1dca3d9c8e08e911eea1dec86690690d8a3e9c6e88db527ae048401887c708863d3c3e68ffd19f6493473e53d785761f2424d93b49f3f4b8c3eb4ccb9ffa3d7c73a8ccb07894f6615790c4a7bf4f7c3ec53dba0d6152a9efd3df0faa0e3c1a0882d032a0d3c0cf8747233a1b647b88f51015a1dec32e86591d221d5c3a887e107924f6c9ec8e890f8e11147cf912927ae07b43e685212086152c774912b1b5641aa7cfc7e10b2a3e7c9b28ccb1ebd4f660cf874706824f7c3ea8f71233a4f6c0538ee305760ad43eb862f0db21dec8ce80370eae3dc49ec847b08f23a243e391bb234a34429ecce89279e1f1c212910ca7b70aec3e452438d9a490a9efd3df033e4f6c14c93d8a7b7126c15d87c8a7bf1f649ef819d032a20b41c793db1f5638c42e292f90a320e8c0ae4fab9ffa16542e293d702e60e743ec851902b94f6e0ce834d27b639d47d5817325aa146c3ec4fab8b8a4f7c4168e310b421f841e5838f0b2a06547af87cd27b6067c7d5829927b13eae3f0834d071e3eac9b28ced1cf53eae1a782cf1f623eac06087c908823b8c88d53dba7be0e3c4168195033a0d3c0cf93db2602171471885a10b2a3d7c3f087cd079639cc87d8cbb19963ec47d5920b01821f242208ee322354c060b992d50a361f629edc34d033e20b41c793df27b617140b9819d26023f8c1d181551bf64d0e77182bb26e54f6e71885a10b2a1f843e683cb19e239ea9efc38f105a06540ce834d225239a49b485a102e61f343f093d51ffa4f7c96a83c919e239ea96ed2dd27b5332e6658cbd26854f7e9bc87d8a7bb3e9c96a53db806a04829ecc035014d4f5e2e2912902e6089299dc32b1cf94e4e862939326754f561008f9f0f9616ac3f04eb380623aca9e9c02b014d4f4697c8c9ca49b0aec15a87c90fae4f3c926938ca7834f047fa52f9842605cc97c8e24a79f111401587c6a3d339d48f44c639bf6015463190de9ba729dc6f589d71bee27b45068f0d14b229b476290811c8e450c78990a91ba62c248178e492656274c4f48a091e22295c5348f031e1e375c5838b21228a37c472290951e02395c52a8a65216a42bc6ec8b05163a2cdc85b9340a79b1d643bb534f85364d3a9e5cc670fc54f2624d85c4a78f1b649cd53c58fbe1c2474252018fc238d48cb9200a7374b349cd5337a66e1f3a9c8c2b50fbd3cfe2a18f3f0e961f7a771cee327221f229e1c0d902fa06829e0cdd124394efe091812b01b249fa9decfa71fea44429ddc5190fb14ee66a690dea76737ec9d953b7a2e63ff2963d2c70f954ed60b9816f1cd14ece77180c721bd4ec673d815ea75f3b8c9d6ce8f0576437a9cec70d273a1f5a666cffd199a44ca9d5cb29254e2c9a9d4c727274f3d2c6ac8f9ca74b1b7c3ea4f379e6e1f32799c0350fa94b263e68d790f124b2297bc2b50fbd4e7615a87dea5234b343ce92d09cef1f7c41f92d0a0971f343c5904aa27b07643e64f378f06166c77453a385920b143f14eb3863204828e5c5db0f8d3f3e01a8fcf0fa93f761be8fdc9c071d1c3a08e030f9e472c75987df0e8a150429f853d2746) (q (ReplayFast.packedGroup 6 0x1f2a944c70125114df69be87e09cef1d1c73b52918e8e4a42a60cecf24bd52fe368870320c541863ef868720c152f64fd814313f152ee2ca8e24a8231f545949279282150263ec86df281152ce5dc93491775415e3838eeaa4eb126c89452a7966a4a9c594544b8a16050c0ae4e599cb2512a686cd0d24e93aae7558d6b20ae443a931d263052252caa24d3531bc240c29cfc7e10ea24e7c9734dd9a1a23ecc8da4e578fae2d4c96f9352a14b4294a1c50a9a15250f26ebcf0f1bae50fc7808e572896299485a90af1bb2512458e908b1e2640fc590914528ae450c63490a717fe2ff481a871b20824bf4846501582aa0cbc97f5355965a4d52947d28f0f8d508e6c5942324fe4052961c7cb1f4e4b0c6d954b99eda3d22998c72f0eed526e501949b28d94a5e2d085c4a4f7026c93d4e0582424b5418b93c0a16f42dc7029297169548c63eb8b55246148ae91587c6a4b349646d89083924611644924cb7996e1f3a9a9cdd526ba2ccc5a48b4326a6420ca1d9447266152d62d094b50f9552de65b87cea96b0d5c07d91f0a967027c0574f2986ba3ca269acd351f1552c626394af8e82150a84ad2191b8a4752a36c7cd153a4bf4857946ca65733d488f549ba93642d2724cdf71e1a5104536908b1d8a427481f9437205e392499589d313de281c788944314d23c0c7878dd7287e2c848a289e91406395ca258a65216a42bc6ec9449163a423c59b946b214e40d4820908d212a39146f88923124a115422b91c4a90737c4a4154ad8dfa1c3c6da54ab805a029a81dce7b207636caa54c22d1cf540ee1c38ffc9fb337dc7869441286e40bc724932b13a627bc5038f11288629bc49e8fd91c8a42544f58a031cae512c535909f210242a4a1e908d2082299c8508f0f1bae50fc84794491bb242bc85a903b253629d2a53c40d1ba552067229480a2bf457c2d65153a2a61f2a737ce6f0a2552963eb8b552502423aa51c9cb2782272286cce4926554b0636592c0a1e343c442990d8a46348c484752878daa4a1a9a3d0d11f664d1aa50c7d90db25022a4fcfb30fc146c63e38035006e4fc48d887d4a8c3518484a549d9406526ea318a64a017248c492809f20154aae1c092aaa933037c015942d19b204aaa16c02b2859525e091881f02495256198832d1f4d524e091812101c23e9aa48c311062a4ec672093b0a91f4c9c86d523f9aba1f128abc5ad1c5a455c2d7520ba416023491f548d8f9e1684894548b9e3a20ac79e54899f42166c7b381830f99402e491892524b24cb480554839c8a520a980c1792601521e09881d09b5b36b428954859ff604a2a3fd47f214d520e8539481a12a51fea299034a8fb4a7c6f850a3a14650eaa3dce45212950bea1782b70fad394672887cca8f31e247bb540b8fc20df4a0554718f023eda900d2010fb149865aa87d719ae498490c9470a8ef3bbc3e74d63865a0cc46b1542fa85e1f62a36d08d1bb24104a249035163a429ca364cb19962436aa3acce121b5450661c9140a8e7512c72c91fd211951c68478c68a8df1f2c29091b4a8db2cdca3551a9899246a2a35cdd516664d749aacb4d26a938de71b87c6a6ab38149aa54699922324c7fe5467a106511a9abc7df0f024d5aa32cdd7287d4bf64fd91eb13f1391e3ea8b2720422cc4723535985b24d6296dd2db1baa4eac59992fca8c7395ca2554599bae3764a1f9458a2f31f342ca9178a8c337c4722530f896a4c3a9fbc7df0f064fda9bdcff526f5517e6ec9448a8bb35b47f2545b9eda4322a2cd449211d471e8e38954a8af3c0472b944b14ca42d484d8dd7287e423ca248dd928ab42bc8568a9d206a47f4a29d08d208151468349062a89f50243ea544d8ae2151a8a1cdd516664d745a39353168650ec8418e3b288e2f2c81e8bc92071374e74e84f8a04736046c49382a073301c81c51d782e6037c0af5405a80a475c4cb90231ba54d76811935ca657265c9955147a80a451a9a0d1d7132e408ca029340a5b7408ca0292daa51b475c4cb90232519421e4cb90869c8b265c7225097a046425a859d023216542e6a0290b89c73475c4cb8e389bab408c6ea503ba3ae265c81d50b1932e475c8584f15a3ae265c78a503fa04640fa81bc99723ae40da820d1d72081422e84591d7228538be8eb908b1c5d512e8eb8a54a893408c5825447a80a2dda6fbcdf7141537ae6f589d8a88b37dc5065443a3ae295aa20d1d714b150fe8118b06a87b408c584543ba80a2de2a1cd40516f550de6f589d6a86b1d1c1a08546a403301c9005433962217bc587541196622c5c97ecb4d25f9471e4ab91c7282150be15d942ea86305cc28d8de719b20482a17c7df0e0e3b8c3ef8741221550b606f8120a35746ac3e7505980f641629f5c741283545de26684bb1b693aee75d87dea11f50145908b1d166e2d2c8528e05211e45dc5bc93ab27d550ae06e8e7ca8530d5470d4fd1a7e23caa6b4cd691b613e163828f849c8f2c5c97ecb2d26ab50149aa539d8e124e729aacb4926a936f63e4842922193f2e1678fca990f37b46f88e3312ae25549998c871b7a1f22941d2830fa9422e6fb908b25fa1f34723931314254bf66fb91fd211537de6f58df713ae4bf48e887caa5fb37ac6fb89d725fa4a967f389e0a047408c3ea92a51fa21f5a845ca0b2115509e26494258e86150aa11c1211b16) (ReplayFast.packedGroup 6 0x1dfcab38d77262250dc3e691fd299a38bc503896f1d1249bc71f90d913a627a45018e5b14de424c81f83471d0624f40cc8c3506921d1c77182ad2a9a532492f92cd1bda1f2c53a947b0b423b1484690811cb242a45358f031e1e51943ec8c072aaa3e545aa8a132082299c85a90af28be553c0b99134aa9f4a9c58e8b31169a429406e883d178e4adcaa792930252055407b8cf5230a09445878b3d162e451c5a38b2d18d2428c5a18e3b28ce2f2c81e8bc9265e378483f8e35079a554aa15c7c70f9248b46d892b92219559e3a383410fb21f7c7dc877f2aca1f340cc83471dc655347ca92cd0e0236d4ab38dcf285605cc89a4ea79fc600d47534fb99dc63ee29d2c7d91eda09749d28eb8aacf1f341a087df209e1f2424d829b03320d241a38fa11f661684a5a927b0f9639ec666905924bd55961a087471dc6486a7f7c50902e64b343808e711fdd479e3e4842523cd558e6fd815aaac3197432c91f4a6234c448e887caaabf1d643be523f85aa48f26abd55721e2355c91f555d86324dba7cbc7d51f2e43c2a86cfa12a19333e67f8ccf1b65556e04580acaab31f348218db10f164482aabcd4f1aa61f12aaac7df209e41843e44ec9a09e3b243e4555385ca0b64a1052a796424a9aa14d4290f955216262904ca3d31c1c3eb8709259a037497d815d1dc601443e3804d009237ec06e83cd1d7e413c8f4829b18c602b4786906f21be380caa88089190a02340d087cb28420d1c2908c7702664b94a425421a8421f8c16a82e498c701443e3849b18c555461e6883d260d553e0ec942aa25f3d7c412912ea4e749cc3eb554d8e8e5382804c7cb1b8a14a43e69009070207a4961554b9f4e390477e5549a09e0aec3ef554590065512aa3c4bd1e9e380c98d5545a3de4f72aa1c3131cf9550601580a6a99f0a7414d8299299d54fe9668eeaaa7b00dc22f80a6aa774e843ec55399a4641c2a9bc311062a54b2a9ac7450ef9337e090812319be3e9aa99c319292d54c68c091429ccf33bc7334d698fc2148c2928f411ad154be3e380df024d54b67208e7caa57411429095299c06152aa93c74727d2150a7eece7f1fb9549609c815eaa474fa42a25461a8c24232a90c16f1d814e8631793a0a68715443bd51c3980e2f1c3ea8b2923862cc458b8b47165a428c5a1946721222f2c85c920118d23bfc8a7903d2685547e8668db4aa3b1b7c9cd504fa09e1f62a8dd01d0151546674c8224aa233f94a889104aa2f038c06e8542aa2b154c53a55139fea373490e5511845e1f52a87d04f0fb154367298e729b031d04708919f1b0236d27bbc29d05363842a40cdf714da3b148408e4d140e3c445348f031e1e37748458f13212e519459091451c8a27a4501946314ca42d4857945f163a423c59b946b25be429c98894809f831bdc7e08f769ac7358c0aa5485a90a1f8c097927eaa1752343f055099ca642ea66cccd902413a869348ea11d5d541e3be8d5d9aba43c2a82c523097a1522a81c5170b2e3892a80c0e301ba1522a7fc0e301ba41126acc10b24fe04fc0ad4f4b8fc21e0c2cd85290a563d047a58d591f3953f68348f6d20c5534e1ec83cd29a5413e3a0904e9d67037c75952778f8e49dc8804feb9e823faa8c2cbb9230a2eeaa7dd3c1222d53e601b91aea9ef18bc81554f59f42085471254f3a0660df474254f1a3464b6a93dd27b0f953c666418f18a89b51347124fff9ffe1f2a7e1ce691c063f0aa6ed4dd21ad53be2e590d699b3336409554ed89863cfaa75c0e309860482a74c17320c543c687887d4a9cf394c97754dd9b26537274bd0090f993f066d18fc09f8b36a47e251f7a3ee3a5aa55d4ab0f8d53962b88544a9c714842a254e19dc60e9c88554df8eb214946d854db8a86536c2a254d99a3a5362a6ecda520d5536e694918ca9b335746d84e8786821f7c3c18e8699b3042c66c544fa0d20c64a2754d7a04a1f829a1cbc9268553568a79004a9a751dc3f054d183820572727c173294139967488e530eed48069008e64a00b40147324e359c6a3992730d07d1cc238ec5e58e4f20713f4e7fd8fd2a0af09743eb8f6d20ae1f62686c7d70d0e344269dcd3b1a1a3a4a924c7d91b6a3d0492454cfa6ce1f5271cd28d1c722cbc5a48e54a99b281ca2254cb93a637aa72ad07d1ca953264918925265a48eaa21ccbd19864d92a20ce6d19db33b487d4e4f9792393c81e543fa7e21f629aed3f102414ff61bc837b27f946c601591b0a6031f2c04693009bab37549ae543d8a3639a283bd0771f054c560779314a87720cc87c4f0d804a029a72fcb4920fa398c72ace611caa2f2c8488e4fa8ce393c72f4e5da6a63782a23c1ed044942268fe8a9ca17342e48444e55a172395272fce5f288d5116a228e5c9bef37dc7865439a88a3c326f5cdeb13dd39366f589eca86f50dc4f64e459c8a3932731ce6328713986730943a9bbb3774a1e4ddb9bb650fa72ece5d28813c3678694409cb7396ca214f119e22510a930ccd124c140ee81d87cca8631464a184d8d9b1a1f62a44d4890f954f8669e93e0a7eb334c9fa54c7855e1f7a82dd05b0fb152fea5f87d8a97752ec3e75275a4ea1f3aa25c173289547a615b87c8a3af14648eb4ccf999e47a28e0c3cb2381439687287cea59335d49644f2381c63c8aa62c0e309a5363e3a38d8ea9873db4133548ba916))) (q (q (ReplayFast.packedGroup 6 0x51145368ec51cb629a478190992152518c53290b521365154a2c528d806605c4026825f1b7538e6a1b915121b2274c4f48a09288a29b47628a031cb629a478190992152518c53290b5213651949538b1d2ace2d34852908b213a40fc8a490b7251e38e44aa8f15251a37545a48e549fdf3d8c92f555d83f607f49404cf9904a056aab3cb3316624eac58b54898f960234a444e5fa166397a7e1cf1b0fad54860ee92b6a55707749554ccb80a23d72a59ceff29661f827c4c08d1f113bee3c78ee8a2af34846b8857b22ad46866fd8173259a14348d05537a59a1f6418883151b6637147c2816f2a6d3a3e18c87d527e61f62a9cc3190faa1f64386862f28a146b69ba92e2a7fb07c49fe4c5d8fbe00dc0158035279e1f1c3ea84250b963a4c97b8ee30576443468c8c5d0fb1367e01a87d500561f1c2e58d9f220e46b46b79538aa1f3b8ca8787df279e00ac3e384251d1e0aec8864e8faa1e00d43ea92f7006e00ac9e787c7084a172c7498d190fb2317601a87d500561f1c2e5862f18ba46c2a87c03700564f3c3e38425006a1f542e58e93271a14fca878687221a34643ec80350faa18bc82a91b11ae2348a926c7df249a3a3c3e384c7088a108c77d87df1996548424d91af056a150c3eb87d90a321c347e18512aa4354840f187dea8430a6412e8ea699973a3c3e38445275e1f7a747c02b1df61f7c7478faea27f3804220913ea6eb10949ba536b898e15226f1c2c71bc537e63a28df8a8c340bc86c8e4d140e3c444e989e91406518c5358f03214229d4533904125365182707ce0f09f144b603d930498bb348c6b791069a27344c68d910ca8ff1f3454f91fd28fd4c167679304a4270ad43ef4e39a2a243647268a071e2229a47818f0f28ca274c4f48a0328c6299485a90af28be2c745988df714da3b1484090a921163c4c81f8b21228a4a9c85b928f08da255c71c532ba656049a676cced26c9457e69c8d9122bd520ea599410a5574aac3e65333856a1f5aa08d15121b239345038f1114d23c0c787946513a627a4501946314ca42d4857945f163a37dc5368ec5210242a48459093207e2c848a292a7216e5044a35933329054fde3ef83d31f4216848c354d1a9a2438a743c3cd1f1e1f829ddc3d9277639a2786c59b0b89323e9258954a30f0acc15787e11f62502c6d755658a3639a272acbc71ca94e8638693a0a9c31f248869123a482410a9d4c7e10fbe413c3e487cd1e6e1e0c2cd921b1d0a1a1423e90432752448aa2ad0af28aa2a7ca3e947aa19f076473d8fe8a1a71c0486953878fae1a1c9c352b9a5723e02a1dd43b22653ee625f906ca78b1f649e2819906821f7c82787c90e8e55543eb8fb909360f6414d90cf29c24b3441e932105ca55940199186aacb4f141a087df0e8e0f640cc829b2aaa1f5c41e816f05ca0b543f095652a321f328c3d18702de03740128c8ea9c31d1c1a094e10fbd433e1a087df0e8e493c7ca5237a46e1f32704c3d904493ee63a383412aaa1f5c9e281990fbe413c3e48fb9259a1c24704816f219e1f1c771844520b93ee63a3834129c21f7a814cfa11f621f842d08fb30b3648a48148f5e9acf35546b353c5a78a03747dc87e11e1a06641a087df209e1f243a3878324363a1c9fb859b0d0a19fc3eb912302e61f6497d87271bf601449d39212a78b1f341a087470fb255543eb93c51e1a4ed29e2d3c501ba3ee43f08f0d03320d1c7f48e7b296a44a29e2c7d90e8e0d047718f949f730dbc7868fb9278a168489453c5a78a0d043ef8f0d1f7239a40b98199068e1d1c1b387d92aaa14643eb80dd1fd231741888e7b26d21f3262ece690a3205cc7f48129024239d464d8c5d22523e848968e73247e4bec9b553c59e1a39a428d87d89f733c340cc83410fbe413c3e48349068e1d1c3e583551f724f1466581732842037483c9567032a33e40ff87cd0f06486c74393f72aba1a1496687d70fb2055402887271fde1cac39687c72596355caac4cf98f960d543a38f67285231847d380ef01ea337467c8cf720760f149fb82d905aa48f43eb55679f423ecc2cd91f101de40eaa10c3470692066478687cb06aa3ee4665851b0fb1332e3e591231f423ecc2cd91f11ece1f34665838921894f163a383411f723c349e2942122454f163db93c50fb1508628c87d89f733c343ec8fb90a3239a291fc2d9247d3ee67dc8f0d27693ee606e8fb91f421d1c1a087d92aaa1f5c3e5835503320d1c7f4955b032a50a2aadcfa71cea34047394fb9a2523c3678683410fbe413c3e48fb90fc20f3424d829b03320d243a387d92aaa1f5caa88cab00f6556c05380ad24be02246428c810f9600cca5d91350f9a3e84899813102725082786cf0d06821f7c82787c91f721f8424d829b03320d243a381730fb2555428d87d72aa203746e18cab00f6556c7f48eaf014e02b492f87d5006602243e5956726061a1433f8db127e2348caaf556781ba0f3414d91e925f61f34024813128413c363a383410fbe493c7ca87d89f73067c7dc8f0d06821f7c82787c92ace32dc3e5849b05360d24156925eaacf146c3ec4fb986821d1c3eb95550fb13c361a087471e1a1f5caaa87d89e1b067c7864d358f8e1f7c82787c91f2a1c2428c84230976144c2418d349e1b0d043ef904f0f92126c7f18b270536029c0198f0d15aa559454f89e11f72) (ReplayFast.packedGroup 6 0x497a8a6c7090fb1571e771910a9e2b37b4a3d908d208240d478a510f83ee56d2836c0e301be037483687c6aae705bc75151b39e3a46cc7b355b582de08928f2d3850d8a1b448f285292afa56d46da51e5a70a1b4436290690faa413c3e48dc9053247943eb90550f121e0c6da87e12ae61f2c3ac87791aaa4044887857b1a4a41bcae35573a09e1f248308299006a55cc9bb87c705320abc7bf82b3229955ce157906f0a8a46bc24d957302de1f3a8f2c7d5006a0a648f28e0d0a961f1c7a795b720d547963ea844523ca1f1a9c2d3850ee957566918f50a6c73e843e594292a1a4d3c0778cff24fd332eaba8173199620949b155d38e8238542a88546aba3413c95087c8ab9f056c41287ccab9b3b8c86f4cf199123ec2a34cfa70f963e848b985a128d233c2ae5ccf306ed548e3a39522aa8b1f34aa294ff23de1f2aaa2c7cd25aa048418b954526f61f2c2ca94e30e8a37929d0d3a10fb157263308e10ab8f54a488d55c582de38229d6cee32759416e3ec86db25ee3ebc3eb87cb2a76135c82d55c3a6423adca7e905b0fad56cead9953e9e7f4f1479f4e978a5a3a5a8b1ce7f22c532be05390e3195e331c8f155c185260d4c1bb51c1a3821f82adfd5bb0a8556f67d58daea4173804a17920a9e633cc43ef4cf19f4e36cc3e5917319e156ee82787c9053641baadcce01285e02b2adbd57d2b6b1e243d755b39eda4c82ad8c7d90dee3f5c6d1924f1f7d40969669024ab5f04e40ab55ad8f9e55d476655ab9b6a41aca1255a9984a4802ad3ce03291956960b9816f1da954a6a9485489a2b404468a8d230eed568e4e480f3139556866bb8d7d2621567e6b98d792621567658e95669e8b05bc7a2559b86e60482acccf5125821d0c6da512d810e44b26abcd570fbd51c6a3887deab2f55d476e4eef9dde1f3aa3cd4790fbd471e69f91c6ab2b1f7c8198fb6ab273b8c15a910aab231f2c04e845a9c5b1f1c01584129ef71f347bd8e2ca8b351f4a2c4d9f9b3e1f5a9fed3fd0f95554e41e9552a013148c804512388e2448a7e0cfc10fb135660838d58a30f0f4c8c34fcd87923f329d4d3a90f9d457e3dc915eaa133e84a8454eda78a53b2a23c1d3288d55eeabd87dea46b0a6c91a4de39bc61f82a86c59b2a19417e15a87dea1b7436c3e34f87856a1f7a743c3d91d0d53dea7b87d89ddf55d47775503aa061f3a681d5751a054f866a093e0a7eb33449fa4e07853a1992764cec90f9d4aae95587cca25f44bc3e6543ba8761f32a0ac747282947068e087dea38f350c8e3533f9b2a4cfa76aced50f9d3a8e8348ea2a54b393495294caaae7126c7cc558f9ea21dd4ac787d4ab17038c0cb8542a3371bdc380919aaaef410c9134e8b804e0254054558fa0d21b6c9f652eb87a24baaac4d06926b94bae97587cd07ae56240ea9254ab13562482787c92b1e0f5c74583d90d0e1f5c342867f2aee1f84ac592eb0f9a3a6410c8e111c2a085c833917d1d22354c3d887cb1dce3f5cab985b91c0e52547c38e1b02ea1512703cf271c0e05543e3905f27b5563eac483a12215479614c91e4aaef1b14368904f0f921f84ac58db50db21f5436d906925d61f34abb84450f8e05bca165577ab1a074c0b79576ab1b150c6948544aaef3c9c8349577024204a401887c720d6545c2a584252606148c3e594950fad562e1eb8f78aa2f1f1c25e854b1a6e4372ac4d2eb0f9a413c3e492cd0e121c1c37b87d703aa56240b78e070f8e545cac593030d8a55f4835854b1a6e55dc86e558b87b2413c3e492eb0f9a1c240ea92cd0e0e1f5c70387c72b121bdc74c87e120ce1dd48be877b0f9655f48358e911aa63e942a58f670a5e1f2c1eb87d728e236c46e382ad2189562697587cd0e12075438387d7259a413c3e484451c0e1f1a975c7e107ae3b8c9755587853a11840535585a09e1f2424d94cf014d560e3eb8b53230251628e3d1c719ee1f22ac0ce3103da412aa17c441285d55fe02780510f9241843eb52d99d0a442c6a392d8a83b5074a17d42f0f9155f637b87011b6955ee39e87011d093ba63e5817524ad54c63eb8b532a6154960239524aacb55943e74dab9b563ba28a3cead228e538a7d5cc851f5555e608793cf1c3a1512836c44520893ac675892cf20d93b4e7b88ed2aa2b545453b5577806e41a427b8120aaeb14643ec537b9f4e4dea9dbd10f1ffe445c2938fa1276d55ce28c87d89e2b429c78a929f153d4ae633e87c71a9a48b495c541b8cb2348c773941aa7731f2421493b8a9631114a58502d8faa40b4a1555718e9a1b2c3be556f8e9e19643bb556d9ad635c47094c8f991e255aab5d06f0a8536b63eb86ff1b5955a673f837d20061f3423c952aa28f11e49ef9264aa9f1f3c0f18ebeaa9b3e9c0954f559eaa3a0e2bd91289c7f1d04aaa555f9be64c0a8dad1111a1246d2981cdfb08460552a5ed2d513f23244a5e921ea07724f494d9086a9372a743e692fd1bee29b476290812152422c789903f164245144f091d113d251eca4d4cf792ae481c4aa4d578e7e1a147db52cba6aa31a2920c65d248148a691490589f2f348c7cb5123a45a448aa38c67f28e1395604880a8a1b708cc04190daa48f101c923547da2a243644e989e914063c048fe947b28fa1f32a4ecf0f21362a7485a91fd29394d5658f8b17166a4d52a2cd43722a243644e989e91412)) (q (ReplayFast.packedGroup 6 0x318c3a193bf1e4e33aa9dfd5cf277e1f34631816f03aa57a43a187d51b9a35cc6ba8d771c8239ec6d98ef7024203bc0798c930fb254dc1ba87cb2b8e4e043f0875126be02a47a28f9b20de029c9db8f092b56027c7bf87c6a77f1f34631816f03aa57a43a187d51b9a35cc6ba8d7701ba4efc67581211fea3e9c73d8db32a6e0dcc1b883750f96571c0be93c327021f843a8935f01523d14043807b2a324edcaf1923aabd31f5436a87430f9a05bc8abc1d50ef6455c3e587510fc20f447a15157a2ae483c1eb87dea50f05cc0b791350b4255443f0504da09a1f7a7a2cf450f9d318e63187d71ae635d4943906b00561f1a943c7d50e8635cc6bb802b0f8e4a1c15a87df2afa1f62631cc631ae635d4835802b0f8d318eae793cf199d563e9e28376999f4e34ae74fedaa9225baae7d5490f91576e8d291a6a9733f94a5c51f59e5e449aac0cf2f29ed443e6708cb4a8871684a214eb1829605140a48cd8a03f00d48f7d1ef19a539bea4b8efd01ae4662a6ed4dd224d45de675812b19263fc2a3ac7cf2aea3892671cce328e9509626294249dd74b348c88eeaa41f07a4ada52c99aee35d43a18ed099a7487c66993dca6ab2c3c9aa531f9c0250bc0564fd186560cbc7d38fd0a55341a4a2892a92325556609d8fb4a6bb07b41be8f60a9733ef4a8894b89d772c449aa530d8f96135c9864cf199e239b272ece5d20fd46e6a4c87c6a3373b8c747910aa81f503c72d51a7a34e1f62addc29b24bd3e6e7cd95b51c623a64add87cd2b1a538c70b87cb21823b8c8cd87ae9f374bac3ec504fa43a3a74095514d9d220d543bb5597ab2e1f3a704cea30fa94b3e0f083d71d7d516e3e58759208d3e5e82187d50b963e5c20393829db31f5c76c945b223d50767888e5b14264c4c50152cb980e1f646bd931d23aa4b2a7cbc46b08e23e5c82155e58e825794a0e92cf1c1245343e5904f0f920f442dc849b1f360784927910a9f3752c43e3802b1f363ebc8dc87d7055e3aea704d41d03c63824927910a9c1350740ef904f0f92126c70485431c0211143e3802b014e3b4c3ec4e09a83a077c96787cb041e413c3e48e092bca0f442db816f0936038c9ae93850eea3ddc63e87d901c64b343e587070fae3adc16a82d9058e556479287c700563ebaaacc7cb0f9a37a4946906f2842151495f87d51d2e387432e8f8d01ea55640a0936ca6bb41a43ec86db26b94b3ea0e8e090f9a413c3e485b703be078c75694e30a4211e424084830896412c6d5912b22163be46938d85270a36d436287d8a83b413c3e48e090f9a57941e885b90b6e05bc24d95b51d821f2ca0e92cf0f8e52c4211931f2592380403d91b90fae1a1c6de87af241e162c2899177248a1f62964c4230f9a4c7c7f185210faa4b24962875722ee4a1c73752cfa83a57941e8816f1c123b043e587cd00564b3cac295870eea41a480f8eb0ab0b380404094e2a59f4b3c0409584a83b5074015904f0f9257941e8816f1c123b043e5941d006a1f549628759004a00cc793910f1da61f62887c7c7209e1f241e8816f1d821f2cada81f5221e1f342db85212b0247d43eb8eb71fd2554c16a8141193a44ac966833308fa442a8fac7c9245a1a1c92091f4a83b413c3e4941d1e4e57941e8816f1c123b043e587cd0936048466c90691bf64e143ba829d2b0e4c840548e011eda31eca7180871f623adc3eb8ee3221a410c6a490c90e0e1f62a0ed04f0f92126c70495e507a205bc76094cf0f961f3492191470f961f3429092e50f8e020401580a69c1357941e881ed03aa56d2af2d04f0f921d04af287e10f9a1e0c3ec8ee31f6e415415a87d6abcb1d040ea8e992bc9455e0f495e4a3eb1f24343842523e955deabb87cc9e1b4b143bd87d520d21b6c9b753c980a25262af3d1ff0f8d4a5e7719296a5774aec0aa5297a52e579c76e816f27923e8424d904f1e1a4bac8ab87cd285e437c6fd8e09283a576cac680e322d2144474b92fb02be442c19783952b9e3fb466794851e81382624d904f252e1f2caf393c91dba3c3470491570f9a50bc86f8dfb223605bc7d0817501ba563c97d865f0cb6442c9038399225d455e24d95e727923b7494b8f0d02de50bc82790df223637ec2bd856f0f5e151406e92fa9e1b3e8482781d503c61f34aca93fb1f6e165c786942f22ae446a704d5e71dba05bc9e48fa11c114a5eaf38edd279216543e6849b252e1f840b783d11e85579e77195e6ab170f34aa955e79e4e55d40b995e70f9a562caaa910b0fae4b346318e8399f20552ac5d5e70f9a146c793957502e6573aaf3c51b1e4e413caf3958b088255d40b9849b209e437c6fd955f19b200ac3e3558baaea05cc0f2942f2b161512af3cf272aea05cc24d904f2aaa442c7db87d7259a318c0aa95e7285e151488d81df1d05579eaba81732b15573e0ee904f26e637ecaaf8cd900561f1aac5d42f2b16126c9b9911b1bf649d47db910b0b0a4b34ae7527583ba078c3e6856f24e95796ada92eb0fb1516e2ed945aabc70abc3ef55e185660abc6d74ccf8fc21f2c09a8e7b199e0d6c73955df8fbe0df41e390e299d70484675812a9fcf27a44f589e11fce51eaaeecfdd21c5576ea178544abb3038c0a48e510a91575e64491869cc33bfc5e38e60a37346e498355b78fc207c40b781df1c113d5e3f083cf1ead38366538cab00f6) (ReplayFast.packedGroup 6 0x1f5414c9321238341a47b687d9273a418aaf1c3d72b693cce1eb8e3103c656d2959c1352566339c73d52e98fb2146ca8e87d5259a3c8ca7e83d725d20a6475352e9ab9e1f6428d83d703c6126c2e28e312b6950d63e6833f06a20df473d8fb51ca212fca1a4f239e461f641eb81e325d238c4ada4cc38cb24f32791d5cf03c6126c2db83d71e46579466194cf246a0a643a292f70faa1f5c775937f1f765054a0c8f330f961d443ac87e106fa3792799c02b1f5d330eae78f232bca126c97b87d719863ccc3e54cc3ab9e3c8c661849b0b7216dcaf295e323820f5c0f192f70fae1d0ca9f94191e6639ac7d487d922c61f348b38d2d1d3e368439d4fa9ab9e16dc24d8f232bca578c8e083d703c64bdc3eb953f1e6639aca0c94150e8612743ec91630c561f348018fa91ffd54feae7849b07ae54fc7758f6d0faa00d499051c187ae078c97b87d7238254fc7758f6d0faa00d499051c1ab9e1d143a383d7282a3ccc3e587510eb247046f24f33ab9e4e3c0548f6b1e65578e7918cc32bc6573c7258f250f8e126c0b78f6b22ae451c9c787caa28f573c3e68757228d330e36d87d89c97392c3bd55b9991a3272af1d5e31c06533aaf1d5cf1e46579497b87d72bc61f3424d82af1d121f1c22295cf0936317426191af1e9b54ac3e5541faa92573c7009059283e4432af1c3d703c63c8c0b79447241e1f843e5875125ba380c3bd4f23ab9e0f5c2db849b02de3c8caf18f4d288e1f8415795b91986434415993929987573c14d849b03c60f5c79182af2bc656e46619059014e04546b255b9ab9e0f5c14d82af01523dac056905919763adc3eb8f33a6fe3cca7a6d5cf0936578c14d8f4d010200ac0534f4dab9e1f340f1849b07ae3c8caf18f4d1d220a6c2db95b919860abc82382b31b5d411e3e590cb0a424042adcd5492b9e1f1c24d83d71e46578c14d9335015256e4056807b010e411c97b8f090fae36bc2128dc919760b947718f6d221a410c23585d51d263f846958d9ea08f573c3e3829b055e36bc65d82e51d6e415c3ea93870fb13d3614d95c506b206ac05682af20b1578eae783d71e460a6c0f195c50b6e126caf18f4d01523dac98f87c70986574497b8ccf0fad3d36ae787cd1d2206ac3e58f4d0a42138474d9047228e1d143a18db11bca1e4c74f55e387ae3c8c0f195c51d32578cae7836725ee1f5c14d849b24d24f0c3e384c3271a56cc65753c39ed64f4c6618f7e9e47573c14d906f2b9e078c14d958f06ee1d1cae28f250f8e05bc70c95271e46385c3f093c30fb21b6c72192f502aa014488a87d6a787146c3ec5269ab9e0a6c83751ffab9e31ec642906f194e32ac92f87cb1f363594a7193d30f8e47fc3e68f2524d255ac267958d0faa023c64093c326ba1f8473c8119256e3a3c8124e798f9616843a89117226a05bca8981291cf203cc9e0921d1fe24fd42e993449f3707740f28f9aa6bb35942a294e30f9a0df49ae912f27aa38929e1d5cf2a9200cc62d8c8520de32046e181732abe544c9e187e1287604c409c958b1dc6367c8865513a7e61f629e1c5a102e6023c9e192b702ba1d44094813b222e544c9e093f50ba64d129e1d5cf259a0ccc7718d109acb4f140d04f9ba9c61f32ac2d5cf015241bc05390c50f961484ac2924522ea152aae4cee3259a0eac8854ed385363b4a71fce3f0fbd318e31791b099e3573c2228d751ae656aa9dfc04b04c636ea826d04d277e1f7c3ec8703056a1f5a9dfcd731aee55f43ec504dab9e41349df87cf19e21cf43ea86d518c6373470895c91c2a4e14793829d1d223e6c6b28ee72786573ca0d85450f963a5c7d38e1b25f204aa7cdd04d19e21f5436a87cd18c63e6c8d494e927e61f628d4d5cf0e7a3c9c8d486d51c224e14a9651a9ab9e1cf436a91a929621324a1387d70f8e43bc7008051291d3e6e82687d50daa5724708829d27871f6474492890f8d33c69df87cd0f9e33c4aba87df2786318c8268f9b0e861f5436a93e90eea4e14a9653c3ab9e4efc3e687cf19e255d4631904d0fbe3e6c3a187d50daa1dd49c28f27278654b6ae781dd0e863c9c6e68ceb0256336473d952d1f4e37ec7f491910f961f5ca0d85c91a8a43ca9e1cdcd03ba33ac6d990cf27861f5c04093d70fb133c682687430faa1b549df8cf11f061f327e1cfc30fbd3e0e3ef81dd27361dec89a8f830fc23f0e1be83c921c533c63ea904d0daa4efc3e78dcd0e8e1dec89a8e911f4241dc7c1c7b91f0541de3e687df03ba1f841be83c91ce632b483b813519e13e6e3ef87d502e654ec15a87d6a09b1d0c82655d78f9a1f841be95d6a09b1f5482687d90da63e6c3eb8d731aee4bdcabe959299e333c43f0504d9b0a4134ac987d6a09b36143ea94910fb21b4c31794e8a923573c63187d50f9a52440ee81d90fbe1d24793904d1b0a3b8c885504dab9e04ac3ef8749209a380422287c7285a41a493f87d91f3632547e15491ab9e318c3ea8dcd0f9a1d0c9af8f2719d604843ec8e7b1b6641a464a94911ae635dc7cd87d71fd241d47c287c721de014499391189f37172438190eea923318c3ea8dcd01c633ac3e68e7b0fb204846c28d89099252447f48dfb0fae18bc77190c8a6bf04aca4b83111c8154deae787df06fa577c79891911dc61f5c8648dfb08523362af4c7cd03aa07b49c08ffd29e61f7a9dfd5cf02de))))) (q (q (q (ReplayFast.packedGroup 6 0x1f541eb81e3259a46443ec8d530b7249a4ada939b27da1b4c3b894d7ab1a385ca6b4d53ab9e41c414e906f2a92354c8ef83330fae57a43e38ee326ed57a6ae78f330656413479387d523224b3498b816f005650b48bb935f20d249fc6488dc52bd2469c3f04d53aa92573c79991df1e4e0ccc3eb8f470faa4644195832f259a41c40f1816f08d6578c6a98f1f277237ec6f991b89aa7573c0b78d531aaa4dec7838ef702521f8401b802b271a41a43e384bd2046469a8efd3170ee641c298bd5cf2a921f54799907107ae382414e81e302de218c32c865d20de4c5c195833327361f643eb85b91e8e477c3e6904d241e3d0c8ab87cb0ed235a4ab68d14a62f573c838829d20de0f5c0f1865d0cb2218c704816f262e3c9c8ab87cd20863e7eaa495cf1dc60ad47cf910ca62f5524ae7829d20de197432c83d703c63b8ca0a874125ee0acc3eb91ad21be443470193172b9e1d0497b87692b6a197432c8863241e3d0c8288fdf0f964d2495e8f6d1ac235ac755933f256146b68d695ce9c1338c40f195b4a7db41a48388f3327da218c3ea4d67aa92359a838c3d72b9e552479990711c121d1c3ec81e302de578c718930901c6037c07087c7088a4b243a087452a024bdc3eb9375199e5364771941528323eec9b982b31e561ddc8e08f230faa1f2c14c94029e57573c3a286d91e561d9c3ea82991fc602a463d90c51b5e1f2c7548dc922c63792a6cc1e30e824bdc3a292c901c2035caf18e3106563fc46e794d920d23cac3b38cdf1fea3aa488b920d0f9636d46b48d5b273d5366ae7814906561f5c9ba8e9701be1f1c22280e303c61ddca6c91ef0f961d448369398a9b3573c96687d70f8e1f548c892731f1643c433e94d8a613573c0f18f332bc638c48388e090fb205bc984832f065632e48bb8ef719d604847d38ff120d24b243a287cb1b8a32443bb93cd0eae1d446da87e11d4a4e047a190431b5532e619987d70fb200d465c91b0a613573caa490710fb2078c0b78ee3261200d401587d50f8e557c22290df2bca4bdc63187d6a61338240f194151dc63cccaf18e3120e205bc09090692a92573c3bb874702de1d043a292f71f761f5c9718f230f963b04984913f0fc21f3491c910c9e471d447918fb4a0e3573caa48f3320e2037c3e392672a02038406b80e307aa38243a381e302de578c14d82b50e8238c43eb93751f9e3c24ae58ee3282a0acc871937726e6478c80485b926420ddca7e927f06f23632ae5c32b1fe249fcae5935ea0e3573c0b78f331d5e1f549338e090fb2078caf1829b056a38c43b893f30fae41c4a9c80a909363d6c9d98cd8aa733ccc0b78e090ee21f6475787d527e60ad43eb90711dee078caf18e3103521f2ca9c8d831eb633626c1d5cf24ce4ecaa9ccf3302de0f5470487710fb23abc3ea93f3056a1f5c8388121062a078c2dc95392736418c95b815d282a360c8bc4e09ab9e3ccc3ec8f271c1249a49fe4e0982de1dd47a88e08a7fb573c79993fd09363c9c0b787d91da637a40f195e307ae16dc2dc8eaf0faa50940569053014e4f4c8ff80330f8e4aa49e281a11d2e068c2a584c7278e32740ae8c7718e63b84aa9950f0fad4aa6ae78f3327fa1f640b781e31e4e3abc3ea93f32bc616e4ac68e1725515096ae793fd0fb205bc7998f271d5e1f549f981e32bc616e4a12958d1c2e4aa63f087d9056a1f5c95491b102415096ae7816f1e663c9c75787d50fb2078c04087c72abe50949c88f090fae3b8c9f08c5d24e6507c09092cd0e1a4adc3e65425ab9e1f6415a9386a7fb5524ae78f2703c605bc9fe802b0f8e557ca128ee321bd50969e795cea7fb573c7998f2702de0484834877527fa499eae7829b20dd4ff6ae78f331e4e05bc3ec81e32bc638c47ad93b319b14706ae795490eee3a443ba816f088a1d1488691c10fc207b47da93fca383573c3a8956f0f96410c98487cc9e673ccc28d87d8a42b477c3eb4fb5ab9e4f346f24cdbab9e39ec66d8fb5242a4ecaa9fd54921be45a42a14f339e6654fc2e24f239f861f829a4c7e10ea21dec709874526914ba66d78f7f011e02baa9fd5cf1e660f5c0f195b52a7e1f1c24d92e91e4641a408f91c1299e48d47bb94150e8a3eec7d787cb0eb21d449338de4a383573c8e087d52a7e1f1c791811f1e660f5c24d9069055e3a247be8f6b2642405c8379425013e32f47b687cb1d6e41243eb8eed20b63af488b51c1ab9e3c8c08f811707ae078cada953f0f8e126c974816f05324efc75382af1efa3dac8e0825b253256e2a9fd5cf09360f5c9748f2303c605bca9f90dd081a1f5414c82af2b6a4c8ca9e933504b6098c63d8c8d056636bc94c811719394376ae7849b07ae3c8c86e82af2b86573c8348445098654a4701803509f246bc18c9064ab87573c14c90691e42130c01a84f9264234bc17095c2a1bb573c1eb81e32b6a54fc24d92e91e4605bc3ea90dd1e4a574422284c328324bdc7dd8117023e1f5c0ae937f037e3ebc7a687cca1bb437470194cea1bb573c1eb81e309363c8c0b782af0986573c83484f9022e047c744955f088a02a405390dd20b234c465e95c2aa7f573c24d83d71e46047ca9f91c1264154feae78f2320d21304a9f844509f2108c1ba8299299e48d4af287d51dc6366497b8dad0fae172c1fc95291c0634dcad5553fab9e126c1eb8037081a) (q (ReplayFast.packedGroup 6 0x3c8679095ce9e8f55247a34f3b9e76573a782cf052b9d3c2e78595ce9df3552477c4ee79dce573a778cef12b9d485620f95cea2e31084ae74d038d06573a88dd549223535366a695cea21b552488651d38852573a978c6852b9d571633f95cea1831a1cae7527d884a573a989c4872b9d356622595cea6db1214ae7523d8902573a7c8c4832b9d525624e95cea1771264ae74e218936573aadfc4452b9d44deaa491369c2f11bcae755b788f6573a979c4692b9d3d5e23e95ce9d3311e4ae751e988e2573a94bc46b2b9d3e06aa48f80a1c3552487050dfaa92437a876d26720e13d16ae780df088a1f1aa70d5490faa43c42f194e107d60fb486a5071ab9e41c43ec8f4521da55543eb928d1e4e1f7c94b91e90f960a6c74c87cd07b205bc75b8f570f8e4bcc3f095b71c2e0d5416c82d52b7e15147928e212176131c6f4949501de03d47c8808d247a4db46ac93132ab54bce8388f451d321f34771921a9eaf573c14d83d920e21f647a290ed2aaa1f5c75b87df252e47a43e58e990f9a05bc0158e891f5e56347ab82c705964bcc3c1927d2afa3a12876d1e90f9641c41ec8f450fbe05bc87690c11dc63eda8f4ce990f9a41c48f485210a8947a68388f451d321f343ec87df02de077caaa8ee30fae442c90d87e123d201ecaa84e9983aa3d143ef8e992b8941c67a287410fbd46b60128c6101513d166a98f449dbb573c6fd842902bd579eae7816102ba0144af3519daa92437a989d34f068a3ec272cd4631cb2284c989908c9ceb1f3c75f92eba5d61f62a23c16f0b2a16843e687e107a2511a680c15b1d06340473a950d0f99479eae791e70fbe467494b87d8a33b479c3a087de9e6707a40ea95b499f337ec0718cf922d1479e42495cf0fb2126c8f38f33233a07743e64f339e664de28ced5cf233a479c76e80e30fb246b4a17849b25aa41c46a9882922524da489d8fa1262e1f2c07792f1006a474c73281211ce646649d98cff02b54bc6ae795490936197c32d92f0a0e3573caa4919d1dba038c83891ad285e126c2638d030f8e1f2c0158d8b024241a48cc8dd11d1a45c415a865f0cb648528b8d5cf2a9255d4a17849b0eea1ddc8b887450eaa143c8f0519dab9e552483887d50cc21f6436c87771d2246743a291e7285e126c6a981dd22521f347d085950b361f2c3f0839725e24bbc6af82af05660b7c7d88463218a3d8c01b80b2a3cf5524ae791ad1dba038c771937309361f646a9851122d24de419991e70fad3b76ae787d91dba55d424d851b285e46b483187d724ea54042a481e523cf573caa4942f1dc64ecc8f38cd900561f1a93ad0630fae3b7477195492b9e50bc24d8f472aea49d43ec851b235a4dcc8f38dfb26ea4b8c3e391d700563ac2831c7d925ee573c3a092969dbb573c6a98edca0e3573c8d6942f093641c46a9959722523e848319523067e363c74b8e1d0f9a4aac0ee946926be45840944e1daa923e842ca859b1ca638742b787cb1f4e556c7c0832b2ac5418eae78d532b2e126c8948edd0fb246b483185950b361f2c3f0934f2b9e394c2ca8fa1285e126c18a83112a96335c195916b2a1a49b48db93b302b546dea8081071c39552e3e5954b014646da831d5cf1aa6565c24d912920e246b43e681dd20c60c54188916119b60caca34935e99b7077466d5383ab9e55243e387d5084a4ddc2e5862f27064ae28b0d5cf062a0c4473d83190faa41a40ee942f006e044c01595211fd2544c3e392cd1be61f5c8068fcf0b965372831d5cf1aa6126c89490710fb246b4a17942d0f8e418c01a80a50faa0ddc36c8e910cc245843be87d70e824bda831c7cd03ba3e84a4b81212a02038474b92ab28d141c6ae787d909363ccc9bc51adab9e05cc0b78edcab4f573c3a88e7f1aa6569c3a191632a894c5e01a93169aa70f5c6a95317a2e645ac8f7d1ef0f95354e6a981e302de4c5c8d682b50fad4c5eae78f33262e00d46a981e320e2418c14e816f0fb2578c71895cd014e02a463d95730b723a9ca108f6d04b6098c3eb94bf191a038c79395011a961da4a0c87411e124e3c1598daf0f963724ab48d68991b00d40548c8d1d4637a47058c9caae7552483890631dc6437aae6d5cf2a92126cae64d53ab9e1f6498b9071053a3ccc6a9849b0b7200d41eb932123921dbc79395729aa7573caa483330fae0cac19781e31e6641c498b906302de0f5c6a98dfb02a6052c86f92d527ba351c33e8ff50f96359c9b893b728d2537c8894d53aa9205bc0f18f3320e24c5c83183330fae354c77190de9aa7573c6f9937508521f1c0188cd8a0c7573c14e906ea62f573c838829d20de4c5c83887732b9e418c6a981e302de3c9c9d993af02a9418e98b90710ee6573c3ec90630faa41c414e83d72a26078cada85b909364fb48348eb9256e1f1c744956b2b1a385c6c2916ea56f573c831931727da1f541eb816f2a2616e48348eb91b363c9c3ec81e32b6a354c9ce92b70f9a3d3c70484cf20d63af47a08d95241a1f82704d5cf262e354c0b781e327da3c9c83887d507ae418c3ec939d256e1f347a7829d2a2616e48348eb91c1255ac79f952b27fe1f2c76095b71b1a3d043eb870127214fb6ae78f3302de3c9c3ec906302424fb415a87d6a7db573c3838c5ca0c71f5483893172a2616e43b987d907ae078cada906327da1b4ca6b4d53a62e) (ReplayFast.packedGroup 6 0xcc0128d6521a20a6c83892e50a9604a42638311062a3fa497f916d18ce562aa87d50f0fad324ead780dd00561f1c6af8d6521da3ecc7128c9327221f5c90b927d1f9e1f7c27a8cbb0251485e9c887d7192643b46b28fb31c4a56bc06e802b0f8e357caaf8fcf09ea04a465d8c5ca723324c8768d651f6651d471295af01ba4e443ec92171b2e04a2649d0ed1aca3ecca3a8e2523ce527cad780350faa00ac01990d101ba0a6c9e2810f19260ddc92d8e91034e1f2c6ec9111219613bc2739029202a3fc4a89815d1bde4e443ec8c970db255f46e691a69bdf057463387c70fae44dc02d8def1c4e5344a568d0ca053359414d949f278a043c1bb81a70f9643447488fb3222213bc6b2802b0f8e357c86890290fb1527ead780dd278a00ac3e380350faa359486890ed07a60f34a4f87df0fb21f84aba851b270e3ecc90b8fe90252496c95d8807192e094c7634c97992e39eca258db2a05341c42a58f7920d556be08c90ed1aca05cca4f829b278a0ddc0b680dd00561f1c6af8033004a4344838854b098e38947d98e530fc21f34a8787d71d6e564cac5923f259a56baa4fc3cd293e44d26b2c0dd1aca41c403d902907a61f64aaa87d7277602849d492f9250e042477253a981ba41c481483d30fb255543eb83cd0fc2359487693a9296e53d493d82ad20b14ea606e907120520f4c3ec95550fae3594156959320b21cb406e8d65278a41c481483d30fb255543eb928d004a43b41e680810f8e1f7c01a87d525124ea4aba8fe9027204c49d1851b027604d493f812901421f847bc8e01053637246b1928b25f6094c7638e7b19ea33cc87e528b8fb21f1c3ef928928e2442c94592f1097a48ac6d84d6381ba40a43ec851b21da41c41e983cd1aca02043e387df006a1f5494493a92aaa1f5caba8fe9027604d493f812901421f847bc829b1bf646846b192bb25161f2ca5a8cf51dea3aa29d1d3a320b20b3416887e2a7770374838902907a61f64aaa87d723ce359414d93bb250a0ab482c53bb81ba359481493bb1a6a1f6483883d3079a1f847bc87df01021f1c14d9289219e0484a75812d0a3638a436f8e0ea19f40a406e907107a61f64aaa87d71aca01ec97c928724f60ab482c4d35a0e20f4c3ec95550fae0f343f087df01021f1c03d80dd21da0c64188831506d21f549448d352752433c97c92870216460a9d4c7e10fbe1f349d492531e974bc47a54d3586321f543ef95751a6a49aa9ddd07107a61f64aaa87d701ba43b49dd9379276a3a1c0908ceb0f9a0c54867502981ba359404087c721da40a43eb92290fbe317467d83190faa1f642e5862f1d6a331c79a92cd1dc63442663c29b23ce02a404087c7198e41648d7809f0f9646ac8b9934502e6413c8004cfba78a037481487d7245231746b2808705360ddc8f387df055e478a914d0290fae03746b280810f8e021c9e29071053632ec1bb92290faa4e1c3ec51239a32367a914d1e7053600d43ec91e3055e555265dc3190faa4e1c3ec502981ba359487690292aea32ea814c08700f60a6c89a95511f423adc3f090290b42331c9144cbb81ba359403d95510fb203746b280810f8e4e440b9851b1d5e1f549448fe91c0241c487687e119760c4418a90cf0f9a3e3c2cd8f4f0f0639c47a09121274e3f547ab876d224532ee06e93c51aca0a6c1bb8eb719760ab482c521781ba05cc7f48c9724fe485c67d944ba8964d1a819c17302de39a273fce7f20661f7a701ce031e2a1d043ef854127593bee3e691e91df541c67018f15259e150483852cf8f9e55d47344f159e2a1d043ef4f159e2a354c967816f1e2b15047018f150fae1f6429e853f1cd24de40b98e3f2a024e340f293b319b13c5678a87410fbd3c5670185410a7a07941998f151aa639a40b995012766055278ac7cf01ba0ccc0f28e030a823b8c82e816f02a93fb67f68f152b9d41b683695ce9e4b3c94ae75545aa8a573aab5d56b2b9d565eacb95ce9f2f3e5cae75577aaee573a7f3cfed1fcd557eaaf95ce9be737ccae75303a606573a647cc8f2b9d55e6abc95ceaa9355248165561aa925582a4dcfed29353d56aa48f54ab07573c7f69582a837506cae7503b9fda40ea903d2072b9d50aeaa4942a9a2755246894c5d98ba573a9c3d3872b9d4dd69ba95cea907573c7f694829c733fb471c95ce9aaf355cae75273a4e6573aa2cd5cf1fda516289fd13f2b9d48de91b95cea8ab573c7f69454a8c33fb4a30547dab9e3fb4a3e550faa1e573aa08d5cf1fda504267bccf72b9d448e89195cea49b4934ae75471a8e2573aa40cfed2901343668695cea0c34184ae7547b9fda51ea722cfed1c8943667f690d89fb33fb47ec4e499fda39226facdf52b9d36f6aa48dbca80b3fb4a0253cfa79e573a9f1d3e32b9d4a8695095cea7674eccae75373aa924dca9c6d38d2b9d3c5e78b95cea7134e24ae753419fda4d02688cd112b9d4ddeaa49376a097412cae752e3a5c6573a6afc4452b9d4b9697295cea56b4ad4ae751d9a3b2573a94fd29f2b9d492e92595cea37746ecae7522da45a573a8fdd1fb2b9d421e7f69086a1633fb485850379fda40da85ed5492179415682a95ce9e4f3c9cae752ef9e4a573a837d06f2b9d403680695cea027404cae75043a086573a807d00f2b9d401e80395cea0bb4174ae74f939f26573a8f0cf252b9d))) (q (q (ReplayFast.packedGroup 6 0x3f563e681dd259a0f4c6a98ec31faa3f0c87192d123561c9c7ac4fd58f9a3f540ee92cd1d8656bc3a38d8f2b1a39f46e791a520be1f5a7eac1dd259a0f4c6a98ec32b5e05cc8d594b721c6417c7ea87470fae39ecac68dcf234949c604f92e89bc7354c6f187cb23ce0abc15a87d71dc63b540b995130a361f62a89c7cb0b2a56bc290829b20da49a475794e30faa1dc4a8992710ed64042938d2710f8e00ac7b5809f1ef949c63ea85cb24fa44348f492b524e24cd486a4de3a3ce0a6ca4a8de324d21f6428b872d0e560abc80b87c71dc60ad49c787d7266a02a437c927d271a00d4835910d0faa3ceca774de3ab5e354c7128e531f420f4c2cd8de323ce0a6ca849269202e1514a9187c70ee20ddcaa383191d1e1dcc8788eb91b26366cad555099aa638949c79508aaf70ad43eb870d0fb13fce3e6900326d13b0e76182b50fad3b0e76187070fb131fe66490f8a6271f343f0837d21563eac8c34ec3ab5e3b0c3a092690a85413e894856f22353b0ead78ec3209e4c4c91e8c7f29c61e7c7f94c7f98fe55ec071904f1bf6466c98983d326da3b0c3e594e5269e1d043f087830f5d466e1d483a502a95396761904f26264db4ad791e70e8248f495f82af1aa6539489a8c7f2336146c3ec519ba0d24db43d787890f160a6c91e80e31d5e405c8cd87d50f8e348ca70906aa9cb56bc3a094e50f5d4c4e8278dfb1d86038cabd8d5318fe56bc894913b26d23e8472987e10f960f1c98987d9053655943a091b90f5e0ea41d6839b1eaa0ddc0ad950d0f8e55e467f9422a62756bc6a9936922761f841e391291bf6038c63f90c10f4a4c4c3eb854506663a5c8b4815b07520e6c9b1504fa09e354c75091350a361f62750d1e70536413c26187c71d8616543e5938f1ed5413eabd8c7f209e3a843e383af27913a8663f80e31d5e1f54a89904f2b5e56fc3ec84bd099e31fc0718eaf0faa3b0cabd8ea129d604a43a0802529c61f2c83c80f50db248fa9bed1290ade3e0291fc3d3224e469c79787e1269e0ea41c88cdd247e4df2750d5af2b7e3b0c63f80e31d5e1f54750906928a2449cab095c525e21e9495f8db11a46541aab0d5bf21be16d4ab0906b0f12369c29c87aeaac356fc88691e90faa364cab090f0a09f31fc8f380e31d5e1f543eb90c11fca3a8476187d905364e1c31787c7219250b40158d890b8e41a48938da5209e0abc80b504f8f961654290904f20964cf477c4ea1875631fcabd80e31d860ad475087d72182354c3a087af0afe44d428d87d89d431f5c8608ea10fb13b0e3e68ec303ba31fc1d591689d871f341d583d323ce1f6414d8ff30f461e7c071957b18fe0ad43eb8ec31d42130c28d87c728121f5401693209d4307740ae813b026a5484a16921f0f8e49cc3ea4ec3856a1f648f380e32af631fc7b68fbd1d863a84a90942d0faa4e1c3e34ff3856a1f643eb874120a93b0e7618ff31b4a4992abdcc7f2af63ee415a87d69f7355d4a278fb8aaf755d46a995af1c4a3e8415a87d723a6144c9a687d90e8255ea7f7c513269a15b43e6837d1fdd55ee2a390550ada39fc3e68fef83ba3942a05c7e107a60b3ca0553a79bf6438263fc3d302de05cc1cc82af0566479c71292f9053631fc3f093a70f9a3b5472994e70f963fbc7d84c7f8fb2479c14d82b502de05cca5b87cb271e3dac05487c7270e00d43ea53a782e638943ec82b50fae461c9d3857f0e8241529d3c29b056a1f5c15983af07323b8c9d387c72b7e49f463f910ca74f0a6c03c93d298ff3eac654923718fe02b2801c7cd20063a64a714fd582de05cc97c8ed52bad46e66fd955f23713e3e3c58fb69e77177c2f38f3aa7f355443f055afab5e07940ec87df0f9a4fe43f0859b0f063e3c7ea93a71aae1dac3ec904328f255ec9134f8fab5e07643e681e50fbe4fe43f087830b3643b47c794d31aca00ac3e380350faa00dc3ec87271f7e3a147c8936d1eae3cdc8908d331e8217446c38fe0a7f34fe46b2802b0f8e00d43ea93c52b5e07943ef91e703b21f3414d83cd269e57041bb8e911ca63a6c6559551270e1f6274dc7cb0f9a416405685211d36412c6ff9010a7f30dcc87695af03ca1f7c9fc912903b21f343ec8d6500561f1c65d810f23ce0a6c75b8edf2b1e383498090cb0a4240443b58757279e54a4a3c906a9dbf1f643e687df0fc23b7c3c1957b1aae55dc37b8ee32825563ead781e50fbe359401587c72aa232ea9fcd0ed2b5e0764a698d65021e1f342da8e5303224fe2a69cd6500561f1cad781e50fbe07643e690ed0536534c89a8ed528ee3e8472991530fc2563caa88cba9acb4f14ad781e50fbe07643e690ed0536359470987d7293e513c89a8e5306ed527e70995af03ca1f7c8f3829b293e32ec74487c6a93f05cc06e81210a361f62709d0ed2b5e07643e68e13226a3b54a3b8fa11ca6454caa887e09c2735943ec95af03ca479c0ec87cd21da0a6c05480a7031e01ec0438e1322523e3c9b48fa10fc20ab492b4e1380f61f7c14d95510b6a3adc3f08cbd0f0641641658e131f3a1dac3938e849acb56bc0ec87cd01ba534c3ec81730a36566aad7d1e72b5e359414d8193014d56be6b290d101ba0a6c9e2802500561f1c6af95af293e324c3f0950f25ca043c1bb8cf320e2152c2638fe925763adc64d923ea5cb543c64987e12b5e037401587c71abe) (ReplayFast.packedGroup 6 0x478c9f8877aa25b1f841e495af03ca0abc89687d907920abc8f392110566510aaa0c2c7059e4d6482c80a718b602b2a67d5e5075e389476a94429aef35f46bb91e702e605bc71294cf2a82415c3e585a10b2a3a743f087cd1c521f54a5580350fbe029c05482af0792076c04394429c531b8471484f91d124b4a82bd1e702e640cca6790572a82383470080810f8e12dc08d80a9235e02746e590c70faa4d9c3708e291a4613e41f2922b1a5e56dc88050c7a3ce533c08d80a929564e3c3ef4e0da3ce533c08d80a6aa8356348f08e012a821f1a82bd5af24d25632a55d1e7299e52ac82b816f02e638948f394cf1c1a1f2c2d087e1006a4c841e4913d0fb138368f39057299e38348638fcd0fc21f64ad7816f02e638947ba810d23e1431e89e87d8a95756349508e01295544f683087d7055a56bc36d877b20c21f5c28d91e7006a46bc3e587510fc250841e88e25297644f4ad7829920ae3b8c9fd910b2b92479c86387c71f421f647ca851b20c21b6c7ba87010fae0ab41588fe320b2037401a8ed7015216549218cc10f9a55f425b8dd3081a447c08e83172a85575e3e681dd02760e049f14f8f8fbe57147c755bda38a5162a24d47d28c6299485a945528be301c9658c691b6a4b7ca2c50919686519c8488bcb217231a48a78e3522823bfca245263a4c63bc2a21cfa1218a1f2c8b994432b79531e6a994c72bae4de43ec55d78fb2575c6a995af298e44a47d090331d8655ec0718f4501ae03846c785491d2e577c771904eabbf4b3c3e68cd503ba577ca8592c2aaf70f4cabd87d72bae354ca6391291f424b3c81993831c3a04ac919916b19aa3404a8694e70b2a394c028804d0092328c64f8cff0f961f1c80e95bf1ee6547270ed3831c3a4f3ca638ee321bd387601587c72b5e4f3c01b94c720663abcaeb8d5322523e849678dfb1d06056c3e685952276394c70e87cb0a8a1524aad87710ee60fb40948e8f21a94e0ea6390332bae354c89492cf067e0c5409093cf270637ec74187cd0b2a44ec3e5934f0fc14e0ea638ee321bd55eea6390332af60c54070942d02423abc01b93f1270555eeaeb8d53298e44a47d092cf206655ec9af916b19aa165489d8e530fc247cc1e3950d19fe54749e78f4502555476a8093b302b555eeaeb8d53298e44a47d092cf206648cc8b58cd50b2a44ec3e587e101f203d41e394e72af63d1c2b7950127663402abdd0332b7e3d143e38d01008e012c9ac4cd599aa1f3495581dd1cfa3a5c7a29500a467354ca6391291f4e1f2c1e993690f9a0774a3455d79aa6531c734903306660cac19787d90fae146c9af8fa70f964da4aeb535fa6be00dc9e7802b006a4e349c180e32465575ead78d53298e39a43ec851b06661f5c1978829065644a47d0903307a645cca34935f006e4f3c01580352706576491954c79aa6479c76195af298e575cabd88290fb2146ca8e8e251daa46aca5b87d51f421f34a0587c72b7e37cc7908f6127ee3b8c060910ca8170abc3e6940b1efe4c4aabdd4c72bae354cabd8ed50a361f62abdd5d7298e0f4c6a98ec30f9a0774abd90e32356146c3ec557babae531c6a9957b0fc216846cb87d8aaf7575ca638d532af652dc8c3557b8a361f628c3d5d72b5e1d1c8f087c7067e1f340ee9187055e55ec6a991e71d8638947d09435281641dc7bf93130fa9461eaeb94c72af60a6c1e98d531d8656bc0b992f91daa46aca5b87cd0fc2461c0ee8fc319121d1c19f8e7b23c20d44a2087c720ee39cc1708ce51ccd575ea6391e70536354c76192692bae51440b992f92b4a46aca5b87cd0fc2502c8c381dd1f863eaca9180ad19923d82a28d5d72b5e49a4a63957b07a63b0ca2887c72a0a54840718d8f1e4e53fc3e681dd1f863e1c87187e10fae378c8b98381271a1f54ad387d8aa4351443e3957b1d5e378c3ea5451abae56bc93491e7298e55ec14d8f6b0056037ca16812b20d23a3ca2881af224e55d42da95210f9a4114a7185211b0e369c3b592c6abaf49a48f3957b05360ccc19588290fae575c98f94dd0f8e00ac9e980df285a3acc9af808322ee3a3ca28927f0faa55d464891b91dc60e4c15790c9221a544c2e393e2a9bb575c19991e72af60a6c1e994dd26423db47e880e31d5e1f547718d109fa356bc1e991e70536575ca6e8fd126423db493494c72a0a0ccc3eb8829065655ec761952b1e7e1f34ae580d71d5e1f54a4885cb234e54dc3f04fd1a0d21dc4a75956aa9bb0ccc3eb87d924d255ec01b8035271a1f548c885cb201a4fc4a6e531fabae0ccc3eb87d9065e0cac934957b1f4e4c7c3e38fd126be00dc01a938d0faa46442e594dd2019575e41494c71aa605cc97c95a5028a52dcaeb531fa3ce0a6c9c78f6aa98f1f2c9c794c69fab14a425e9528a98f479cabd829b1ed602a43e380350faa378e77182b524e61f62abdd1e705363b0c966957b1bc60acca638fd50f96497c862931f1ed64cd405487c7239e3e1c77187d724fa44343e387d724fa4b3401a938d01c24fd43ea84bd0b9a3a4c68c8d9f10ca1f628e7c7c70f961f340ee91cf2a46549ca768e9701c645ec97c81091dc9473e3e681dd07a63b0c7c390e30fae0e043e587cd271a3e9c071948b06ae0d6473e8db319924be48e74fd59bc655ec93487d90f9a077496683d31aa63b0c7ea833f21c646ac8b987271fb9)) (q (ReplayFast.packedGroup 6 0x47546128d5315aa388449e8bc71af2567c92287410e8a30dc82187cd153e47f4a088c07240231a47b4914f24924012aeed2cd0e0e1c9c8d292450e8e1d1482187cd03ba5772798c7d7269656fca8292ef298e388473880350faa49cc9c391a51e621d1c9225107ab7e1f5c93e910d24e64fcc2e586f9234a441cacc87571ade348c6898d14a6974d2c03d94f9055e3b3aa7cd4c725de1f649a5808700f653e43e580dd225a05ccac494310faa3fa4aba81e52176525470080810a2e557c661919102aa319c2da8ee3056a21247cf87d727e6352c2e582e5220e31e4687913700ba4554a618dc1248e1f947498d0721ad4646966833323223ac4939902b201a1f5c01b86191a7635327f4d12d2aea05cc06e81e51fd205749668ee324e550c697787d901ba53e43e5912d02e60794aaf85b52aea4d2c7008e21053200d46f3943126de37a40548ceb062e3b8c15a82af10921f5c82c9321013e024c7b6826304b645b4886815d259a0cac80390c91fea35bc2ea911329be445a8b6d16d279553e69a580811c021f647108ee3056a0abc3eb91af29f249f401a910d0faa4fcc2e591bb22463a4a62ec95719ee3d5c92053a1aaea4e829a5ce211fc61f543ec934b056a4e1a9a5c7d9298e38847f187d50db24d2cac38c5d056a1f5a9a5ce030ee94bbe15987d91c423c8428d912d0f96531c9778d5327163e8415790c5235e4d2c74881111e394d2e701877a9a973ec43f087510ef61ddca0a8d4b26954bbe36d87d89e431f646a9938b1f42146c7908e9725de130cadf87451c423b8c15a82af056621243eb927d221a15bc3e681dd2496510c7af91ab1f9e02a47b28e9124693c663e380791e3242aa775cee3056a443493e87d69cb33b8c15a93770fad3c067808e589bf335646fc4f319e6232947754f319aa61f842d094b723ce531c6cb81731dc61d4415a82af10920acc9c790cd0fae3cc43e681dd23d61f1ca82927d1e82458c7ac90e327fe0cbc19591c922b53cc60b991e720da538cac48745279a1ddc821829d221a3dac93e87c69dd73bac15a87d69dd73bac3e6837d03fe38b47718173109248163e681dd240a3cc487192cd065e0cac7f895d927ba33ac3ea802b0c5e34443e34eeba9c641b48f394c71c5a3bac7718745279a0abc821910d24fa1f1c8f5c02b1f5d337e66f82b50fae0abc652906d1c5a05cc77191e7298e373419783170faa18bc8f58e71227e3ebc14e87c7258254148d28d10a3d73baca638cc3180e29748f391d921b24a947169575142650e4536893d253e354c9b482b3055e53246f88e451fce28247888a69213e0ad45a987d710923bfc5e390bb0a42165428b851d02e630dc65289e11dc6309456a8a751e064264a4e90a928ca4a9c8f58e991dce4f9c8c090e3169607748528a9d27be3bec988900528f6375c8a751eb998618bc290906d0b2a479ca7190450e8a410c8868dfb19f2056c9ef912b1a4e47acacc87571ffe4cfca6294f699bf32948368e2d02e60482775ca5d23ce476486c92a51c5a55d4509943914da05cc61b908b194a278477194c7184a24f46a98ad520d21b4439486d90d8a4fc4395872f180e2ffc3ea8b291dd62f1c15a82af1dfe0acc14c87d72992337c94f906d0a424bf46f88e71024e281c7228fe714ea3c445018ec514d24274781903f213242a48a493bd27823bcc11687c72b7e5414ad585db26894f0653a852114ba528c9e0925d267a44448028767229e151463495831dcd4ef66a9912923ce0cbc19593bd27821d9c88985451c02498a66fd1e729922d4c3eb87d51aa6531c14c8eff178e2ca460391d921b24a94509943914da30dc84589e1184a24f456a87cd153e47f40ee837d2126281c7e1903f1e220cbc1958cdf14d2488c53a909f28fa3c0ca08908128c63c3c63490a914ca51948a79149216a4a9c8029141215e42dc3a8903128be378458e959d169a42948e481271fea3aa49de91171b6a3a5c96f91c326a636cc73d8f531fda387c0768c951dba43e471b82051c663b6463292e9277e08dc7e951c99e8a3c9c0a493752a021d148868e9727c53bae83481731dc616d48b98595109254be3e681dd1e62438c3eb832f06564ddca34952e9c5b479c6a98e251daa1f340ee82af10920acc7e19443278e1f5401a82990151329677194c71aa6146c36d8cb7271644b48d58ed51f421f340ee82b5055e329415987d71c5a438c1978eeb25ea47243ea9305006a0a6464482e5028a052c09c8131256639ec16c8dbb1ff138b636d87411c2a574c3839245270a1ebc2a892650a8a1e1c7734fc5ab7e54147e295aaa2b756243f087510ef61ddc6a5829d20de456c01b803500561f54a7b91bb1e81456e14e91e71dfa39c49e093bd222e35546b44e719ce204aa9e6d1e7279a330c14e87d5006a379c738c1af015142466ea9090a5ab1cb4395851b02e63bf496a803721ad53166938db51bf649f48b8861b02b61f1ca628e71005613548ad915d1c0e462c87f921d09d6049c716831721ad32961e483d7196e1f829a8c6c526a15306a608ca526313a7626395bf0a85415ea638c24a3c73b9cac6553baa76564c3eb50dba7c644327c4c7c700563e24abf90db1f6144b68968d531c4944b670185a10b2a45cc89654478b8a511c734512d8fc20f247d091e72b5e44b43ec8ed3055e0b841599365204e) (ReplayFast.packedGroup 6 0x4b2c9268a1328d93986a6787cb0f9e479c6af8cc5193247ac3e350b3a1662d247304cc98b36415a64cd2a12065533e0b98ecd0fc2533c716c7cf1c5a1f62a67c7cf02e64ed4a5d87cd03ba357c3a0911f25f239a48d58ecd0fc233148d68ee305660ad4a6787d72632326409c8cc90f8e56fc93e8545221a05c47278f611f2602f43ea92ad1f9533263e78173276a52ec3e691e725f2415c76687e1198a33242a285511c2a4b1483487d5005a42ac7bf90191cda5104a548cb499931f3c8f381731c0242aca5087d4a63339442a295bf1fca00ac3e353b58f9e4ed4a6387dea2cb3b8c392910aa76b4ed40b987cf2b5e389497c926902da05c48b28ec3198a1d043ec91ad0a8a418474b87d71d6e554c1678ee31f6e56542b8912f0f9a02fc98c53b58f9e56bc3ec92f9276a38849348ec3198a05cc3f094b728ee1f2c3a08e3f0a8a1f5c74b8ee324f656548978cc9056256ea662ccc5055e1f7c3ec91651d6e1f5c3a09060a2cb1d0488fced30fb13d263ea8f49223e089c8b251ada35a1f627f2ce01285e02ba950d2a125de1f7aa06d15121b2274ca3e89e91412527472d940ca95b4304a568741258a1d6488587af25c63f946b691e328b94b8e6a98dfb23a64b8c7418f9b0f9a48f49b4545d8e8235b46d4941b1b0152b63a092c50eb21d5ca578ead0a8e56fc77387cd0a4615443e395c520ae55d47418dfb00a21f5ca56945d0f5d46b68d687d5261a1b6479e809518be318462d809701161f2ca428f511e4e578483087d71e363bf4a239587055a416278dd3eb1c0256fc78d54859e7a022c04b94850fae578471f54858e820ad43ef53f98fbe16849fc4e619cc63982960d1e71da602a279ed1e7004a3cf470080b09e7b479c01291ad0faa1b6479e8d5f01523ddc3ef4f3d9e7a4c3401291ad25821f52a4bd4970fad4b0636c93eb23ce02c4054829d051e4b0477182b5055e1f5c7bf87c7292f54148d292729e7b4c348f38025235a1f5436c87cb01f202a414e87771d223cf478e8fa120ae3bf474b9500a5335164634530da3ce0a6c98687e1235a1f5494c809518c2316c04b808b0f96479c14d80a721da525c70094c70fbe56bca4286df0a363bb4ad887d719563dfc3e384c3294d525e8f394c70fbe0a6c0538e01292e3294a2795510fad32963ef95af1dfa038ca57530dab5e479ca6387df05364a6404a8c6118b61f2c0538e0121da52dc77e80e3295d4a6601280a8a82b2124a0a4e8b9f8a4152957c135233133561958cd4a35b0a648f391ad004e4abc3eb8e8b01524a6483787cb01324c343f08ca50fb14c3698687cb0b421d4488b84e11bce354ca4692ef0f8e0abc7be4de78fbe1d0486094ad2215329628d86db1c7e354ca638ca5268644d2a99cbbb05962ee28d1ceff23461f82870cd7121c146b601392af0fae029c8378e8b253246b43e59533292e41a418983170fb238fc6f393d31dfa39bc9c4906d2a021f3474b8e7b070231fa9e9cd5320ae3b349a193f99c5a1f826f3cd5f0e8238542a28f270aa2379c82b52afa3ce0ac414c82ad255d55563ef87412aa94fae3ef874127d63844ac69385248a55f496c4cb7a49644ba655ccab0a3632dc9fc52af804e4a6495780a8a697172caa45315a62a1f2a6afc7d923ce357c9a587c70102380c76993d29abf56bc3ec91e703ca354ca1e80dd1abe1f1c040802b2802380c7348efd259e44a481991771eba05747d08fb31e1a319c0258c9b0fc23a441e480b118c206949ac87cb22e639b26afcd5f2a6237cc771919caa63079406e8d5f1dc646749da9302a5bb4b749c251a18b8a4684771919ca277077c1e895b4a0af44d42e28d532bca1f7a79cc5010a0a36d2892d0bb0b3244929bec2b51aa61f5c9be8bc71e714df67a2937526fa540279cce0314ba354c9b48a771e72284c9bc87cb23a24a7c8f3893d253637c4a3d89e113f64234820903515aa40bc86c8e4d287229b4762947d28c6274c4f48a091cb629ac78190992152422c84e903f293a5194590914514ca42d4a2a945f2b3a2c749538e690a3a540c89490332b12415c0ee857d23723b8c8705057969a2d4c85287d720ae1d0461b8d53227640148a787e107923bfc8f393690f9644a42cc8fa120661d1456a8a9d214e3754a358b492a62450c8518b3d238a38ec5e59039179240f4a338f4720864a5c9cb90b320fa2ca45938d23262e334c7328cfd1ce53d1e7a38e01279e4e3c0584e39a8fa50dc8a890d913a627a45048e5b14d23c0ca4e946528c6299485a945528be2c74a228a6d1d8a426485492a72116427481f8b21228a42dc3e68a9f28fe47f471c94f0a4434bbcac4934b2b7e531c6a99221296e38943f093431c5a1d0470a85510a894d0e3a393432a454886aba8a130b6a4d2cadf950519e2297497789e1298e309477182b5055e0acc42487d716a653247678daf244249f46e4910d1e6229d488387d5165249e4aee92491bbe1514833877b0ab2155c3f08e9120023ec47b491f521e9377e6da92df1c42476486c8e4d287229b47628dc923aa354c56a893d178e1d043a28c3719ee410c6f887cd153e39148fe908113d2281ca4090a91406503c58f946314d22cd45328f03169642d4a4e90a5215e5194a2f959d162e2d1c59690a3168638eca338bcb207a2f249978ddf229e38d48028f692bb549266e495751426)))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0b7816d0f9e2b5489291ad2b5e3094a5d87cb14ee4a6c8e88df113a651f4a3d89e928c62824a0e8a6b14de427c781909d213240fc8549477200a453c7ba8fa11da62f1c72a914528a65194918945f2292410453390b5215e2a742bf8ee31f6d45269348ce902e605bc4f08f7529761f2c8e8929f127a4a6c6f8947b211a27ec2bb8ee31f6d514e5098f0f21362a7485a91fd28a6299a8a2d14522924eac58f4e559d121f1c6348bff17fa0ecc19c8337262a36cc6e691d520de3d3a918c7cb1dfe529491880911caa02b40848f2920b13dd63e795af20ad51de0b9816f28ed486e3f08ee3243533a63ec926919d21f8489e95af0a363322674cce924d23dd48f387cf03be480a7bad269227a56bc7ba513d8f9e077c92a4f758fb21b6c3ba93851eea3b4c9348ce920c21f5c7ca851b1992415c7d085990b2a454c3e5913d0faa197406e90431e1a4c1c77182b1055a0b8c9289595218a497c92b8edb21ee3c74700818f19de48bc95d4f0d8fb21b6c9c287750cba410c7c795d524d23b4c6748f0d20c21f5c3ef8f6d274a434c6c8918d1d1238ac71485350f8e1d8c69884d9245a4564ac89100a27b44f43ef4ce98fbe33a497587d902e652ec3e58ec924d241843eb811b055a46ba674c16f224935ce6b992ca9fef3fdc90c8db318d233a49aa55e583be1f7cad795e5234149a693487cf21da49a43e7816f24d23b8c90d87e127f63e3c7cc87cb0a421514adf8ee70f8e4e1483491f7285949a677191e724d21f2c94d8a770fbe35fc93395e515aa30945e3893d14ba3e3c7ca8a13186a3edc88593fb24361f848028eff229e50fc2a185452b1a4afc6c285710b0616246c0931120ae27ec54e8d2302e6467c6d88dc70fb2146c8ea89e1180e5044634543fa4ce479c7c78e011dce4e1488f943f014d49a63ef8d7f24ce57947c794e31daa3b9c7c88173233d499e93387cb24d2538a933d26723ce0a6c6bf9495217643b479392692ad615143ec94792a063d2c1e68eb728423e243ea906b0d8e3b8c7db85710b0a44d488683eb242a0fb48c590d70e5a442a7a5c7df0fc21e0c90d8e850e023d2a933c7d720c21f626bfcee320663e3c7db8d7f1dce499c8cfc7df233e19648f287d89aff446c2c28544a33f4fec88587df1c22467c6bf90691b6a4c3cac693cf1e4e04827cacee31f2a1f6292cd25925361f2a970d2e1239553d60b987cf29ea44929dad26f1fb1449689287cb0f9e4ed43ec91e71bf254ec3a38cc525f232cc08493f10ef63a4478e8cad218932ce65980a6a3571f2c8f3802b1f5d44963e78173276a3b343f08df92a761d1c8d6817102da1f6492292f91daa1f348928d5f2356077481395bf2a4e548cac684cf1ca204e49ac955321f60b943eb8f2f234a3f22813c7cf02e64ed4a9d87471bf2207c0b8816d0fb24be48928d5f1daa1f340ee91ab20ae39a476687e1198a46b43e3802b204e41a436c913126b24d946768cad28864c647788e7b221e3dfa898c7c70f9a077402381392262394463591ed2a45409e3e387cd03ba1d1c8d6877b2686409c7008fe526b2510c0238cb0a24b1f3c3ec91e720ae39a492287df20c21f5c892877b2b621544a9487c71d1200aca505529ab7e41aca9452438fbe490c3bd95d30aa249942a28f9127f537e6a9d8747223d340e6818df8a50741a49f886d92506029c0548cc120b154ee3e7953b0fb2533c3ef91e7198a1d0471f911f0fae3adc8c180a7258232f482c5183a99e1f7c3ec87cf02e64ed48f3874127e23854748911f2b6238fc3eb92f91c4a39a4a9d8cc51d1241bc08487c7230654a42a891f2a3071f6483592450f96460c8a994c0aa771f649da87cf299e1f7c0b987411c7e4be488f87d7224a385474894a1279e04242a293eb23e552863ef87cf0fb21d0471f87d7224a479ca5087d52a761c04990906f1eda536aa50d1e7284144968f386d928421f52a67d4cf0f9644943e781730e821f6415a938f0fae52843ea803525814496a678a770f9605cc3e78d5f276a2f1c52e8c25198a2b5461b91250fc239a471092f71932278490082b323a247ac94d893d218a54d499c87d4aa6b332454f87cd23fa454486c8e4d299a29b476290812152422c789903f140e51f472d8a691e063c3ca328b21228a1f5c3ec87c71d6a49f4adf90570db24e848c9953514261ee47a095830eee12f49158d2299331f3c0b98d5f1cd23884a6787cb198a32648f587c6aa6b2eeca5987bb0cba54d2892d4cf0f9605cc3e78cc5224a07747e191e70fb24f1c15987d5218a0a6401a80a8a24b05cc3e78d5f276a3bfc61b94cf14ee1f2c5e38a5d211630946628ad50f9a2a7494f91251e2640bc81f90d9199240148a787d9180e479c7349503127a4a6c6f88e451bd639844f0817102da47ac8e889e90f8e51ec504941d2b7e3f54780944514de29a46788a651d8a3c0c8ea90b521023c3c63490af21525194a2f92a71642567458e914528d6429c81a8e4f1b723a9c3ea8b2728d93a9e14c8ea704b6546a6dcd2a7216e56745a68b1d292a24f46dc8e4728422d4c8478b3d18e231b44fc8e33206d393e54e87cd253e40bc86c91e7127a4a6c6f88e451bd627a45049445283a29bc76290812152357c52e908b1e2640fc5348f031e1e5194590914523a251ec7808a65216a42bca2f959d1dfe00d43ea8b2728db) (ReplayFast.packedGroup 6 0x525475c8fd71dc63edcaca82b1055a43dc9948f490eae157c32e85ff0c5a17e42fe85f52afa55248398d711ada36dc8844d91a4d21f347ca93eb24860764ae48f2702ba04c4674928d223e4d8494987e12a8204d409d87d90ef63a449c2877524aa1f3c8d687df1b2234e488190d122be146c393921f209a3a14a7992d91b463ff46da85331ecd457e3e791351cd2154485d915e9a731f3c28b8d392269440e88f92690f9a3e549f592432b921f649c292550f9e1f7c8818e690e4e4a0c74251038fc249a43e68f9527d6490c0ec95c91e4e057409892550f9e33a4946911f26c24a4ca4a90bb0ef636443ec9541027a3a243e38e910fbe3b8caca910b21ee55f43919073097a440a9f5c7d920c2447c3bd8e91270a1dd467493612486309492a8ad50f9e24f47ca8a1324d21f348fe8df71c5e2a7c61a817329ea40cc89a8bc7180e4fac3f090051dfe453c7b591d90eae15842a8859f0abe157486c8a75124a272c9528f131d12281c81f87c71e2229bc7629081215245146e092112582380408d803513c21f54593947d18ba518c6f8946128f63c3c84694652082299c85a90af28be5674930904d1d7645947e08dc523193aee6038bff1d7231a42fa8eba9b8349547ca8a1324d21f348fe911f0ef605cc89a8f6b0ac229d467491d921b24a945038f1126c2490c2ae8e890f8e157c3e7859f0aa21d5c6128c350fb24fac802914f0fbe40cca7a8e91270a1dd46e0817d1f823f5c37b906f27b53f0692a8ad51f2a284c93487cd23fa37dc7178a9f1e2640fc5378ec5210242a48a287c71396249489287e110963bfc60387cf292a42ec5e3817320c22d54674893d0fbe45947e094e92afa35dc93789e11bda51f4a3d9463211a29ac8208f0314ce3c3c85a9465215e4a9ca2f90b72b3a2c749308b4d214a3b8c7db959521ee1c8c8398f490cba33dc85890a725b6450c59f8d6d1ef6348c3cd915d24593d263ea825d006a46647a4522d8f8e48b46a091011c0e56dc97991fb248e36dc2f9942a9b83495493487cd223e1dec0b991351ed633a49b092430aba3a243e3816d251a157c3e7859f0aa21d5c3ec93eb224a1f844259033292a42ec3ef94f51d224e140ec91ad1b824594a74957d1ffa39fcaca8d572b8a3e447ab92091b613ff63f0912f1ffa43dc6378c8b23b5370692a81730f9e46b493487cd0fbe3f5c77186f72afa56548978ffd18de322c09e87e31b8241cc83591029ed74954a7a911f0ef63a4492192690f9a1f2c8a981751ece438604d9250a7d749540b99135223e1dec3d98ee31f6d4c0e3e5809103fa3d9a941d2830f8e07647938e8326064facae290e0a7d71f1c91693b2a50703a466587d8a23f490c674911f0fb241843eb82ad2505447e76987d8a487490c88f906ea487490cac687df0fb2418436287d72afa564a921d36124861f2c83793eb0fb1490e7ca92550f9e490c79392690f9a57247b58e8315aa2a7c50991fd1bee38bc52e8a6d212640fc4f091d1286e281c7888ce9253624f4a3e946314d6427c84090a9228a29948508f0f28ca1dec7488c25235a30d43ec8c0720c255fc3eb87c7251a56fc5e385432b1a15149f584cf14ee475485a90af28be4bac8be8f792b554bae3f090051dfe07fc8a78f7323e631a404880f529493dae92a877b1d224d840b994f5226a41bc3ec85610a8a41847b987d7011a026c92852438fb2495479287c719d24d84830937927161f5c9218f6b0f96023404d9250a4ab49a43e681d524aa1f6493487cd0fbe4bac0ea95b503da1f847188f330f963b8c88590ed20ce1cac82b4f33a5d63ccaae4d5c90fbd33a693487cd23ce1f3c0ea87df25d605bc75f52698fbe49a467491e70f9e077c0b78e7499d31f6483087d70fbe33a4ad0959f2afa564a674d26919d23e5406e947713c24a7c49e94791be251ec509913b20824234a5e87d5210e44f4ad787d91f1e3b4caea8e89251d51e63ec90610fae3e3c15691cca2772f1c67489e1253e40bc86c89d313d23c04533913b28f251dc9348f9519d203743ec913d2b5e562483087d71f1e077cae393c9270a1f1c91695e4a8f333a44f0929f205e43644e989e91e02299ca3b926901ba1f6489e95af2b1251e47c787df213642d453b8a752976491429093cd1eee3b9c2a58e8922e9426e56a929f205e436467489e11c9a274c4f48a09283a3c045358a672142426ca328f95142650e45378e2f213e427484c909721524514934913d2b5e1f6483087d728f23b4c74487c720de3d3c7088fe3006a021c15695849c231f7ca3b92691f2a33a406e87d9227a56bcac48e110f8e309449e921b1dfe2784a3c8f8f253e284c61a87d5164e575432e9289251e49646da917d248a4c748028a771636453c59892cb28be42b48579089216144ee7ca8a13253e40bc86c8ce913c23934a1c89d313d22824a0e8a6f1c5e3c04535909f213a428484c909724d244f42ca8a77216a514c6ee914524d244f47d0921b22762b54a328f8f28ee49a467480dd0fb244f4ad79589270a3b4c74487c7245a486c7d0913b15aa16543e58c7d262a309461a859b200a453c77f906128f2301c5e38f750afe2a74857945f2b3a498466987d5164e35cc7fb8dcd1e9e36d27bacee31f6d51de67487d920c21f5c7ca928d127a486c509929f205e43644f08e4d287238bc9348c07186a)) (q (ReplayFast.packedGroup 6 0x209414d83cd28e2080c6df83b71d6d506e92a92690f9a1f3c88f95af243a33a42a28e970fc20f34a388203283650a290ed11f243a1f841e6947101ea506c3e5521da23e53ac83492550f9e56bc7ca8f2724d21f34ae48e830fb255fc3e38ce90a86133cac68f411ef241ac90e959b0e9a43fa7dbd4592401566e92a87cf223e56bc67485431f2a3c9c93487cd2b923a0c3ec957f0f8e133c7bc921d20d6478475787d519f21f7c2f1959b25e2173c7db85f72185566e92a87cf223e56bc6748f951e4e49a43e695c91d061f64abf87c729d6043c83087d72b8a47842a28db10a4a1f2c07a959b28e153ae6748f9524aa1f3c88f95af1e4e49a43e695c91d061f6483087d72b8a55fc3e391e11d5e1f542a184cf19f21f7c2a2958d29d604a401b9241079a1f847a08f7920d61b1c90e8fb725e2417487f85e31b62347474985f30ef941763a687e09f6f1f5492a87cf223e56bc2a1957f0f8e3de483586c72b1a133c7a090610fae57142a28fb7221648bc82e8d131a3e525468590ff0f661d7489a8db10e5a173c86b521da43a03f43e54d0b8d8e1f1c2f18db10b9e3a4c8618d0b0bea462c28b8eb8a4833e5492a87cf223e56bc79392690f9a572474187d92afe1f1c8f0812928e203d43e5941b99d23e5492a87cf223e56bc79392690f9a572474187d920c21f5cae2957f0f8e478475787d50a8a1f7cac4941b0efa537c9789240ab8b1f7cae28fb71ae248ba7c9cf93245d51c688f92550f9e56bc7ca8f2724d21f34ae48e830fb255fc3e391e11d5e1f54674854320c21f5c9468cf924aa1f3c8d690610fae012488f95af2afe1f1c2a184cf0fbe1514ac6829b1d6e4d643f094712ae2493c6894ce9a23e0a6c837548ba23e0a6c8378f95223e522c3eb87d919d249543e795af1e4e0a6cae492690f9a150c2a28e9724fe3a04665802b224a53d41e680a70fc201e4a5b927b24a149fe92a87cf223e56bcac68f9529161f5c3ec85430f8e133c8ea91e113c2151474b8ce9251a2d547938ad524d22a7c50987cd23fa37dc7178a5d14da424c81f91ad2b9224f461a8bc7180e49fc0ae815702e64494a7a903302da012489a83cd1ca233348c295150fc238d4aca8ec528e23de47ab9081239a4c444ab90a928fa50dc6f8914528c65034a3d8a6528ca51fc85a92a7215e517cace8b1d28d62d349218c69214a4a0472e527f980e2f1c92a87cf223e56bcac68f9529161f5c3ec85430f8e133c8ea91e113c2151474b8ce9251a2d547938ad524d22a7c50987cd23fa37dc7178a5d14da424c81f91ad2b9224f461a8131027604e409a918524fe487c0b9912529ea44d41e695150fc238d47628f79296e420498887cb258649ec854943725364514a3e940d28c6519453292a7216a42bca2f959d163a2d34852924325025294634907f1bc20dbc9a98ef328fe08c4643947aa43f3e5493487cd0276447c09a948b0fae4a3492a87cf235a04e409895af0f8e47842a184cf0a8a56343ec8f27053657247418cf9243e1f547718fb7245e344c6b8958b2ae14fae78190a114ea299494d947d28c5490e74b85a106d64c0aab8c7e11ef236d46919570a91741843ec511fa23e1f5c83087d8a23f447c3bd948b0ea21f8493487cd0fb257247ca924303b24fac9498ce926c23a249468f271d0605740988d911b32309461a9005229e49542ae938b13c2301c9c28775026a04ec90f87d50cba33dc9da8205209a38945e38ee32b264fec393931117fe438463453b5978e49543e791ad230a1f7c8ee8c692b264ed4ad0957ca917364479387d9223e1dec748924324aa1f3c93487cd0f9605d407e948b1c3654f474a80a11df936465e38ce91f2a4a3492a87cf235a572493487cd248607649f592931e4e05740989185026a04ec88f93611d121f648308b55184a2b5450991fd1bee38bc54f8c35139636447d081bd271625544f0921f209a40bca1b90d9140e274c78889e914de280c8499463207e29ac84f908121524514a9e93a31d6e545c8339153076a1f2c937955d1fb24802a8bd2550f9e46b46748f95251a490c93487cd27d60764ae48f2702ba04c49498d910fb23e849c589e1037a25544e58bc7230a3a0c88f93611d121dec6128c350fc240140ff820523ba453c3e58c070eae4ed4634553d9f2a49a43e693eb24860764ae48f2702ba04ec09a8ce90fb249543e78fa12716487c82691291d0637ec88f93611d121dec3ef953d20de545c8a987e103fe564c3e587572af9454e8be8f791b6936465e392690f9a490c88f877b1d22364483387cb22a605d47b3809b24a136466128c35200a453c4e58d9117fe55048708c0718d1550693487cd2486447c3f087d90ef63a4492a87cf0a364e2caa0859f22a60ac41568ee8a1c349a43e68f9527d6490c0ec95c91e4e05740988ce9251a447c9b0929324aa1f3c8d69185026a04ec7418e890fb21dec74893850eea278490f87d50cba33dc9da92450f96454c0ba90e11ecd4ed692a8ad524d22a7c7ca8a130f9a47f46fb8e2f286e281c7888a6f212640fc81790d913a627a4501946314d6427c84090a9228a41845aa8ce90fbe564c128957d167a4ed2aa0d2690f9a3e549f5924303b25724793815d026233a4946911f26c24a4c3f09541026a04f409d8e831bf63a243e387d90ef63a443ba92550f9e1f7c89a8e692176) (ReplayFast.packedGroup 6 0x30dc6648c2524021f843a2912516a62f1c72087cd153a4a7c777936f0a563c3c6f88a13234636c4a32949b2ade4a9ca198b29268139063eb924d0f9e357c8f3893d01c63d140708f272a02037c3e38743253a420cad487e10e8a39042b9852b25ae3f6a720d24d0f9e1f5c7a29375178e1f648f380e3271a2d4c6af8f272a02037c3e3893d01c21d0c94e90831bfa29dc94d91d12b5252bc61b8cc9184a48043f0874514ba449489c89e11c823e84a2694751fb637c4509874f28f636c471c8d1d1f162ca2720ce9701c24aaca498e411f4e339c8f94fdba49a1f3c7a291e701c64e346af893d01c23c9ca8080df0f8e1d0c94e9083224a33247ed8777053a4e3c0544fdb99921f6482b8f4501c64e3479390691fb6524c19594149bfb56a43f087450f9e52bc66490451d9a154c2ad8dfd1e161f347718f59223a353c9a881dd1cee4a449988fc4a1071f3ca578c371992309490087e10e8a1f643a18a5d227227843e58a752b5a41143a894a30b4237f450987cd153e3b8c6b48f59223a2f1c0ee8d4f21064d4473b82b3292e520a926cd5302de078c75f51ef980e1f644f0929d212a5204634536f8fb256247a280e320d21b643ea936f27e21b44362931b0a9236d42908dd123dd51361598c8ea31f16148865583a8fa560a876c1dd02ba070c8715597a79e56a409095971dcd340e32e8d029cff354c6af8e7f06fa3fca664ccc921da1f3a664d4c71c7d3fae7f587d8a2732b546a98ad6a1d305bc89252cb8faa2c9c965500ba536402c3e55597a0d24e12777ceef26e6565c87481e30f9e55d4a63913919921f2c3f09373231e51343a0924ca1d34dcc8c790e921ce4fbc6a98fa11c49463e1eb87cf2aea463aacbd3731dde565c8f381e307ae3afa777c16f1dde1f840b79125079238faad4d5a90fae0ad49b94d8b8056362a9b9d3730fbd38fe3ef87412b5d56a6ad48e3f0fb156a63ec95a90f9e350c6a28d4d1b9638848f393769c4356a43e78e211b9643940ee87cd23d247ac3e350e5a1ca3ad46a18d451a9a0f4c1e48c250fc2480461b87070e824cda75ad5a9224a1f3c6af8eb521ca350c6a28d4d1b9634fc92a87c723d256fc93e87cd1ae2481c6b592a1298e309474a85b51f3a07fc1be95229f3b48047ce8c370e4e1d043d74e958f9e531c61287cd2b7e44947128e952a460df498b92010faa4e1c61b55238f9a357c7af81850a8a548c3a09204a4ab1f3c71091eaab5356a492a555986565562ad4c1e31aa64394ad4816f21cd56a61eb83d907a230d4ad453378f021eba75acd431a8a353415a8eb5266e442a872cd431a8a35348728eb522164cde3a087de9d6b1f7c38387d8a6e71d04ad750e5856a1f648728dcb1a8635146a693731aa6479c9bb8bc71d6a1f84aa78ad5266e29748e991c7205e436449e929b1be239146f5943914da422c8758a091e2229a484f909d207e2d4c8c08d3f2346474497791eb28f627843e393eb2b7e47a493e90990f9a481c85481dd03fe0df47af914528ae06140c18a772a0248829bbd37719d1553e1e49124a1cb3ad43f093730f9e078c8724eb59d6a553c9b951e99a8635146a691e924f9553e3e7816f0f9e0f5caa74eb5a6e6354c56a933714ba474c8e3902f21b21f648f3893d253637c47228deb287229b484590eb14123c44534909f213a40fc8e88dcb25de27849f5909921524514a3e8d431a8a353469f91a3178e47acac187c714ee3ad4adf927d0b4254146b88d6b1e823f1a977cd53287a4bbc674527da4fa56fc88653379abe4cdc3e752558fbe1d0492a53738fbe1d04ad750eb93d64744a3d51d39a8635146a68dcb1426474c87593731e2e4434adf91eb0f8d3c5e8f487cd1a7e350c90391d31a8a35349b98dcb1e2e354c0ee87cd2aea474c6fa92cf0fb23a6438691eb0f8e131c7d2934d226537d6aba8e94a1d7284c87587cd0f9e37d49ab92a2a1d71f3c6fa90eb03d21f3c6fa8d431a8a35348e991e9221a43ac71881f10fc23bec29d8dcb0fb2482c876906f1ee21f52875c7cf02de43aa6fac1d503c61f343ef87131be94d5e1e883d726ae1f82874d0e92b6a4b3a874d0e92aea56d476a87cb21d256d47ca8d5f056a1f5c76191d31c4255d47128eef0fc251347dd8f2d0faa0a647d687c7098e4dac7f7939d0fb151366af8e9d0f8e00ac1578fae9d87357caba8ec30e821c4c8608e251d3a1ebc3e387890af651340158dbd0972360414e942e9f2b1f7c3a08f94a6d756fc9b55341a16e4d027ddc7d923ce55d4a6390570e821d1c9fc87cb1f0e4e747718fbb24e633a68f587c69c07380c52e53379c0649546af83d703be4cda86dce970a76436a7e1c7df03ba3f0aa17ce01285e029aad7d2550f9e447cad78ce90a8a3a5ca758173224a53d489a83cd0fb21f8483094b724f61f5c1e687e106d6522492854eba23e53ac1b9948b24aa1f3c88f95af19d2150c7ca8f2724d21f34ae48e830fb255fc3e3941b1ef241acac684cf1e82478490e812b006e53ac83087d72b8a3abc3ea8cf90fbe151414d947118ea31dc94a8fa103f644d48948eb70f96147485d85250ebe44748c492f10b9e442c9178d0b25a94a56024928d1d2e0a6c94a836d1f194a567a08e970f9e1f3429285a10ebe4a5488e8e7f1d6e0b4c89791891b8e4bc47c9548ba836487488f87d920c21f5c93487cd2916))) (q (q (ReplayFast.packedGroup 6 0x2f1caa791a50a4a150c7938c37127a46b47688db51b9a1b4482690cd1b12488c90c93850ab243cc492862f05665042871c7df298e357c89c8c370fb2438c9a154178fbe531c6af9139186e1f6482b93d321c7438c3689416aad71f646af8ed30a6e55aa871c52314ba479c49e8c25180e1f644f085a10aa2153c2a69005219a24944e5914f23aa4a62aaac3c9249a1f340ee837d20be2d4c61b955515aa357c52e908b153e47f44f091e723b2436472694cd14da424c81f8ec5210242a48a28523127a332461287d921c63cb47168ee305660cac1979575295e53249118a131ab25034a3e8c8f2a3e5194a318df122964a9c532947b216a51fca2a945f178e4f8a926d24d288a447c29087caa88b49343a08521288a3e1c5a955558fb2354caaa524d8f9e0f443e7924d26e5511671f89e10f964744a1b929f205e43644e989e914125114a0e8a6f1c5e29dc762909d0fb23bbc50991e7127a4a6ca3e946314d63c0c84c90971be251eca298ddd228a447c7018a65216a51546ed92a7216e1d1c89c83c928be43a47a2936f0e8214ec29c938d025633ac07e80ef1fe23f0c54e8ee3209d49569ca9004a09f357c29487d90e8647543a08f2d186e354ca818bc70a7214ec3a2852b163a44e47018eef14263bfc6648c25180e27848279255217652543e3927d0b0227ec8469041206a429c9f192db25be47149128c691b6a34149ca90ff0e32401288fd1e72b5233243ec911f079243a49b7852b26c24e14aea8db10faa371c01a93d9015152be7a2924d0f9e357c3ec9125199252bc29c8d2929c63bbc95f87cb2b5257548dc87d5221a334c2c29055280d34a6a578d29249a1f3c6af85391d2e3d143ec912519921f341be94ad0f9607fcac492ab240a385463e8cd30e0e41543da8e730faa4134ac054ad8f9a0df43ec924d0f9e357ca5785391da634a474b9125056652b46b892cf291a44a4a9f911b27663e8419593b1246e0b3ca204d71a49a1f3c6af94af0a7234a43ec91e71da61f341be94ad227229748458a9f23fa27848ec90d91c9a53345369093207e0abc15994c90a4a33249228b531dfe3a5c7a2893d235a44946128bc71ae2340c3ea80351ce229d476290812152451469e8c371f8638b419595752446284ca3e940d2822518ca328a65254e42d485b90af28be2c74ace8b4d214a48646ba92df23aa4f8c8e18fed1cf636cca1d8edd1c6e44340609220a4331f3469485391992309460387d91b6a41ac36887c720ce4efca929005229e31a490c91dd040a387a69ecd030faa00d469e82af05661f646649245234a3b4c1d5905525c63e7c8828da91da23a346a48e7d21e60c4c7b6932aa20b401c8828f6d0baa4b8478c9304a95b1f6492687cf1992357c92291a51e8a44946e6832f1b6a4b8c87194ad20aa1f546d48035062e52e488291cb1de535c689c8a9f249a1f3c6af8a5d0f9a47f44f087d923ce476486c8e4d299a29b450382af0566532449e8c8f1be239147f3940f14d2427c84090a9140642847879465254e422c849903f228a2d4ca578d290a723324922951f229646941be8f45224a30946b88c371f8638b419595752446284ca3d9463211a29948209085215e517c9f1947f14ea07fc90253e3963a56745a690a52acd35c61598d5f0a4a1f3474b87d919920eac82a94ad1f3e35c43ea93e32496575c6d894df006a39ec09a8f61232a4bb486683131f423554a7d8126a143278478190a114ea29948e8947b28e5559e77f8dd51686519cab38b49214640f45e48c070fb238ec8488bcb232e42e481c94d4aa3f33248c092df29be547aa57cb53249a1f3c6af8e9714ba422c3ec91e7127a44e44f094af0a8630dc796874524e61f1c92a87cd153e47f41be8fc305660cac197900b191e488c8a8947d1be250dc86c947b140e5334a398e5b14da299453490932142427c81f8f0f2102519485492a7228a42dc65b949523d61f2c53a8e2d0a4a148c85a95750a2e42bc509945f28fe2c74ace8dd5169a2d2485290a31e8132de3e687cf2252446c7d08cb69e831f643a190950e8a3bfc6648c25180e42ec5e391ef21224e548c092df244a47148028db11b6a17b42758f410d8a43fa92ad045209e49543e55273a49a1f3c6af85430e8a1f649c694af1d2e3d14892927d24e63bbca8185870b0a501caa2936f0faa18bc7cb52738fb21f341be8fc305664b34195832f27c6492c9398e7b027204d47af87d5040a0a648cc932b024e096c1318ffa9e8b3d1406f8f272a021f1c3a2908326361f340ee837d283205246f98ee30566436a98dc0d701c2420c90c924d0f9e357c3ec8f270e864a743a280df0f8e3d1407194af2a02297484591e7127a449489c8cc9180e278494f8eef20da4c6c295902f14261f2c53b91a321b237dcad491d1253639345368db128c251f46f8936f281a3b1484c946328f6519484e90972152299484692a7228a42d48209455206a517c58e8bc7264a429ca358c69272a40142cd8f410e9e0ad43bb87d72aae4dd4771918ea64b4c9497b8ee324fa1f5a841d083056a4e22841d24d0f9e357c0718f45295e4bdc89c924d0f9e357c52e80e10fb23c9c3a1929d13c2479c49e80e31e8a540406f87c721064744a1b94cd14da422c503929b28fa396c534909f213a40fc6fe8a771e064264854914522a243644e995a9295e) (ReplayFast.packedGroup 6 0x56343bd938514da3a5c8af8e910f763b148c98fd723e64c0c5dd90810fae2d54abe8f8501ea42a49468c3714264a048a28fb69e4b56bc6af90330fb2531c8d587e11ba216d42cd87cd0b421f2cad48f250db61f1c3bd93850f723b9c97a8e190a863a049f287d6a06756bc6e891ab0fc2166c3e681dd0b421f2cad494c71aa640cc967943d2b7e3b9c3e393850e9e556483492c50faa00b496e9492a87b56bc6a98d5f259e40cc6e891ab0fc2166c3e681dd298e15142a180e30fb250f4ac4877523724e1485e51abab5e0f248d58f452a9d46ae6e891ab0b2a1f2cad495af1abe531c8f38f25055e1f1c8fc8775270a3b9c95f8d2326763ebaaa7cdd1235616543e595af1abe354caa794c72b2e49342a251abab5e357c8d585450f9a07741e48dd1279e1f6476982af1fca0acca2151ab8f9a56bc1e48d532a9e37448d58f451eda3a442a88f729edb1f64ad794c70ef641a49f88120a3573744ad78d5f298e3c9415787c70fb21b6c3bd8551235537463ec8dd11eda1f843a891a49edb56bc89c8d5f1eda1f1cadf8dd129c62a7c6a994c71c4a146c52e87cd23ce24f48948f2702e64884653932d1952321c8fe91d921b239147f38a0313c23934503940f14d24284787946528ea284ca1c8a6d213e420485492a728c629942a28cd314ea42d4857945f2b3a2d3458e908b212640fc8a2958d19e249146da8f9b23aa301c7698bc7184a46b477f83c9234a155c3a889cb200a51eca3f8dd528d62d246348e631c7a40c46f08e5706664a3494995e71d6e04c49ac51a5ab5e531c6af8d531c4a05cc28d8f271eda1f1cadf85451ba2334c53a92450ef61cac39782b50fae46948608e8a99a7156cac4877a9ba356bc6af8f6d0f8e56fc2a28d53298e389428d8f2702e656243bd8e911ba23dcc3e6924da49a0ad43eb4f738f9607fc9c78f729ba356bc6af8d53298e389428d87cb28ea05cc79395890ef656a47b687c72b7e563467885450fc21d346da8dd119a61f54aea852b1a361f340ee91b91dc644327b6d5af23ce3b4c7b687cb055e405a7b6d5af1abe531c6a98e251eda1cac3bd8e910eea4b3428d91e700563c9c769817328ea491473890670fc239fc1578e830f9a3fcca718f051b3a3f92741c7e1079246b40ee95251d060574025813126b239b417290f5040a328464e4d9d8f4236741e492cd1abe14847568d851b6a349c692912b222643b465692709edb56bc6a98d5f1c4a146c8f3802b1e4e3b4c89481731eda37343e68f911ce23fcc29094e31fca516c7738d6d056a404a7c8d1e71f221f2a7b6d5af23ce3b4c7b687cb055e405a7b6d5af298e357c6a98e250e5e4e147b6851b23ce00ac7938ed3225205cc738906714ea1f8473f83c9055e3da477182b327e60b947bf8daf056a1f5416c82d51de2320464193bf1ec256fc91e8ee71e32388ca8880471ada32148014f61ab5e357c6a982b50fae3c9ca3a91ad0a8a3e6c8d28f6107564f426e6d5af1aa6389428d8f2702e656248f395af1abe354c71281731e4e37347c88a750f9651d40ee952500563b4c893958d0a463f942a38d252226023c04f95e0a24f56bca638d5320ce1f841e48e7f0ef63a44712851b224e491489491ad1b6a3cbc7b78da31b4a43d41019359251a1f5c809905523493e4676995af055e405a6e6d5af1aa638940b9947503ba556428d802b1e4e37343688f912a9a1f2a642c1dd055e0f248d68f6d1ed24fcc15982e51efe1f546d782d905aa3bc49df8c81190a1f8c10194869f2356bc6a994c71abe38940b9947503ba419c3f083c9270a146c8f38ed31e4e00ac7388a751f2215142a185251b124ccc15a91a51a9a4324a578dfb23353e46ad78d531abe38940b99475225248f47c895552ad6151aaaacd8921920ccc74051a58fb21f7ca6392451abe354c2a2958d234a55543f0901b0ea252342d08ecd20ce43348df87290e5e36d46d492e71a9e35a46a49213201d55563ef8d5f29c61f347cd85430a8a1f64a6392451e4e3b4c6a991ad1cfe0f24aa79555178e417caba95ad274251d474e8e8d27a61f547d087c71ba241a49f882af277e44c4728812702620534a34935919c633849b28cbf1efd417e50987df1f36417c5a994c71abe15143ec924523ce55546a9954f1dfe44e452e908b29c62a7c789903f13c2476486c8e4d0f9a47f4a668a6d1d8a420485491450a8656347938c37127a46b4a0b90e30a2e14748948f111b6a41ac6e690cd0f8e155c015955913963b4482695b72432255c7244f118fbe354c3ec94c7248a357c2a2958d2272297484594e3153e3c4c81f89e123ce476486c8e4d0f9a47f4a668a6d1d8a420485491451dfe55547cd905f16a6284c8719129282e147428b8a071e2229a47818f0f28ca4a9c85b954f234a14947938c25186e24f46038d7525be47545a590a5253241a436c93f10e5e049cad189d313d2280ca318a65216a42bca2f908f18d2453c8029141203640c48e18de0ab4742ec82f87df1396568c08084ed1fe23e8c8038f9ea3872ca496f8b53163a56748e18b4719ba428c6fd8e3b17964cbc5e4903d28ce2d0c5968b17162235446a690f31f7a35248bf5299984a301c4f0877b20ce155c2ac90051396249494c914e9da31f7c6a987d9298e49146af85452b1a44e452e94e3153e27848f387cd23fa3bfc7cd905f1426)) (q (ReplayFast.packedGroup 6 0x3b9c9c987e1200a337c8a790952946560c634539399921d449c98ecb0eed52763ef91392b5e380c6af8eef14264a7c81790d925361f2c952943914da422c53a8ec5213a40fc8f3893d0e8a1d1c159900b1be239147f38a09283a29a4781909921524514a4e9465254e42dc7718fe30faa1b646648cc320860ad43eb927d0f8e00ac6a985952716301c3178b53296641b459395030e8630dc6128e3f292a42ec5e39045221a45c48108b1b16622d34852946f1b6246045a390a31c762f2c85c920119be4a7484a94a318d24e548028751237a39346e795daa8df3f8c59387df22724a6c3e5929f205e43648f3893d2b5e357c3a287470566402c6f88e451fce380c53a8eef14264a94504941d14d23c0ca4e94651c7e42ec6a995030faa525415a87d71dc61b646648cc3208644348b8902116362cc4822943914da422c762909d207e4264854914524fa1f1c01585952716301c4f08b5329661d0c61b8c25178e51bc3f0900519be453c84a94a318d25124a2c8d7b1afa4714228935aa8df1f7cad7874725361f2c15a87d71dc6357c3a28fe30faa1b646648cc3208644348b890452272380c7778a13253e40bc86c92a5287229b48458a751d8a427481f91e7127a0acc8058df11c8a3f9c504941d14d23c0c84c90a9228a18bc6a9859527162d4ca59852120da540c3a18e3f292a42ec5e390e928de1d442288777237a42fcaed8feb1af2567c96694c52b7a3f0c895529b9fc61f5436c8b27253e40bc86c87df1dde284c6a995032b5e1d143a19139186e33246128e3f292a42ec5e390e91c06422c8f3893d2b524a6c8e88df12996274ca3d90eb28722824a0e8a6d14d2427c84e903f1e5a1f8471a91970b3655bc8a78d97208636c477389e11b8614ac78093eb240254045329099215245149108a77281a42d4a1b946528aa54cc953945f23d63b3c85b959d0f8e4a3c8d18b4d1faa40ec04e8d1720824cd481a91b9153a36ac8538db51baa4c7472f51b98f8e1f7c0ee91b91d26172c90987d6a443479c91082af23d61f1aa1bd1e723a24a6cad787432272380c49e9437055e47aa796c7df227256bc7018eef14264a7c81790d923a2532ca1c8a6d2116274c8f3893d253637c48758a09283a29a484f909d207e51ec7f187d50db2354ca8187450e86332471f949521762f1c7968eff25de47ac4f087c71e024fac60395bf1faa299484c91d521524514a358a77281a42d4a329455254e517c85b8b1d2b3a2d3470b8eeaa86f301ca1b8c689c2f1f5470b90431c8e55bc6349254a8d71f7cadf95af0e8a332466190431dd550de3e389e1281a42d4a329455254e517c85b8b1d2b3a50dca358b4d23fa3fb483d8e469fc71f7c6af8d531c7e479c14c8fe30a363c8476a87c70f963cb480b4fe3a3ce00d414c87df01523f8c63d92970f9641b4af05297a3ce0a6401a938f0151468e5dc8bbb2a66468c3499017252e14ac93b55e1a3ce0a6405495af0e8643a43e585952bc2381404f930a9c9b1f7cad787470f960ad45a991391c06284c94f902f21b22784726943914da29d476291e7127a37c47228fe7141250745348f03213242a4a4e9465254e51ec8469041206a280ca318a65216a42b4a2f959d169a429458e908b213a40fc8a290b70fae212477185210b2a354ca818c37184a38fca4a90bb178e43a43bb8fff20224ad4684927d238a559c8538fed153a38dc7f890ecab7b29d43e589e10fbe44e461b8cc9184a1f849008751236a56f271fd0e91c7e1b6c9b78e3f0db2531c3ef8d5322523e8496790e90faa2f1c6688cf71b9245ca71fccc9184a43a4ad78e0323ce24f43a187411c7e30dc89c8d53225239a49bc92cf0a2e14744f08a13229a4a7c2ca859b0b324df481787cb14ee1f8480285750af2436494d91d10792453c7268df128fa50347a2946328ca299485a945528be4b2c80f832b0286056c77193a6a5972a744f0929f205e4364726943914da3b1484090a9254e56745a6908b1e2640fc8a291d128f6274c77f8bc70faa2c9ca1b92cb25fa3ce4846902120822c5c81a8b2d214e42ca8a6ce3f1aa644a47d092cf2b5e1d046648bc721d21d1c3e68cd119ee37248b987d5198655bc32c87cb0fc245341e48fc306fa39cc9c7832f236545ce3e681dd1aa64de47d095af0e8e00d480f87cb22e65784771884919124abca974cf7953e1f345098e3f1aa64de489c95af0e8230dc3a2874319923094701874723ce24f467b902f21b2556480f87cb14ea52343f0900505660ad477f8fc3229e402c3eb8b53065e37c48f74cd199a23352aacce3f2ab239643e35559ab5e38fc3e681dd1aa64de4734851d0a2e1d043a380df00565564a92948d0fc221247e1832f28d23bf2a92c0df0f9a38fc0ee952523ce00ac59387d52b5e1d1467b91fd153e284c4f091390e8230dc6648c251c061d1c49e91ad0f9656a494d91d12932362c7738db1279246e4675812b00963fc45a98f8101ea3f0c69092f3230a48048109404a86f27848e89437287229b48458ec5213a40fc8a2959d2596526aa63c7412b5d43a687488491c7d56bead78d53298e212489254c7ab5e531c8d587e11abe1f648be9033178e37442da91e7127a16843e5929b22a2436489c8a5d211629dc2cd8a9f1e2640fc3e691fd1f4230946a991ad1e4a278479391d11c9a565cac494cd0a8a) (ReplayFast.packedGroup 4 0x9b98e3f19924dcc75f95ae999305bc6644e3f83c6332275fc3d7199156bead78ebe99931f3cad7c7d92b5e1d046648c251c7e525485d8bc72b5e380c845874723ce24f43ef8c3722721d0c3a2929f0f9a2a7c8fe81dd1abe1f2c53a91d91e264364771884905660ad481f92a5201652cc64787d716a653345038df114da39147f38ec5281e280c8408a6921523c0c8a28f0f28ca4a9c85b8d5313c24fe4aba85170b6a284ca409463240229947e190b5065e42bca5191ef28be51ec9ca947f200a4f8c3a891c5236a14eca5753f9ab5e1d1c9fc90569aa7357c3e587df1aa656bc3a3851b27f24e2a6afc7df1abe38fc8f593f11e4200ac3e353f1a3d600ac3e380350faa4fc401b95a90fbe4a7c3e681dd2b5e1d1466490e91dc6212415a8f450fae557c9a551ebab5256bc3ef8d5f0e8a332471f90e923ce47ac3e392a110920abc15a938f1e8a1f5c0549589053a0a6476787770faa370c3178d5d1b6147ae3ef91e7055e47aa94fd29f205e43643ef8d5f1dde284cad787450e86354c89c8c37199230945e38e0321161d1c8f3893d1fc61f5436c929b0f9629d42ca8521254a330c77182b3055e0ad49c594392086402ca5987d713c229b46f8927d180e3b147228fe70f8e4274504941d005640fc5348f03213242a48a2949d1c02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10200000100000000112000000000000000010002200000000100220102000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10200000100000000112000000000000000010002200000000100220102000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10200000100000000112000000000000000010002200000000100220102000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 32, 41, 45, 56, 93, 97, 112, 181, 184, 188, 224, 249, 256] 0x10200000100000000112000000000000000010002200000000100220102000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 46 ≠ false
    have hv : Q7.OrbitH7.ext p d 46 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
