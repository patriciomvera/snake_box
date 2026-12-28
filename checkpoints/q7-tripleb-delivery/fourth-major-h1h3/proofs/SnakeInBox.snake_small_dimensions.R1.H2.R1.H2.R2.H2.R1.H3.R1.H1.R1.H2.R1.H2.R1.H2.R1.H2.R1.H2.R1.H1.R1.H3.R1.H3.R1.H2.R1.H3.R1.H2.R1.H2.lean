import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b22e44c889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1a631461883)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4c821) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa34c62855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14f86e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x10ea1b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d479875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x72064)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c698c7)) (.fork (leaf 0x16224446889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x152874)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1b435863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd619431843) (leaf 0x15222414809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb574)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18bf102ae)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459893) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xf21d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca592)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17a2844e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2c45782f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x16625449883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x17a2d459895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f55e8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e22c457891) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1887092ac)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b435865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1706d929e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1161a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0x12a824))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x108139) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc60881)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x153876)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf61b43582b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1626bd578)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2b5)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c71867)) (.fork (leaf 0x10e1a1) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1111e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14e8ec)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61cc29833) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5602c)) (.fork (leaf 0x17a2e45a895) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x181efc2a8)) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15687c)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108153) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16f6d729e)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xd219c32849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0x13224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7506a)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x107131) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x63e)) (leaf 0x1ca33462845)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a6ed2a4)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d432835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(finish h)⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18ff1862e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227448821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x13623c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x10e195) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc53897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1696cb594)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x16a2cc4a835) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1548f8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c457831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc39867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1b432845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15787e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844e899) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1508f0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2944a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae33c648c7)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1111b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17def42a6)) (leaf 0x10d1bf)) (.fork (leaf 0xf61bc35863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1121ed)) (.fork (leaf 0x1722a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15629451883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1be2844f81f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b826))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16c6d129c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61cc31853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x109159) (leaf 0x6a054)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822c456891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1722844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x1f22e45b839)) (.fork (leaf 0xda1a432825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x185703604)) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43582d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f891) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103153) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622b448831) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14f8ee)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433865) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0x112a23) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x1722d44a835) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2bf)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc59833) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1528f4)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c71863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc56891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21d432855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3946686d)) (.fork (leaf 0x15229c52889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd619431823) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(start h 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18c7112ae)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x13623445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc59897) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1696cb29a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438841) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc558a7) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a625449883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x154878)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a839) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda19422825) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x188f0a2ac)) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x150870)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10615f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2d452895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d8ea)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f460881)) (.fork (leaf 0x10d1b3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1538f6)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xda1ac2582b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1622a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c828))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3983b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x14e29451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x18620c21803)) (.fork (leaf 0x16e29c4b837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16bed029c)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5702e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x11518d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd219431845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1568fc)) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c48821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16fed829e)) (leaf 0x10e1bd)) (.fork (leaf 0xd219c32829) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c54869)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc1f82f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a228448889) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17aeee2a4)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc56831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d42a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd296)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2b3)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1518f2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d439855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4b837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14e86c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a29451825) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1816fb2a8)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1822844f89d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc39837) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x10a177) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4780f) (leaf 0x12781e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x168eca29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e6f52a6)) (leaf 0x2023045f8bd)) (.fork (leaf 0xde1ac3184b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c457831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc5a899) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x164ec2298)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x16629451883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14224446889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1121fb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16ced229c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31833) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2644a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x6b056)) (.fork (leaf 0x1722d452835) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e2444788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456831) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbfc6f943fb85fe37c21fcc2ff1bdd0c461888de887a70c446f343d1862237921e7c3111bc50f2e1888de0863f0c7c6e343c9863e37121dac31f1b850ec618f8dc0875b0c7c6df43ab801636da1cdc32b1abd0e661958d5c872f0cac6ad4393865635621c3c3291aa10e1618c8d3a87070c6469c4323864634a21c0c3231a4d0c961928d1a865f0c9468c430f9a160cbc1878cfc86d70cbc67c4369975e1b1a1b1cbaf0ba50d865d7857883072ec40c14169975a05a2052cbb1014902665d6809880932eb4024435b93f232844fe43599692173c3e8435797862da445d8aa286ab25bc51589f686a71d6c630875886a31b4c3ac434f8ebe1aec38c434d8d061a145e9434b9782227455a8a888687227455a88d2823304645db433b9db6000476e43378fd61fb43f787f1054e253c4a98bd2866b0c5436e87de8667022403f432d97721c6462b8716864f34c469980978ba2025c5de43218bd62efa18fcdbb056e36f2188cddd1bbe1b7a184cdc9181a372a181cdf91bf606b60d68bb90dfd0bfe6f582bb1bd9041e6d38da51af230146bd40f79b1e03dc6c8400b801636846c78d9105fa002c194832b1b42041c6a78d5f1ae2002c19583191b42041c6d18d871b1235e46bd8d6d1aba0ccc6a542fd9ac6300c6b241079b22363c6a08bf91a85002e19a8107065635841948d53064e34fc1918d2f06060bfc1848311063e0bf400590a3214232fa005c00b19990bf617e8cda863f0c7c6724311862233ca184c3091a050bfe17f8d1286070c84690410786560ca418c8323064a35d46bb8d631aca357c6a78d511a82350c69d8d291a36041c187830319f633f467b8ceb022e33a2083cd0b1a0a341c083832c866b0cac19483191b1636346bc8d7b066235c46af8d51066734e46988bf31a650cc66bd8d791ac62ffc6b2432f865e339c1578ce8865f0c0c675432d8cbe2eda195cd550572355a194c319064e34f218cc32906560c6418783031a1a343c6838cfb19fa33dc675810b19d10cae1928d1c86530c8c6954327864e0c941908d1e864f0c8c69643259a2a000c68b43239a460ac4692432185fe0c6468842ff86120bfc680430986220c246784311863e0c44671431f863e0c84850909f19790c860058cca863f0bf466c431985fe0c3c67f42ff86120bfc677430986220c24670431186220c6484f909d19750c660058cc886230bf466b430f85fe0c0c67642ff86120bfc66f430986120c3c84e909b19710c3e0058cc686130bf466a430385fe337418183092132425c65a43098016330a181c2fd19a10bfe17f83032136426465b43038016331217fccd305fb2ec4667400b975a3302004c00918aa002a164c00918a6002a162c00918a2002a161c009189e002a15ec0091886002a003c009186e002a002c00517c6001a15dc00517c2001a15cc00517be001a001c00517ba001a000c00117b6000a15bc00117b2000a158c00117ae000a157c00117aa000a153cbb3175e2f3a150cbb1175a2f3214ecbaf17662f2a14dcbad17622f2213fc00b1756002213ec00b17520022136cb850015096e5c1800a84b32df400542579606002a129ca4d0015093e525800a849b2344003422f919e001a112c8cd000d088e4658006843323240034217918e001a10ac8c5000d084e461800684232304003420f917e001a106c88b000508264448002840b220c00141ff9102000a0fec87f000507ee43c800a83f321dc00541f78dea001a0fac6f3000d07ce378800683e31bbc00341ef8dda001a0f6c6eb000d079e374800683cb1b9c00341e18dca001a0efc6e3000d075e353800283ab1a9400141d38d42000a0e8c69f0005073e34e8002839b1a6c00141b98c02001a0dac5ff000d06c62fe8006833f17ec003419d8bf2001a0cdc5f7000d06662fa8006832f17cc00341958be2001a0c9c5ef000d06462db8002831f16d4001418d8b66000a0c5c5b1000506262d78002830b16b400141818b52001a0bfc5a7000d05d62d2800682e7168c00341718b42001a0b5c59f000d05462ce8006829f166c003414d8b32001a0a5c597000d05262ad8002828f155c001412b8aaa000a08bc5530005042e2a880028213001c2a78004820b001c2a680048207001c2a580048203001c2a4800481ff001c2a3800481fb001c2a2800481f7000c29f800081eb000c29e800081c7000c29d800081bf000c29c80008187000c29b80008183000c29a8000817f14bc00440bd8a56002205dc513001102e62888008816f0f4c00440b587a20022059c3cf001102be1ac8004815b0d5400240ab86a60012053c34d000901f61a5800480f70cdc00040798666000203bc331000101d6195800080e70ca4000407186420022037c31f001101b60cd800480d706640024069832e0012033c195000901960c9800480c7052400040618186001202fc0bf0009016e05e800480af02ec002405381720012027c0b7000901360598004807301ec000403780ea000201ac06b000900ce03480048063019c002402f80c20012016c037000100ae0198000805300c40004027805e0002012c02d0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x262086c03f007a0104014802b004e2edc086863b178a1a7628f8bb514261a7411a82d28d3b2ee42da8bb5106a1bec2d3871503da2ed441a869a8b2f165c11288fc8d37185c46b864d1202066c2554693977e16f40c682a7115a26f2348c78f0d5918ee5db810d178a00fc5dc803d008200a4013851f0b1e08d416945d389fe155a2d2cb750c75061e2568186874f0e9461c83a68aa70b147558ea71d7a3aec7658ec91db23b5c19d842d1dee3bd47828f031e263c447908ea31e3e3ccc75c8f2f1d3e3d1c7638f431d6a3d7476a8f591d8a10ac7ba8ed31de63e242118f011f3e3bbc7878fb31dfe3c747e18f0d1e563f4478d8f3f1fba3c9c7aa8fe91e763dc47fa8f511f0a40147b68f9b202e3e047d790271f2e3efc8198fab1f9e40fc7dd8fdb20923f347f390531fb23fcc7f290011fe2404c7fe9023201e40bc80f903d205a411c81d9051208a417c827906720b6154a2cbc19f0b2d168e5df8bc30b4a22ec5b485a30ba51a363b0876517a519e616186788d17406c224901c8cf31204220848f095d19de58084728cc724bc630892c8cc322ec4da465b91fe327447e465393ae2f4a162d073058a41d231cc7530e161d4200cc03d176a025c00c8bb7064218e432988650cb5197636e8aa28cb72edc51a86010b19194e0138025005200f40208031007e2ee40528653176902960528bb48c7318e428f8bc48c0318045db45f9977e17ac5b685f88cb3077c0f087108caf1b5c2f54653978a193e2918a130c8b235c2e045ff976e16342ff463f8f4e1e9414e463d96d618ee36e87dc8bd725dc2f5463980322edc190803d176a025c01f8bb9008200a40138a451426163c305809910860b5c43286650b1918ce49b8add1201181e5df896f0a5e2db429987e303ca0a9a300c66518de199a2ffcbb710ae182433242598ba21f7412c8b6717a517f63d0879f0539154e83790650aa517ee81b8ae92071026604c8bb48bf31f744da87a10f3e22cc14e45f7976a20d4304864a803300645e245f58c22192a2f9c1d1039a1f9a00cc0190a3d17c622485988ba7174c5df45ef91ae153a00cc0190a9200f45da8097007e2ee40208003005200ac01382af0b6a284c2c788d70b7223fc32586490c221b5c368829d0b3e07fc0fe85ed977e28ac4de453b84820b4a052ca13014a20d429d45eb92ea0a722e9c6d916d222ec14e8975136915e648085790b4d17463f38c8d0fbd17063058a3513f516e642185b7846a0b522dacae115d22f041ef84748b6706c40f782a68b631d44641875284a32ed432485a7036207bc25582508b4324d449b8bd284a30a9c44d88fc8153235444980a911fd08365e18b6b15f21f743d0879f096a0a7445a8aa281532ba4446845308e902965da82d70232026e42180998c9631bc32440198b6216842a4803d176a025c01f8bb90082006c0148027001a2efc05280a90032026c04c8bf5041a16c45df85a1007a2ed41288523142628ac2da4251977e2db42a48029004e0abc12888610a5e1e843cf829d12ea28ac2d9420d8a3e08d412882d510c20c344218a130c9619243088a2b177e00fc5dc8003055e08341f584cb098a2de41bf87df0a6616cc0d882a7053a1d7c37c8352841b2efc1578bc316ea22ec57c89b5154625cc10645b5977e25bc46b8a008b672efc45989b484a30b4c12882d68b63147c5fb85a10052009c11382d28b5f210c29245ad836a0a9a2d4cbb90b4e1acc35d829d054e236c44788fe8b4f2ee43898c830e2116965df8bc315f222ec5b485550b4725dc4da45a1807a010401f8bb9176a025c2c7459f836a12ac153821911f916765ad8b6517a5166e45989248b33106c61c841c8a732ba429c8c4908e9155e11685568b2f08641534595849a0a9a2c9c927193a24922c7cbb5106a14ea2bcc1ef095514e65708ae90a722f022aec8a116862a122adcc790ab111a62348bbc8ab31ad414e88d5112a23fa2abc4db099515565e184b506ad154e83c906d210241dc845907f21264224848844a8aa325f43d086110b75153e4b78a2b140115363ce8b6b0fb9152e4bd829c82cf059c3628bc08a9317b45df4547861a0b722a2c79d0a5d14fe46a853d912623fa29dcbb51426185c325453987ae11e229bc2a7095622b449640679782105c20f8067088a0a8229acbb90ade1d8c38d4533936a084c4dd452f96da1f72296c2b70f2a1acc356417d82fa10ca295c2e9046a0b62293c6d90ea1149611382dc8a332efc45b89b48a270b7461982d68a2326f464d89ba8a1b2efc5b4895d1369142e37c84628a0f2e2c59f8ae7174513e60048b8f15ea2d8c5d344eb900a12aa273c839107e2f4a26ec929193224b225ccbb501260ba407544b594be298414e44ab927224cc15344a78a3e091c0df82d2841b083414e8a6514c229545e084d9098912962b789391205128e3278bb4893f0fac27f84c28927288c5168bd288cf2714233446f941628145e9446d97862d7c4588abf154911a6228899908cf272415344658ca62ed2231c6d914c21ab2230c75b18fe1d5222dc4ff0a021f8a22cc0ef08af048409182a088ab2d5c5a484ca88a70f9452e8bc088a32ef44ca82191331113e1be837b05351136251847c88974254852433b86763b9a216c33b1dc910ae19d8ee288470cec770440d86763b7a17fc2ff1bed101617f8df487fb)) (q (ReplayFast.packedGroup 6 0x28f405f875f0d521f9441d884103de1fec38b86e10df20a7446a874915e62bfc5e985a1143224023a4c8d50a721d4c3a48915142624023a4c8d5125e1a842d0474590ba178c3d0863c8e7318444be89fe8dff2ee43af86f90d5e1c5a2fcc4b511762be455745ed97721a7c0fb883510861f943d182d48a8b2db4368802900560abc5e184b50a8a17f445b85ed15462adc2ca454597862db436882af001e1f940f781f70a1615122cacafd08e62f022a2c5ed116e0a72229cb6d0da22ee43ee87df0a8a1e843d185fd03de07dc16a88430b4e14e45e188b70bd90dce1858373055e000c378885d177e17a42fc43738616006401f8bb90062000c014802b004a009c1578bb7023e21841b98ae90a722f1423a84771786114c57e86dd16d62aac5518215054e2efc2f086ff0a5d0dce1858bbf005200c40138025007a2ed40208019055e00ac0018bb7023e21845e28a3d0b2a17e42f082a7095622b41b988d70cc51bfe45b85fc8b7b16f42a8419d976a06c40ce86488caf284c37f45539dd23de42a9437386e6284c35545f9977e1ce432b85f88b2b2efc10685e70b291d0e5e18b6b096a1cf65538c9915551a8e3518bb88e732efc5b68533137626d415388b3037217f43f146e1976e0c3408f46a99772196435187e48c871ad43564473978a11cc62384768c6f2f1424b86a88c1311cc5e245ed97862da425a8aa68b73064c0cd866a8b5f412c161904c8617009c014803d176a00fc5dc8741003200c4020802b004a0abc2d78bb9176a000c2e886f106162ee45da85b90a721ce22dccbb90df607b42c686f110ae18243998739178a2efc39e8b0114261aaa185c30b0a72168a185c5a717722f14378858d0b4616e43af86590d7a2f041eb86e50cee0c1418587528b731bc42d18bc50b1a1b842dc8b010d5618dc32186e5060e0c2c33445b98de2168c5df8bc50b1a17b46248a130d5516be01f8bb9007a2ed401480270b721d0c421869b0b5d1d0e0138025006200642e8803d176a010450980988e8320d4421869b0b5d1c2e509870a8dc3064c37081130dc91cf62c686f110ae182439982a7115a12ac46b89308e731bc42d147338326066c338469b985e0b522f6c2a7115a164c1b984728b472efc2d185e50b2917465db8307023d16e601f8bb9007a01042c745398a722f122d9c195054d16565df8bc30b462be445d8b69096a155455686d90da617ac4df8579833216521bfc37f0a03235c4ff4259a03640745628ac7054d092e08f8bb6839b20d42dc410d854e226c4ce409b977e28bc2884019813600fc0148027007a010400c8bb9000600ac157810d013600fc5dc8041007a00a401580270b6613ca086c4f30a922ed45098bb90cb6029437288610b6a2ef446b8501176a284c46b8901126a2ee431980a50dca21842a4810d1076210c42082d5046e096436884ab033a1a6c3f1410d8a922ed405286e510c22ee4509865b0b4e04341258bbd11ae24042bc85d1039a1b442cb84ab0b7a0a744bd81fd0bd914062dc85a70af208d426f87391786140436b86d10b2e1ccc2de829d03fe07f42f645018fce1f7c0c585010ab2132c1ec8bc08e731b743ef8b75177d1a6e5ae8b670b4116d632d8bb90b96171429f889b04960a9c14e875f0df21c5a2bcc19d0af1092e32d85cb049516ce0528549176a1b945fb8bb70b1a16a418586008b5328ec5df424b8b8a14fc44d829d0d5e0a9a086ca130b9216a2052cbb514262ee441a86fb03da1a6a04dc02b005200fc5dc809b178a16d204dc03f0052009c01e8bb50e722ee42dc8027004a00a401e8041006200fc5dc810d014a15245da8a130e72026c00182af0496009c0128029007a0104018803f1772043405285a7176a284c32485490cb61ce404d886100060abc00688d70aa2240449985b30ba21b5c368829d0b3e07fc0fe85ec8497092c5e244f38b6a2f12106cbc30dba083213dcf731f11094683084f320c5092e5da864b0c222184324865b04961b5c368829d0b3e07fc0fe85ec84972ee42d38bb50c9618442ac8bc107be09445de84d90c92235c48089330b661f9c3ef8bbf04962de4265409b976a2fdc13d8bb701360b5239dcfdf057a3f82379d06d0de51ce601e8041007e163c5dc42518b4e094429f829d0dae07443f3473594762efa399c4ab11ae2402393cc4109951c361ef84c48e17182c46b89ff195a170237fc617172a235c4fd46f58dc61ba419042c5858a41e2379c2c520ed0e9e1d38bbc82232acc5588bd2821b2f1408686f1022200f43278bb48de329045df46ef8c161932376c6f90db214b2350cb8f174d17fe1ec85d28223043401e8029004e0442190caa9178504465da8321022217fc35088690dc91b36366866a8dd7180436286e68dd3088c11788fc8dcf2ee439087350e2916a62e185a8839b059c0e686b50ba22f04113827109de0992372c2d718560b4a371c20f042223f2370c85d0d411b3662e866c8d4f0d0435346c796d61b5455146c58c6a190433546ab8cb60a9c44e8bc10d530f5c23946a7914a2f020f6cbb90e2a07b4389469f8d3e2ee2352cbc3154a32cc5544597833e165a351c1f303de1c422cbc597054d196632c8bb88bf32efc2fc879f0a5d19865b486608d4329142c686008bef17dc5da46058c0a16ea34fc1f503e21c4231dc6bd054d17de50985f70b72) (ReplayFast.packedGroup 6 0x26d2244c2950541114e04980e6870b406c55c901c86ff27fc63a8a0086c709945f78268868313c41a08a7d08310c2e2448bc482bf057c2cc4299978a11ec61e847484ff2e544be862913ed094e5de83b709c60d041cf42518f021df45e9420992fa152a00cc0190a3e2f120e9c79b0f32073646d829c816725ec059419d841202ce46d89f8814b18444be89f880831fec3fa8bd2807f12ac153888f120900f65188bbe805325bc5df402593b62754153401d8ffe2f4a00cc03f177200f45da80310082000c014802b004a009c1578019003a00d405284f3039a17dc5da85a714262ee439a85b501662ef435e84df046a2f043058bc507be0dfc26240b593722efa059cbb514260e12052c027004a00c400c801d006a00ac01e8bb5142600fc5dc8041000600a4157800d10ba029429c858d178a196c059867707ae2f0444e8895146a182c0e982a70dfe1af414e85a70bc609440ce40b380820094015801d014a009c01e8bb5142600a401f8bb90a72196c5e28031003200d42c6885d055e0034059875f0da21bfc3a9849908e62f0435e88950b4e0a742f180b5033902ce01380250062006400e8035005602942c68029007e2ee429c885d007a2ed45098041000602cc1298635146a235c39981d084a700a401e8bb5007e2ee401380250056000c020801d0062006401a80a50a7202cc5098bc5055e00340ce82530cb6163442e8499092e18e436b829d11aa07f451a892484a71aac339860b0ca10946320867083a72ed433987330ca107462558900833b178c2a840b3976a284c0598098814b2f0c57c82af1786029401380250062006400e80350e8a12d436e8b6b10ba00fc5dc8003001e2a8c5558215041a22d42ee829d0bfa0a9c357850a832338dc726411f9d0a0a6474340a5807a010401380250062006400e803500562ed45098029007e2ee43a080990b1a047c29c85a7014a1b941828869070a1d7c32c86bd0ea62f045808472823f009c01280310032007401a8003055e16a42d140b5906a210c16b830d10ca02d208ec5dd0fc5044e5e186db0e8502d632086350d8a317c33740b38b2e2efc4b785e916da28ec4dd40a9937e31ac4dc4035823a2eda00ec019007e2ee401e8bb5006200d40198041000600a40158025004e0abc00e84f3142607342d380a90dfe196435181ed0d761afc35e86fb17821b945e284db046a0f7c2658bbf16f202cc2fb885d012e099413985e90fbd02ce5df8b79046a1a8c32c8103176a2edc2e883150d521f7c0c8829d0f521eac3d685410a86175434c8b9f0166025c29f8362816708245da86491462236c500890104a61a5c13e827f173502a62cf80a9177213cc5da8a130bee165c42e86f1039a169c5df85e9061607440e980b3177217dc089869d178902ce37587e70fba06745bc82a70dc626f40c6829d0d6a2f0426d83d912e61332054c59f17722ed40e68a13176e047c5dc84f30b4e09441858bb909e6165c5df85a7176a02a451e85b50b662ef432d8097017e0a742ac86b30d6e2f045e283d90cf213641a08419082e110c242845317a202cc05a839e84a313cc5da864904a2192c43085eb033a06542f98611053917ae27984ab11ae24020e9c1d117861b745ba87dd032606140e982a68b670614349445380de01c4130430b8b2e2efc32d8a3d111e0c2c0c982a684a32efc32d8251147a114a2cfcbb909e62ed40e68a13070a17422cacbc507d6125c3044593933a2ef20e9c29d17861b6435a81d30b2a1bd22abcafd08e507460c581d10539154e1ef85568a8b082446d89fe89cb22ec57c859288a7223c2d9830a870f2f141f584990c110e165da88d70c1624043268673095508260ff820911fd0dce4df8c6d13790c2e5df88b303fe26f2054cbbf17862dd451e865b117602a412889b70bc2179c153829d0dd2227436d8aa517822bec2394251976a165c2cf864881532efc44781ff054e17844da401d86e60c2c01e8bb5007e0104014802b004e0abc5df801d10ba17a4229401d855e0c2c5df8027005600a4020803f007a2ed41b98031004a00645db811f10c2114c2f38bb90a8a14e437f829d116616bc39d82af06160dcc3688bbf16da009c0158029008200fc01e8bb50062009400c8bb7023e218422985e71772151429c85ed0bf2402c51e8fd5178a407473880331c62381c6fc8da507560c7c6b18d05061e0c941918385070e0e6c6b88d791b0e0c9c69b8d4d073235b46c18d9f1b660f246ed831105fe381470c8cf706d6342419783811a6a35241cb8d691afe366c6d783b51bb20f4c2028e031c2a38bc7218d411a8a0e4c6b38d7d1b2e36ac1d88dd507a20ff47008e111c5a38fc72d8d911b2636a41d68dd1079e0fec6ff8e0d1c5238ec72b8e6f1d023b0405f908d20d63e343af907b0bf63c8c01a8f4b003e3c1c00e8f1500223bec3a4879d0f3e1e343d187d30bfa3a6c2f58e5d1c8e0b5474386f70dc20c047348e5110860bac74b86bf0d7a38747668e7d1cca3ac48428bc11ff2388c7498e7907ae19e412886371c6e40ac7478feb0cee3cdc72690431cc239d474584e5016602d47db8fc71f46284c32d80a9112e154a272cbc107ae2f4422184e50832225c509865a8e930abc18583730da22efc5b68027005600a4020803f007a2ed4018802500322edc08f886108a6179c5dc85450a72))) (q (q (ReplayFast.packedGroup 6 0x2232362c1ab06611a863af86c480ff0ac4043807e8bdb0ac406380a100fd17ae149815d0bda17aa321c2b70c85057e5e0844702bd181615886048aa30ac42a8400980121a821a7c34f17710cd6183833486370c5418d46e985d214921a1c0050685118e15b84628a170adc2854325844608bc19286e88c9b2ed43268c6508c9221e4fc8c731401221616a8c1d05b121f62668c33098d16e62dc8bb68a6714cc5df45998b322f02376ca610dd9031615c80c4886710cc5e14007800e21f238dc71b17710e861d08bbc9107000444642c385862c22440ca87178121fe5528bc290f72ab45e14879954e2f0a43bc00511a521d65518bc290e72aac5e14529859214a2075c0eb1769192e3258bb48c9319245da48718c9a2ed2301c2b90c0521be4cd8bbc90db26f45df486b936e2efa434c9bf177d21964cb8bbc89f328cc27c41838dbe060a051c5491762028a19cc0010671218e4cc8bbc8b57000c2d54861857a293a20bc4171781213e15b8152873f0e7c5de43a387462ef21d2c3a517790ea61d48bbc87ab0af41ea46f785761bda423c2b100fd03960728bb481df03bc5da40e781ce2ed2074c0e9176903b60768bb480770abc01d441f883e2f0220ac4151781106e20d8bc0883310645e0441d883a2f0221ac435178510f621e8bc2887710ec5e1443988722f0a257c2c3095d07ae0f58bb883d307a45dc447b88f62f1223ac475178911e623c8bc488ef11dc5e246ad856e1ab223ec47d178921165448bc0902f2a2c5e047178e2e2ee2388c71117711c6638c8bb88e271c4c5dc4815951a2f02405c2c91745201e4dd8bbe8f9326d45df466f80122e9a336ca831781045608a8bb68cd719ac5db45118a222efa2ddc2b10b7519a63378bb68ccb19945db46678cda2eda2bbc667176d0ed63348bb6872f2ee43b28add0e2d0c9664f8902808f011c2bb8bb8819b0ed40668daf1b62369c6d28107072e03346d781071b4a369c6d8867b176e36446ca8d7f064a358c06c8d64872f2ed40948bb71b1e36546bf832505fb358c3138d64819b1f241cb8d911b1e0bf41cb8d8f100e1f2406683251b02359c1c986f5064e0e04197878106d633d45f38cf6900f0e5c6c787c9176a35ec6bf80cd06490bf66bc8d7f05fa0c92066cd63019a35923ffc2270ff30c1c16f47db9f4600947d241e383c62ee23ecca0d0c2e0d6a3e9c35d06be0a6a286cbbf117614323e8c9f7193e27f23e7ce310ece38ca2aec55d178114c61f1829a8a3b002428e85308237046c5db455f855e23642c5855e86a31d7c1a847cd93be278c5e947818f0234221cbc3971b311d0e3a190668f971d0c83247c9872e366a193c3271a691bd637a8d448f8f2ef44508a1f13291f161338c0f04d51f06450899c8f7b058403682688f6b3a143f98e868f672f14243849b07ae11ea3d7cfa313963e923d6ce850ff23a1a3d5c8e313f11ea63b9821f054e001415047a39d820c5475f47859d263a1461a8e868ea33d2c49d8f4c8d6f2ed40738bfb01c9126e57d849b178518be49684dd087222f45df443789561adc15343ab938e270c5e9439983560b9c16d43838bd214ba1bcc56911fd0c5618a8865176d0cc617682d486570bb416a83298492091c14d431f8bd2199218cc6dd0ea10c460d582d486130ecc4e58bbc85ff10dc5e14167855e157a0b2c16502ce2ee207bc6d50fda1f82079c96512c20a7206dcf4b06f23d32005c3090f0a0bfc18883231bb60c7c1cc838300160c64194832b1b6e36946dc8d63066203cc6b28d631b4e36946988d3301b618bc5da40f39a72354407b8d651ac6369c6d28d411a8603cc32a8bb681ef357c6a58d5d1ae6361c07b8d9c87070e0c6b683ab020e360a1ccc3ab020e0e646c38d9f001636e23c2c3031c090c2670d8e190f0a381c1848e088f0b0c8c6eb83d3080a0f261818e0286470f243c283971b3e0c8c1cc8d888f0b36d41cb8d991b1e36446d98da7180e36921cbc3231b0a360c1988325861e35a2191c30f070635ba187c3970f0a1e8c19183250f020c3a3d1c3271a6d1e1637a8d468f0334142c88d068eff3b340038ece8ebb3c1c0028f088e9b3c544718f16807b3f5401e8fd28e931d245e0903915c640da3a4d037061640e23a1d06309c241823a0d0850592421a1cdd08d0012423a1ccc3831ae60e6c37a83291a9d0e0e1cc8741064e0e0a3a0c6f51a950c9e6988327176a02546994735977e3be445e8efa8e67082414e88df13ed1c5636e88530fc91bd66a085491a851bc66d28da70d1f1a5434782a68a9b1b74429854c8dd72374509856711fd1b862b88a130cb51b1636987568d7f2f0410a820f15051ade44d89068d572404483856f041e0a9a354c7ef0fda12aa2e4c5c90fa11a4e3aa869303020a9a34ecbb7033206d433346998ca2201c2d0469793262ef2349c75103c21d52328c809101612aa320c85d0dae1d4231cc8570cc918d638a8bb88bf72edc33485410bf319d415345f7917626fa2f9c651176917b65fa82688bd70a4c0ae826a8bab08ac03f45d19782121c1f084168b671064222c445088e0a822d4c0cf01a20a6a2d1c3f707ea0a6a2cfc48309162f422acc94d12ae0a9a2a5cbbd114228244b18b430a7d150e5de8999192a266a2a0cbb70cd20654332453f932a2ef229cc4d907be133a278ca851781138e5df89bf0af2) (ReplayFast.packedGroup 6 0x2a96000832895472efc23382a7115a21a254bcbb70bd216343324a95976a15b44808a4702fe318c2f94a9189e207c440a4a8d85a6306416c4a8b8ade24040c086348ac7158c0b34a898da21fb43f24a8783ee079c3f24a8591fe05cc483410d977a11a423385cd02192a0e2b686750be52a0623382a7113621ba53dcbc5035629e65e28487053129d65db86730bbe19aa539c23514e3137c2624a67977a22845aa853e949f293c5e24a658ae22b8447f4a638bca16ea52ecbb5143a15c45da85cf107a192a52bcbc5036e1822527c1b709421822526c6dd0bd22dd43ee4a4b906a1fea524cbbd0b9a277a523c17f02e621c24eecbc1136e27723e3cbbd16aa1f1a522c82f143620a2521c49b09422492520c6c115aa19b251ec6d50fc9265e41787fb8df620a20a2c4ab0ff6265a0a1c14502862f4251ccaf9063128c62b3816694531c1c382829c944f069c14d4a2595e61d943aa473d8e7a2f0a50fc30505bd1a4e492892904221a4a50dc7030e020a7250cc1b50372001a50bc56902cd282e1ee83db053528160bc884e93c72ef42e38b5513bd2786380864293bf2ef44508506915f0a9c25588af125d27765e08815102e227436082a693ab205c11184f093a7281c50881109397294c52a829c937f225444149bd8bba1fbc4ddc7e719021f8a4dcc893111126de55a8ab7054d025e04b8bb4936b11d460f847c8a630f842984453976a0bcc22949b389be08ec26449af977a137c04583a0934f0914121829a840f0cf419c42038406081c15049a581260e824d1c30505da068416f49a18786287c5de499d98b22ed40238a151412039c4cdc0931779266652c8a5b0539265e2d087f50955265652c89939166220a283cbbd141214fa164ca11059220fc2834991976a03bc5f880e8931f3fec80848ed9ff64032211cfef1f96108a465cfa71f7123267be8f98918f3df47c948c59ea23d9a1c0c3811e75230e7938f3a8eff3c9c7a0474d8efe1d32460ce8b1d3d22fe7458ea4914f176473a48a59cc239d23d4ce611cf50fe61fc8e4c86070c0c71447a39c1a38a23c0c3031c451d767068e228e931d244658fa88e931cd44648f948e6b1cd44638f7e8e6b10344628f68881b0f3c3d18f52879f0e043ae8f3c87031cd41c083cf081a3bc239ac7351e510e063a1838111863ada3a1c74111823a823a0c691117e3a32348c5d9114e39da2ecc5d9114a398a2ecc3f90f02393a1fcc3cb07f238e21e5c30307963892199c2b10026113c1994303875a0c0c70745bd8eda086c3d4457b8e0a295415b86d90d721a42089c0e30186044a256c2b10bb216f21e6ca470af50ef61e683bc81630f34058416d895a05b2025c4ad00950c3e18788ec865f0c3c6ca832f0e9236b21d6c30f075a1d046cb45af8b5e1d0a466c8cd0e8523462d788d0931323344684981a03240a24bfd017205125e680c902692ef405c813495f9fea401a4abcff5200925567e1842c92a33e847da494f9f3e3ed24a6cfa11f6525167cf8fb292873dcc7c5493f9e8e3d7249ecf491eb9249e7a48f5e92430ff4799433b9d560cea48ecead067524667418e96922f3a0474b49139d063a62488ce591cd9243e72d8e6e8017002c722490b8016390a476cd9507590c3e476830f1ad523b66b38d80873741f41cd4405a0f60e6a1e9d07d21010f2683d9080819b0334716436b819a38aa005c0cd001638ba191c36b1c21033647683c9080a0f4c06683231bb123b61b58e1691a70dac709439ba0fe0e6a162d06f05891d0e82f874291a341743a147cba0b61f2a467d0590f9516be81a85ae919b40cc2d746f5a0621bd239dd02f0de915ce8168572885b3f44216442b9f9e10aa01ecfcd0e7600f47ec473b8e763f92465cf9111933dec463cf65118b3d3c3d1cf390ebb1cd479243fd9dee0ff21fdcef507f50f4677983d08e9b3bbc1e74735881a1d343ae8eed0e6a3bf23aec75d1e151d363a68f1886773af419d43b19d760ec21c9ceb907251dfe75a8380881b230c206877f1d661e8c761477f8efe3b42461ce9d11833a2445fce73114f397c452ce4b0f0338d41fcce2107970c0c70543ad9b560cba181c74906060fe41e58dcd1b520eb2181c3031bf91d266c987419ace35f2193ccf7064d112e67a83268737112c1cd874121150e6e1cd90928897112c3a4874121111d261cd90908b5f16bc8248749207d16be2d790528deb1bd4823874920791bd62d790508ae715cc8228749207515ce2d7904e885b10b401e8fdc885b1cec7f4442b885600f47ed442b8e763f9a211c423007a3f5a211c73b1fc50ff61fe84230e6a3c12211c75d1e250ff63a68f2087f70fec1fe87351e050ff63ae8f1087f71d3478f43d187a20fec39a8f0087f71d7478743d18e9a3c721e7c3cf07a21cd477f43d18eba3c321e7c74d1e350cee19d83cf0f463b2a1e7c77f1db10ec621683b10f463b221d8c77f1dad0e4e21583930f463b1a1c9c77f1da90e0621183810f463b121c0c77f1da50dae1b583fd019a374c1e8436b86063802197c32f07f60f3c1d88dce865f0c0c6ff432787261bd41938381065e0dac3c043f18ae6011c5da43e587e22f0c1f28a571781225e820849b2085223651e8bbe8b6b31942da450389fe140c2fb8bc28bab0ac405085d482a70adc0d9817702a5222e173816304d1222600088df116a)) (q (ReplayFast.packedGroup 6 0x2d741fd492196ba24821b5c57506d50c8e2ba832286070c9c2ba8302819b15d40664735864e2d742ba87351f250f3e2ba8b5d064e0f3a1c0c3270aea2d741c048a78aea0c9c45346918aea0c9c348440d864e15d45ae840d1ecd1e0619385750f011d0e2ba83270e8532de19385750e823a7a1fcc575064e0fe21e5c575064e0f2a1d6c575064e0eb2083c575064e041a2ecc575064e176473d491180162442487c00b121d262622589888b5f112c2d748d18896234237ac44b0de91cee225873a92bf225c4af4957912e255a215ca21085510b65108fc5085932d644b8ff09147225c7f946a791461a9c5de417b82f6213a374c3070dd132ce5e082a1088a0cfc20c403383c600cc0f44cab837e070414d447988f2308423e45fb976e04042c085fa97cb03b45f280ea994f22d45c34c9190ca32444314ca581560a82650cbb90e3631e431a4c9d978a12840dd86089933163457c8924992b3a141518e86991b2ef404984ef073d32262f080b4990f0ba44424c8396d61b743f2467b9b4e19ec6d24c8182ca1b0c1354c7b94a226dc40b4c73836e31a618282da832b2efc4e48195100d31968119025070a402c8074c63913e0a9a62fc83d0e25317680d8ad32039315e18380cb05b131561938575079606443e74c4988ea312423b4a039456280a629c093012a14fa5f7cbb501d22fbc0764bb197622efa5e7c4ef179d2f26225901517aa2604468873b058a233c3798c5496c71f7c64387dc9217235446c829c801715d44858b631c3a2d7c629800a96c70dac0054b5f8416381a44bcbc51fd60f947f645759b9205946e5444b912e2f12193c32717922ed42ba844a96bb2d745b18bbc94433f247e38b5f14422ed262ad0830735314e19180cc95032a045de4c518c3a178c2dd4c4f892e11fa623c6210b0e285a621c7cf1c11310624b8432987b2ee4021848702c6078a56ac1a9184d0146028801900752b4e56a8ad3054d29061df83c117a122ae5208bc0911f223c45588829877369c0948da48cff19fc4394c3997822274483822f0cd930de44a84f09867062408b829c985f2edc616c61d0c420a725c1ca091705016602c8c2684330864107886898572db45bc84cc985308941088868984f010c01d4c1f942a27fa55cc66b029a199210ac21515712aae5da86750ada2a0c63188708bbb17745554a8395062ed260ecbbd1146173c29f4c1998ca164a60bcbb70ce617743354c13893211fa608c905120e15d457181e28c0b178c3024c0d91762aba602c1b7061a1b92571cae31809301e5dc8ae10d86169a602c30b1781300e19e8bfe842f240410b88fe97ff0d1c19c4bfb844a084405a4bf9815e0ee4150417382fe05cc3244601976e17a43004bf78ebe1b4c3a9467f842a21d233ec67f0cfa2f4a5fac2ed03560b5a5f9cbc503562fb6243847497d31d7c368875a960712ac58182a680d701ac1504be78ebe1b441a94b4189562d025f1c4ab054e22744834b3f967e241a574c93915d10dde1bb82a097c313fc267434f97721d7c35d834f18b61c6a5efc48117a12c3e1828b0e97bb1d7c15341998f922c244348199054d2f6e5df8b6d17b317a43e44bd7a02a26045768bd5a04640943459009201d2f3e0498ba0979b066c0c985769797403c80f432f9d0a1ff4743430f89d214a208ec4ab0d520472083c30f020e0cba5e4c44b008e0c9a5e3cf2b1e7d1dee718877b1c652eee41e83589767406c56a901c806303ac01880e6841738c41058e328887110c5df443b977e119c05485111162177c15340a981522efa17fcbc305fe30ec21d4bb19392177c4034baf9ffa403a5d6c801054d2eae1e48404968f0c6436e8b46975338c43b98e32974f39747324ba58da21d640f987e697471b443f281f30eb12e860b18262973f136c2674b9d82462eda5cdce8510023a1a5c8c163083907963f181e50fb92e262c9819f0a7d2e1e4498882970b0c0418984409707228c542491f977e247c57983ab10d12e0611e823f053524ae1188233053524a64948c9712552dfe2c1892895d315bc5748ad096fb3de47c04b7b9c621db47194b679786402c34589772026408c5764b639dd21a9c7754b05960a2efa5afcfc713423f225aecee911463baa221c5e1100e06e43f14441888611025acc86903321f22172c2ef05ca2f425abc6af0d592d2e5b685e9070607943f14b47829e1d62598c7eb16612d06153843711362cfe62d8904967b16345db41418fda28f209dcda71b4a04ec0a082a096731ab414e4b37976e0c3408a4b318fe22f4a597cf9b1f5d2cb60c081510eb50206040884696573ebc7df4b298bce0a72593c30d161f06dc1694b0b892e11f21a4c34906712c265df88ad10d208944974b05960a119c403453b860e14ea583c4ab054e22b44974b05977e31b42f08aa29607227448141718e2605c438c4b0195c2129257ed01320452bee18482a095db262439d82c5119e0f243798404888311045e84aeb82a205fc2bb4ae58fde0a9a56cc6f90dfa0a7256bce651cf126d64da8bc48cef24e407e80ff0cc616144948bc5160219dc23e81ab17722ba43554ad1920232444814ac9978a126452b4abf91de198a55cc24d10d92ab62c684e48b5b2efc5db85e9100e14cc2d6866a95571fbc3f1499f8b9a267a554c7ef0bc21f8a54bcbb714762a5a553c0010539) (ReplayFast.packedGroup 6 0x1a6c16b4a3390be28cc5b8cb710cdd3676173892b05a9366e5b5878d02822b943f24d998b1a0c6250fc227143d365e18a83050fc536565df89750a31273e17485a905a9194e4e786529b272ee43af86bd0e3122f645e8bbe9b1b024c1314d8b913e26026c4cbbf08ce0a9c458886898c72254532431990ba0c6204bcbc1168626dc62380970d7a318a300cbb7147618026c3c96f145e27da6c2ce85053e3a1a276c4ed0a5130d6270826292330b5460082da922724644898e851d0e39f461a8e709b072f045a284f09a030ba44ce4ce390e2066c3254cb585d2329e11a82de92af090462b48a39146148c5e248a3972a0b52185c30b178110b621688a287a310b44ab439387260f421b5c36b1c7d257e0668e409147228c4af43fd9146400a01ec03d1f4e3ef21fdc3fb16ba0ff479a4c8f87f63cc2421c3fb1e5d00f601e8cb488573f04215460d81b218345db462796f22efa17cc0d90c4e2eda17ac2f517720be44218bb48c4b03643128bb698f7323c6804c1981ea3062623cc7b178126965de84ef134917ee37e8c46819303fc2fd4059819201624dcc8d5194d0f6e1ed8c02932b25d44ca496192c226e2199c00d06652ffe1ae8bfe843f25c410f455f8ad2157a502c45f19c50fbe1f78a04992332445de4ad581a22b5223cc4791789360629084e11622132240ec237035a207416947a391a61e8a2a8c5c50bce15426bfcbb5024212e26beca0d0c1627f208dc5231789027e5db809f023535de18a830716c535d65dc85710b4e2b845718bc10a620a626b9c3ed07de0a6a6b8c0d5108d35be51488289adb168c2624d6b8a3e131219cc5a3067135a645d8bc284c309840b18bb89acf185c6b0c8530f3a292a6afc3eb17850dce1b98bbe8c3306ac5dc40d393fe0dfc16b861901a62ed25ffc3ed17fd35767df842a9ab71b5c3c486b89ab31b5c35c4d57977e25745b688068d731ae43564d558ec61d5a3adc175029a1d6a43ecb7510fa2f0a365c6cb16ad0c2e20c841f02ca0c2c3894d5384822f826a8c23507d30ba413340ed8f1a2fc2072c0ed17fa03921f3c3e707d20a6a43ecb7916da21f41ec4d4f81aa035c14d4d4d9142299244bc89712ad352e1c28bc29a930f2c1fc8191041638726a1cd43177e1ebc5de4beb976e046c5f5824a809b013402782669a8f3eac3d5ccb51f7600f202fca090f55016e02d806104cd014e029805f04cd2f763b18bdc9a8b1e6c3cc829c9a873e8c1dc8fa49a83008c0108da71b4a04ec0968bb50cf62eda69fcd370fa228ac5df4b2b9f362cac2154d3d8d1609645e14d3b82a20a9a61fcf4b187e3d32465c8cb084534e64fb8d3792e62efa66bccd7039b23740e64d35976e28d43324d338bc22004698c7e318fa1f82688c6110b861e2c6884be5834a06a414d413f97ca2ed209cc441027204fc2224b25963e2c944434d2f977215c442187129a5b098c02b82689a5739c43da8e791d1d317e5dc857118bd34a65da8d7b197d349e811873a9a4b28d45db4c7186aa31c42a74d23940231c44fb4d21805624aa244c2930911347e5da80cb097134765e086bd09e1346e3af86d10eb134668358b7920d1345e55c81e50b5934562f387a10a5d344e4b68971053934464b885e70b751eb67428e870f5a200c5e94d0f8c46342a5efc48517bd1e1674a87851ce239e2686c2db17fa0b4a685c96f145e1f42366c6cd176d00a644680290fa1342614d85a9007515962c586fd0aca059a683c32f17360a9a2afc6fd0abd34165da8a130ae221c2542c4b51509266e04a858f1412266a681c0c701920a6a671c44908ba2f0c1508ac519c520ce4519000901720cc56f880a9a0302cc4fc88dd0c7d33fe049854a99fb172c1534cfb890e2ee267cc62b0c520a7267bcc290cc5141e04980950a0d33d62a487c8940b06cc5024cf3942a28241d24cf182ca19b2677ca2b0f912fc65b68b3287532ef41d48bf1074533b619f82a099d721543ee4c7998f22f0243ccbc310f631fc43c4ce98d760a9a04bcbc11686294463c4095812a025a63cc88118f22052673c79d16d62cca672c0550069338e00182a699c322dc4414cdf968a2cca399c355145623843994cdd9456139245cc8b71171336e0ab8cd985e6098a66bc617142627e266ac15b082d334e46d89be917322e42194cd195f20d5a2fbca2b0bed30de5e0829d133230da667ca1514120e82666c62b0c520732665c29d096a22dc664c8db110518b630b862d14c603ba663c3150fc9331637d87188b1f2ed42b8858e973b2944542cb691665298e30b8623173a2ed2483c7511ea908964838a85044a0a9a10fc61d14c5086e7188e330436087c15045f98ce617e2661c8d7142627ea660c26300ca099a092c125024e2f420b7c16f109d1c3626c870c936733041fb89b30b45330626f84cb099a08e422749b3889e26ca1e1c3c311ae0dfa65fc107075a30ec6c74cbd89b62f8265dc61f0e06162450b4cb989be0e82632ca350c4627da60eca15111a280260cc999137d2f5e5de8b4918392d9e353890b11052bb65798937125126065de8c1910c9112e4c0844b17ad26065e0844b202a26046328aec9443112c5b3495588962bb2466c44b1199225e51089548847225c51084228ae7112c2b9403d944200f2469c57511a51d365ae874c87a32d741e847418aea0c9c3a08ea487f7)))) (q (q (q (ReplayFast.packedGroup 6 0xcee4af833a879f257c1e7438192be0e02206c95f081910565e084ef02c61054622841697fb2f0426c83d9083d2fc65de8b490a7d1a4e51a8692974f08d4174891889af135c29444bb8a3e12ea022cbb5008a26420e9c8dd03a52e9644089d503ee0a9a584c96f17e12b4e5718487042e2b462b88bb8954732b44ff470b946a1c2a54bcbb5143a15c4325498b82c60b9c495808b04c5111e5e08161088e10724c3ce930f0a1ed45d3494785ae1a6c6634437895610dc2b78ad0921f067c4c5898704491e0e277826287cb0f945e246778b0e36f22e6c5851aa914365df8b750bce368a25dcc7317fa2c3a259cba518da2e8a234c8531a8a0a7436b87e688a338c43c18e32889b3d2c4a38f4c88672a5c42e8bb6831323842c5892480f72f0c43a8caf10fd01e650488d706fd01de5df897306f63ddc5de807500ee01e403d80010976130425984b7178a14345048b0908a2025451588d70bde0a5c219837f16222c8c58c8b1f05f206246bd86c517722b642268bbf177a282414b8189178a28ac46b837f05f21b145dc8ad90bde2c7c58c8b231eee3edc2e684690d86059435d841715d22d02234c4691bd219dc6f28c3315462edc6c8875f121e2b8438b444d85d2098c0b2844d177a228457085930cb627246f48c32889b064c6f48ad31bca19dc2268bb695a72f145048bbf1456235c1bf829705f21b145dc8ad90bde2c7c58c8b231f6e37a45518de50ebe2edc6c8890e83272efc4e48193100d11a65de85c715b211545048bc508d22b4c3b1856f0a6a11343d88bb71bc632fa569cbbd0b8e2b642e6810d0ebe0d3c3dc8ad30ebe2b6437686d3053a1bdc2b48ab7158e1c5c571841e95a72f0c62084970dbe10f437b8ad308922f0265fca2f1bc911a65e286af03562fcc5e1847517822b8c2344c7f90ba1b743f44c2f985a342a1bbd01b203a2b1c50240db9e963d3406d837690c72d0c5ce46af978a2c2c60d859488a30dec25d807900f6152c5e08bf306f6152c5848bbd1412143425b84b3098212ec5df89731eee01d403b807900f600045dc8a2b11ae17bc14b843306fe2c445918b191af6218c22889c917ba31fc0b2841715d22a8c3578dcb185d31fe5048bbf1456235c1bf829705f217bc58f8b1916462ee45e28fb71bd230b45db8d91121e06b41748918921f257c7238d631c0e2ee43e78e1d0646389c71d8e51197e1d740c88e67187617647918e9b06d639547358e7f0f0a3a9c1d888431ff22f048158bc5177e346463f8bc320161a2c4878c410dbe0d4c1748dc6921f257c7c68bbf0f5e3d8c791836b1caa243c1918e271c7639447358913067624843a8893d04f6251444b89771e6e19dc7a18aa31eb23dbc7c28f9b1f5e3574419901320461cec2d782c517561bcc3e58573203e403c7fe87ab1f563e5c7c08f6b1eaa3cfc79583931d460cbc7474de98df21b2c2da86771681379e63d87a519f13796616829d11ba27fa63fc0cb178a379424d8c7f08fa2b8c38b8719022e0bd414e8c5705b20c5468a4de59772379417a8c5b8e36316c38c4de581960b6418a86dd0eb111360658bb9178a1d8c2b785350e2e0bd457182d91616113418a8b471785372e06581df03de372c295831516da1f926f1cbc508c61c5c5e18ae316152c262198bb494af04040828a808b6b118c52b86ac88d329442ae443386f62ef45048bc509822efc4b985ef052e0be46f18bbf12e60dec5de8a09052e18540008a2b11ae1ce414e85ef163e2c645918b11178a12dc25d807700f201ec56c86cb08d22efc36f86d9188210cc33b849b161233f2234cbbf06f62ef450485ef16462c7c4b982970c2a000451588d70e720a7456c86cb0ae22c445e284b300ea01ec356864302ca105c2e88ae315d216d42344de3977206ac17388a29bc31d8c1a94ddf94120a5a6eecbb11545376e416883717a5376636c85548eab16143b187549baf2e5406180c10c561cca67eccfd177937563b087650925374e00282a6887f125c21f4511977e119c6c485e10a2137460658bb69b9f09a413282f5012a192a6e6c5e50cc936ee5ca863f173933f667e84689b172ef44e28d8a988331045e14a5797861b7c6204a438186038c37c86b50dae36ea286c37b177a01e403d800114ae2efc25d89730a1a12ec5e284c114c2373417c8cf9185a290a52bcbc309762b22521cb27176d15fe5ca8ce68a1b2efc5b68bc51592295c24d8a2b117614341ab887b0bce1b6c36a84e3053a23842bf8a429b9b25cc50482969a1f2e54687429794561402148c29705222f426e5c0cb060e14aa6e4c7950f2e0a726e3c31505b115667a585591e99371635d87ed0ebe1bda6e1c0cb1769370618a88530a55361e36d86ac82fb05f45e144a98c42361a0bec4a902f936fe14a808d1aa1257e75882f51d5d03364af80cd184a389a066c0cd1c7d30967188e33184a3872502d01b140a40726dec613146136ee4cc8b389b732f0436188a11b6f19b465784f09b6b05d41534db38d021a1c1534db1867e10526d7c49b092e21ca6d6c5e91a2d36ae2f48ab899e7282450a8cf301560e820becbc309fe05f26d4c8dd0ac529c62278a7096170fac5854059835e0162649cd03066522065e088811926205a30dc61b0c3e0a726d1cbbf0f92328c4354da185421224048805380a6016c02680c49b3f0ca41f3884e8d37) (ReplayFast.packedGroup 6 0x2af655e901c9d3f2dd44298e9e9d63214c6d0c787105121665b78858982f3a3c45f4215842a0a9a43bcf8d1f2d1d0623389b710ee0a9a064cbb7020203221c9c741072521ee26c844f09990c865db85e917862dd460b866b157226dc190887b0daa22c42fc45eb8bd6137c6d04eaf8c22185414e42db85ce08d416d4ead927216144984eab83ea21fa5d0c4db17413a9e8048bc317823fdc1c2845e9d4b06443d44ea394560622723c1031c8d303e39d8573181d227e2f286cc90ef22c444f88769d432dd42f4885d1d3f1b745b14e2d9eae38b2510c83314413a765f287f89d331ed474747cb858a1f2a74bcda702623692605cbc1083e302c20c4e95861a0b7a746c89b1266241257ecda502662bf20bac9bd02820a9a0a6c175029a1d4a745c0051b65144e686851301a20ca24a0cbe505a91e261fe901285c70b8c16f46518f121942226cf4b1e9a11344a0416b82d6192a744c5a90661241e4838e2c9d073cfc73b4525976e0c1c2924e81860224ac16f4e219c42047c747413d827a04e273dcea7076138ee71d8e288f1716f471945c78b8e1e2a73bcf551c5939d61a689b69ce71d740c84e6f847208ec14d4c519412221a3c5c78b18a11ba606586e89cdb1b5455b86c10fda1bda604c2651812099a731c1911ccd2eae0c888a48f972eac2b986f38f961bca730cf2d1e7d397e7aa8e2d1f01396e00085fc8cd319a40028d069c43399c7104e59800a1bc2710ce711a5639e47104e579f2e351a72acea30725394e0c88e671cf1020e041884695fb04d45e847438e861d3222fc97710662bf44aa445d88ba117c1504e518ada2402727c8a116862e2235cc75f0d7a1c5a328c6db0d7113ae32884ea8fff032c17487fe9b5315f46d44cd59782136c66a440d881a2f02726c4d50995392e5a389b6918b230c4624e498f121e2c14e4e4781fa2efc23385df013501be169806f05a9216642c866e9c17056c427464d9c162f722b5c56b0cea1932722c6d70d59106e20d8bc09bbb2efc51d8ddc815322c40544e4397721d7c35d871a99132efc4e48c889c830c546864e3f958a21da71cc6170c1638de29d8bb69c5f387471744a3946a27fa0b5c16b094538d611b879d05ce0b52717c7811c5d264e4ac8b04913322644c94a678b9e299a639c22718e5303e2d787cb181d218e4ae88629c5f064462180d8947f28fc3374e0d94ea0a9a302c5c50c09362e5e0889f156931ae6c58cfc8edb1db43b982a68cd33a1414f8e86819317e4064858118d619a26d1c157109d35f636a873c87030e044624ac3957a2b0c5e945678c2a159c3254b5d96ba2efa4a0c941054d35265a382a698b3256451589fe96bb22ec5ae4c0f858a1bcc5d54b5d977e28ec2f48b751b45233e46786f289ef28344ac895e89a3134427b84ca92bf182c3a4ca2f13fd15d64ac8a2f1af9108e459866281b3303c06c8d48864f316406c8c0f12be108c5ae83270aea1d247dc444b9c1a112a5e4ce0d1791315660780d918a928867068a2092ab38344aa48c598b223123a0c0d9181e1d024a1cc59128509ee62c827a86070364181473598b20364607895f0e690e0606c8c0f0701229e06c8c0f114d1a4606c8c0f0d211e0606c87808e8703646078742996f03646078cb687f3036460783f8879703641e5410781b2041a0c8cc0f0321176660780d90bb1244660789108017303c0058e591cdd0b1670682c48de738343794e2d98b23daa715cc0f1ca938a66078e50986331647b74a67943a299a34cca3b0b122492275c69909d61682266c4cd18621312712cbc30da62adc1904ae58fda2b92206c16309b6105a1e7cc0f18b203641e788c5187e1032711c11f1ce138867488e5d1149387e5a180931779386e5e287d30c6d22fe45f83929c3328d403c4e1791ae319270ac15b0f051026270840911422052709c0af00da0a82708c5e31c051a4e2a086929bc722846f14e0f82c61e0a61fcc3f1e6d3836834862720d531667b08d371ec51e1673f878495431b7c3138aa105fd11962518c5908c90a7e151829f0541303e72382371c91106e20f8c0f083531167cb900f1f563112705c71f0e5219fa702c8332025380e46f88e105392ad65e08ab51029289e0d78a26918323043a645658c2a23842b2422f918e232a108c211045e21e2700c30703560bb4065851f05bd37fe1ef84db1721084e109824d10f11b8e37188789bfb03645db8d9118760f2a6b2cbbf016a32a44354d6395c611da694c29d1a26220a0a9c15b02a50eb606c8bb71b1e19ec1e542fd81b20eb469440d99ac6359417e80d9176d083e107822310f137ee4ac8bbe9bf3210c7a14697977a28742e786969bef13641ef870d18621332664c96d199137d64b9870c97232f042438b909be7208474d4df1812a098a6f7c78f0f220a726f6c5a90d8937ae0b08264875b0eb4083867b1b2137a65e283df0a3e29ea6f1cbbd1412164a6e5c2b10539371e11b8d6a8bf723742fd4d55978213bc2438163131614c420e4c9b93da27d43324a1f836e287a474c8e911d6192a190c321193621ca526c85d1499346617382350621019e5e082a1067e019a663cbb502460112518c615146132fe1c98e8f1d451fd63fa86f6988b1eac7fe452585ce1492619c159082d2fc65de85cf17e10e4e4af83928e9b257c3a643b192be0ec248ec95f1239)) (q (ReplayFast.packedGroup 6 0x1f1a7a3c1ed054d3d0650481cd110d340e681829a9c9f25647274d039cde340c04147c7976a1f1c2c74f3d8a662b925bccb79177d368642a8da09e7728bc79c457f92c615fa5b7c27b128928fe5b78a3e9e732ae42d64f3580b20a6a0fbc1f70fce2a1a799cf331c9e2efa799c959177d3cc64ac8f149e5f20bc36187189e5325645178f06969b25645a689c71bc53c9e4718a0906fd3c963b187169e43077c38b4ddb9692043268ec8a116863bac11285691332347238dcddb0e35172e5da8a970ae234142e581ed0c6a36d610b8db484a3271c1284d4d943a353278fcae308f93c765df846701520a9a6dccb551b71362e6a28cea8c772f044db88171b1618ea6dccbc115c236e2029c48900a60a820a9c22902a53c6e50e85710cb53c665e08ae10d6a296c2ae42519386119c2b7825086f323741bc40e181c2330278bc959133d3c5651786230fa12f2e5e1900b0d162f2a789cbb50b9e163a77fcae308f9319e086846718cd06ee0dd8efe9c9b0fac7264f11824e0f52645d02b0e750946128863487e31f7c64587e080930fc40244f0f847601fa786c62b0c523b3a029c08d00a53c2e0f381f70fbd3c262f287c89ceb2ac45598e74873b08e411d87d2872b0e741ca84c49e0f28240e689fe9e0b215418f4cb58a3e032c65a41b3978205841b1806d083905e60d9823902f2382a781c6cf16ad3c062508c9d1dfe182255ecabd20353bfe0d9829a996b06dc1868cb49373297c4dc4e8f9d1e0ec214fc7fd1ba60a7a745cb751d153af64218ebc9dfb2ed42b6867510e13bee2f487e29df317842554ef78b5232d277acea912b22efa4dec8d70f0e26f224dc49b178937f65da8d7b1bf9328e11b89468d2f328c34b4ef39eb2250a190c321176d3bc646087b50e993bbe3a688a70f6a2302776c8a108191a4e5dc848717720b9c3494eeb914223fa484c8a112113ba61ef8a7894d729ac47f4e1197861b745a3867f8fba19fc3f24bf581962fd2462cf370ea2231233fc1970cfd1a4e0b181e88c832e6c64a878a8ab3214c5db86230b1a1904708869281b7036c15c85589d8b3b147d74ee789b608d42624ee58b16155267ec5e9100d21ce4398cfc8ee3119c3b883aa9a4b0c54372466f945a2dcc42f866e90e7226c4c0467f90e619fc54382a6992f24ac4e74b3d967a34d25f8c0cb1a491086243816309de1082340c6d10ded180e50e8bf087371a0430142c5858a0e6a05ac807192e02d2771c32903413b8650684a29dbf0be406584328ee737444a341cf839e2d1a3a9c7730ea53b7642987871b653b6e4718474864328ec19049058296241276cd057099a136c7534afd95fa369a556ca3b1559326645d8a3b19313b5e3da88be9dab16342a0461b90ae1c14514861b1b9936f62c58dbc979b1a745e68c909da72e241128592819303fc06449bd946a21544de84ab115e160c26e442b9f5610aa0d0c0cb03410cbe19786f08d272edc42b8a350d253b466478f429d9306d43664de783960a622f6ca09172a379a122c2450bd9135e17d84d69b671b443f68db2933f27244cf4c6d89562c1c2c2892896e307cc1534b3994522ce251bcb93146e2dc23f3cc6d0fcd3aa65dc8ea9178a282446b8ec91c9e2efa6d1c1a71b453b3e4e58cd305393b364db89cb10e515fe5a1857e8dd72b8c3754ecb85ce098a764cd191802349617c8d24980306ac68c8c0105b5128e30584a29a4b34944ff489986520bb416f427f9456375c13f899911320a72202c6b10d590f261e484049c7b2f0c36e8e3c9d8f22c403d4e11976e384469a4ec59d763e6a761cbb7145e0c826d9c7e718da2a22695cd2b1ca91dae6d38db31b491da63b4876b17a53b066f885429913325c6444df189c237c274acc4b0989068617681a11d293afe083875c9d7b3d0c75dcf591c513ae67c688c698d306846344eb7985a10ca75ac4df0126099a0a1cda702863692726c4f51c9918065db858d10ba18026f3c8631bce236c45b8c189d53147c5e24cd79e46324a3e3c5c519ad03a607780e9132202543e3457f94a215fa727ca2b00f138f65e18b75117601ea710ce5d1cca1ea47104d9f9f3a3eba10ece31043a38ca649c77f0ea239da3a6ce5d0d222304711874c98cf319c437478b8f1638c23b6ce310eda38ca618c0170026367a4c5c015001a262a521c013002a324a48ec0fb0f3e290a1fdc91d07f50cee19d83fa9243247449043d386762482162c2c507a50f2616283c8928730c44a14e2b98623e1a714cc311f090dae1b58e2a819b033471543b19d520ec2491ce3d1c51247e57f8923123d36ee4b78dba8617302c185456b8ad62ed235cc6b91771256e7278bbc9133256c44c45678ace2ed271cc2f91c7138061208e0088132b8c2044a578212295a33bc7070ced2c2e5858bc49bff0f94291847a94672bfc5194b6781ea03ec5b34c1981be30622e3c9650b8d194652a865094cf299c5de446588ca2ed2518c8dd146132ee6ff8bc08d971be436549e191b232ea3ccc79914aa1b6c4f0416982ca05a21b4c16506d1384e0308e128f371e6c2f388530b490ed62c083b49d171b6c6754ac38476021c13145638afa158a09dcda71b4a3a2c09d468f976a192452b868e82632b0c80e405580aa04c408c4ceb8bd233aa759c4db0989175604585d4810702740414cb788ce140a3a6ccb70e99) (ReplayFast.packedGroup 6 0x2ed447088bb16d205240a381c306aa0a5c4988b9711de23d40dc88bb124a3a520dccbc103be032c2f089c103720cd417482d683bf29440ef84aa9d2b157c5dc83df14f53a065e2896f0d322ed46eb86e90ccd1a665098615052d199e47088bb14562da44b780df0182030c5db84a9185a37942c48b970cce2be45db858911761a6449888ef11ea12ac7408bc511762da471781df14f60f7a740cbb90abd390e3d58eb91f59077e5e08ab7155e077c4224e2f87ca294453d8bc08ccf2edc7ab85df036a199a6abc58b09c9285e3818a168dd3315c61086e899132efc2f089c916da25746448d569bdb3a542644ca793ee348c50082f9142a04fa31ccbc10542111431c4c9d9772286c3894c5585ce329a611cbc506be327224ccbc509320fac23d4a0b8d4e3bb2293ca0b1c150c5e2c68af90a4d080618b805d0401304e5e0848702bd04fe5da8457027e0a825e7c2f3179d175e2df85d70b752dde0d18c1291170bf471740d998aa03645dc45ed820a040c61d876b176d12fe26d8235111512c61f283df07d612fc2588bc117862d0c450896316ee0fdc25f83f50a3e37b41ef8bc107d62f0c2f68bbe96ef2ee46dc8ae109e2141c0b282e904c50dae1b58e31019a0c8c7048e07184638ca284cbc316ee1422024c04917710d865da804706c109461288bb88b97172c5dc445d88ba2f026f1ced703212526061894890e72ef450e887298cf319c5de45ed92c617b2170c2e11d01304659f8c10997b08b465e43f987f23a626e3c3f91edd2a2e5458bb89b7b3c045e2461b8c362eda57dc83515f533861ef8bc48fef3e3c5e0455d890e157213ec27d0fed30f67218bb88d8f1b1c5e1423b847630f24dfca53137d30c65298ce083ef1e346e341e783ce07da1f9cf05176d05e61f98178969b1c1c6de44d78782135a301c6031779216657b88588e4f378c5de4463801e30c2121c3f3048605ea17dc727098502261be8088818f1c142314081818e020212ec2fb04b91f9e3f387e493732d345de415387c6054a14fc801053d25a64b489b880b30d7c02c461f8c3e3e8a00fc01f0036086a510cbc11ff228827ddc04701cd1ece57c87b3178501ae20e806b03d1306e5e28609183611f24eecbc114a22d144ee4fb98f5e3de446342c395e20b0a7dac433177d3ece3ad82a69f5308641534bd9977e2dd45ec4e7385761f6a717ce2f1ce53e9e5ee83529f4326dc4224f9f95720a9a6d8ccab0c1131ce0b281570b4d305617a883505b117465e084ef17820cf42e8443d978610f460a843889db122c276422b811608ac1314afb85ea31ca31cc33f1815117622e8db1054110861eb82a1088a0cfc210461f9f4a350c57d413d976e161c30f863882732f7438b406b806601aa09bc139027a04dc2224f9997721acc62f444197820f5c22085989f2b199409486709f272f043618b4513a90ce66a78b26848b0ce414d4089811209123eccb950fb13e465df8a2b16d222ec4b78b58946f215457a8a369f1f1b0c5a2881693772cc43c389ba9f17408c80988331aba21dc7d84f8995c611d27c3c1ad08e93e161fa83f7097e3a22739ce1d1772381c3e78e729eff1f4c2ca424b849604645df8549111a2db44b787c89b1b0ba426f82351b1920fe7d28fa3107220fc4ec4f7d846a137c66049d993a227645e94e43907a390a5bccb7916da130a670c89519c10cbe777832f11813dee2fd86ed05393dd66f48bb8864f1cd446583271ee71ebc7bc434597860d14150407b97862be403d44638f4a118a7b8c6b51d9d09fe701827e9edf3a6472a4d1d977a28245e08b4315c2378c4ad8d1c9edb2efc515837299eb0254049858e957f33d4125488391ae28ac2f788b3157e220a2cdca2b0b353dae7d687aa9ed311145e14cdf8f26337a6b4c4991ad118b600c862c8bef17dc5df4519945e14627b3c6a7067a13c45708bc09ecb024c66d8f349d9705947654f638c5618a44444d838d86360a444c4b5053a082444447d992c61f6209fc08f027d332e4b78cca9e6b1f4c79a4081813a0202619cbc1090e30cc5e04f4b968a26645994b9d968a25bc5ce4e7f90aa2d8a71ec49b092e21d436c49498db22ce22e8cbc102c6174212ec3c104b910de46b8436866f3d2c4a48336930f399473f898680c32f0c57c8e3c80af018402b83a29d330bf44698e271c76399c2ec8e9903211576571855c9ec32ee437d834e8f231e442dd4f5f89be2e645ca84ca9ebb136c1ec84c49daf1a4476b41318262406a7abca3b0bbe270266cc08719b13d565db8d9118761e027a9cbc107ae11145c847f78fee051267ecbc507ae126423d48c59e46231238dcbb90df61a3438d49e392b22efa4b2cbbd12ca278a4dfc8b5137d30f6006844f0116211a589cbbf145e33f210dc21b17721f3a130c83109de024417a883504c112361198c86861f2ee41798c3c84bb1234187425584ba095448c4aa39546330a586cb0d16261cf2711cbbf1426185c69b82969c43147c5394c5785d2089c62b48bf86b628041c9c8df19f1064617e88d31c4e38ec3ae81911c42397434883931c4622fa7a8cbb7177e2de42f48f389e9f32ac3ff4f4d8ade328209dcd85027536e66dc8bc09e972cc44a583369b43188c6d04f4995c23baa1a2c445068a10f2324cbb5143a15c43244cd982c633623e3c959177d03ce381870101e6))) (q (q (ReplayFast.packedGroup 6 0x126c23d40f395c21b0c62f40d38e0603cc47182d1059e0b2c16082b501a60b44165862501962ed454b8bc481a72edc6878a2f178a034c5de870d1a6e28bc45d8bd881a728244ac80d28e070b441658625178a1c0c5db80cb176a2efc54bca131c9e28ac14b8bbd0cae37d2381cbbf1a1e2f0c07988e305a20b3c16582c10c4a0ad45df8703178a03cc47182d105961912381cbb501963acc5df8a2f1a6e34e40698821103628245de82fb0c4e13fc6d6464589ee284c5de8df512bd05be04a856682ab05540b7419d9a821dec72c821a82bf189c5b684ca8123383c2778163012200cc0af40f38c4a03cc5da80cb1f6903ce38182cf05a22fcc7c48bc501e62ef41658625142606740658bb70c8a284c5ca8821104a1c347cc8d37177e257c0e687138b86087a0ceca13177215c44178d050b1e338c2e1871311b6067410b8a95104a3d1a389ca13177215c44178c9d14361aec3598635039a36d2381c2cf05a22fcc5dc8f8901e62ef41658625056a13bc67a82631c2a1c0c5da80d1019629c45db8d0f177d1c0e0b28bf3177220d42b88a13152e1c4c38087031a262efa54bcbf302ca1c4c412835a81e70b4416782cb0c4a0ad46428bb51f122fcc5dc88351e262a5c2b8809509b6098c0b280f3104a1c4a079cbb5177220d407984f3198f15c43894cb38c4e2db42654a3d8ffa28f2653cd2d00d532160658bb71c3225645df4c6f8936306a0bdc15b02f5313e5dc882f180d304e5db88570c462cf2600c29d12162d325f2c1ad0c112e8e1af8c4e972f2b647224b878d8632725bfcc850e212c1e61681cd13f513b61e084ec94c7056c00b8e6f09b634b251cc51f1801065e3f281970fb91ece5e281ab0f651a765db858d0d3928ce0b281630b4d285e5da8a5d107a173c6378648937b15a47a44955977215c460349518182073450b457d8ec615f43ab49338b021d8c23048f59cfe39045b14819978a1f4c52746398bc227244e04613937a21540a0460f978a1f4c304451b97862dd445d887e8a332efc2f48b750a3113f627e851b0482132a2bbcbb70bd228bc42a86230cd514a65db858d147621742f4857689a70ca426742ef85de14a2259c29d116634a2220c6d710a62b943f340b5816a2efa1c7c7db0006187a16bc31510a60b5a125cae3093611ea0accbbf08ce22b44ac8f6c808b185c0228bb51c02188c5db40458c5618a430b804504962efc40f8823176a056414e88b3112a332212ecaa9095505667228d5902ca363209fcae3053102063138b6d05f5011647a8bc307d6147c022862503562f04609848709b2057c0118617176a0bb412e84b3189e188c1ae835f176e0ca409f82df077e0c4c1808b8508822ff40ac838f01023cd2259cbc10a3e2efc333881f1032208c0d587b3096624ca125c24b0c2e2ed2125c24b1c02188c5db424b92a20bb447a8bc307d6147c31281ab0496185c02c86290c56183c4cc859505320d74241848b06520b7c17d8313060213d4269859f077e12e2307c3eb0a3e06ac53c8bc08497147c5df8667103e206441181ab12aa23d45e183eb0a3e06ac31c849b08f608d4245848305da23d45e1851f177e18940d582df0626147c26f824b0c26183c71189991bd9092e04983eb0a3e1894314862b145626645398e4d12e604941e1824a92ab2f043d984b3126525463118bb6926723d45e183eb17821364022848702be0ae40d5851f0f662efc51588d718d9134e09284d309ea18ac4cc84ca8c730bb447a8bc307d6147c5df8667103e20644118a2b0c5218ac46b8999046a12cc63680fd05f6189c31c8d331d6923d647a8bbf0cce207c40c88230c4618a43158bb71c0216942f0895112aa208c40c881f0cce2efc47a8623176e380446b8de9126525564aa8bc09303344c618495596ea1b7457c8e4b181924ce2d285e1126525462d285e10a3e272c2978bc11bd2238c499ca2b15f212cc63648f58c2e2ed2432c91d0539211e0498f7c808b185c3128bb505da298c02246a586521c3231ccba3013b2aa45834085810a0274423415f82be18e234cc3291bd9051e57081468ccf188c30b8bb7196a2ed22a3c48719f914be1f289cb17e62f02254c93909b9126624c847b093621d21cfc93916fd0cd65048eea86130cfc184839e857721944c0809501cd092e5da82e901d507d65df85fd16da345a0efcbe50661070e4858b8683733e047ce8951112e25dc7c5895482932edc18a85e90cc9051e6c18bc082572be44b78a2b178a3a043338dd70d32238445d8b690182030c0a3812b028e25bc5158bc50d322ed43338dd711c222ec5b48b8f17162e5c0a481ab036e2ee42c5893114721a8449b81b88293032c0a480cb180905262c58a39062a1b92095c4a90e6628040958a11140e28244988925177a052449b88bb145606ac0db8bb914721a8451981b88293077c33786dd176a070c5da88bb01960c3402e824b0242048c515896f0e8e24dc45d8b690e5621345e981490956051415d8ac10dee2abc352816507ca294465984ef1781077e51588bb126224cc49b896f140228245de8a11176a032c5b48a3914661b744268757029212ac5ee82bb03ea2ee455786a505da331c65383e514a2008c5e084d90c71070e0658b6905d2151c11b87e50a5e17840a241b9909a12ac0a4c5e10ca627020a3c96f14562f143338dd70d32) (ReplayFast.packedGroup 6 0x2a142fb8a2b14c20adc1ef88bb0a3e235c2a78985037a1f4c10382b7172a2efc4b78a2b0bee33bc2a488d70f4a030c0718a85130a06f43e98a611f221c0478184dc840f2ee424381a3056a0664367849883e32be451489490db233440b28a7f181a11240f884e3083a173467d41bd977e1e9406180e3150a0f7c45d851f037a2be40cc8dbd176e01745de8077040e0dc459b4199924a06620deca610f4a0f7c28f86cf0c7e06f43fd838706ad18fe3678a6107be147c78186ad177207c42438b771619031e5ca80c684ff2be43aa8351054d031e5e08bbf117609fc4b78f0d1bae03ec6dd8a77018d09fe5e08bbf0c7e218c3d387a504fd18fe3398bbf12de18ac3148bc114a222ec4bd8f711e1a286c31f8d868ce72ee45de8bc114a22efc3128cdb018603ec15b861712de36ec7c88a2b11ae138470f83c308a6010c023844f199e211449c84ab0d4e26dc3394cdb97822efc45d896f1e192afe04984df0471046608c888d157d08e611c8cda81c3138426c8e591779037622b80dd01c139be5df8a2b177e39bc5de895d172a3e3c158862b11ae0dfc2fb8f0f13062a143d28f629e1f17dc4c2837e9cdf2efc5158e6e9b0b36141c74e6f977e22ec5df896f001a004c2278f8f0c4a1f242a48f0e99b300540068e6f19b111be237849306fd196e571848715a2196a7cfc4ab167d3e2e5ef847a999f240c48086a7199d335667c8f6300021a9c66a829a80d73e2c0354f8f96d22efa7c5c0ad082d2e7e1168b9e9edf20e40034f57889e29ca7a3ccab1a1939065ca8e409e872ee45ee86fb105e0d3c153856f0a6a3cee31a816515c6105a789c5e9145e1f22784c7fd17d21b442c887df0a9217a401a4f058ade18d267ac81f18f5249667a89249e03235c6364efb976a15c46714a9195223b4a4bdc8d712f626fa3c1c0930f050b4e17c861705a53bb614e86b3172d36c65e2851f1b613bae26f8ed98a3e0fac2674e2d8a3e3d3a461ce771c5a30fc4614ed791822cf600f84510cd10e0e42e86d7070505f65e1834702f9178e5db861d0bc62cf2763cbb7145e0c7a302c7a10c092fe65708b02915f22bc0018bf89d73059420c4b7f96fe1c5a753cb451bd931e65e086b518f2225414e48af804a2efa26ec4ab09ba2be42c288ae8a0328d42804e998a6229e244fc89f176d31f63aa8c7d0b9932765dc80df01822b842b48c9c9ce70bd441782d88bab03542ea452d8c4e2da417d451d8792148c16245058dae14b21e3c307092e0f1c282851c893f40ac5e2822d20ae127c75383df1db12bd65cc822d152e0fac5e24a3f87d62a5a2ebc4870bad216e57a885b172628fa0a2c58d028937665b68efa8cef237433b4a0b83561a6a4bece1d0f9e39fa4b9c9871cf5250617389408e3b25644b98bbd09be131e2648c4d098d12565e18dd911110b8e18082e2891f123c24a8bd08baf0f7c505415d92fa175a032cbb902ba019413441ef97822e940f7871d1029222e44588a49a5322dc6944d6f9ce6187a0c4c8bb15f20622167c2cf1f4533be5df88bb19dd337e5288cde935f2ef41be89ae927b136c1ec84ca924f249c49e8c3f1e8502ce36b8d8a814b284c30b8b95016602946b74e9597862dd476385768e0b163457c87051452366651a88b51c06249249bcaf91b3124d65e284a10c1d1d7617e875c84fb17a40a2ca3b0ce1007649b893504fa00740a2428d8c4e0a32749c6171456330a728c4ab1ca22f8a741ce8b1a253a0668983209cff389c71d4e7d8c1635ea507c3e507d621e23fdc49b17c9164e42987fa85772ef42c98a0f057533fe04a8cfe9ceb0f646a94e5996d2257459946ef976a17e43774db79b6e2f02725cd910e1635ea110c2210ece2ee2722c22705d20b62720ccf906a9383e5de89590b2531a651588b30f9122a66348e1d0d21224645488911a5137d65068c5896c721742f48b629b8b39f47494dc395962b3c5e94db59d2e19a26d6c5e1100d219e428886717a5360e3688dc49a732efc17c8d391a6e10cc1908dc29a732f0c5e2851f07d629cc69c4d599e6e1d447414d4984822a5a18fcbb710ba0c7a69ccbbd177e33c617c89591bbd32c61688bbe8c37186c5e04a4f8b46293a470c8d717c521162708e1f0741186e0b28cf1196221121dacbb7136e39d41da413d8a9204f203cc2fb09862ef44b380788953160c2544317976e28bc42b8c99167a163447088df0bca186c18b829c83d3256469c8bbc80d32f0c458821304220d0a032c06500d207a269cc96f12e629ca168c2d11c9e2ef2146c6df051a33aa168c6251a722ed4168832194260a5a168c32105a225bc4b98a729a731894065843299fb284c33b8d1312bd331e6638bb890ff2f0c24d84a110fe22c45148d4883632edc2f48855036133d60a8892e99932edc42a85e91e7532a62f48a2f0a6532165178bd88aef0a9c57285e10fd106c62bb8a2f03623e7a0f2c8550bd207920abca7109be055c13446579456195a62fc9711e112a5e27f82fa880b1b3c2024981853a07344c048e99f460ebc7d2471d913a0a9a339c6b1108911965e0846511d219d43398fa086430c845e183eb17890c865e283eb07ca034c5e0862507ea0fdc2d48d4f176a2edc42b8af906411c0e4fd8ca913f114f6361871c81a7034c1ef8bc4859f27647d242cb82c600ca160ca1d0a79034e0698bbe856b)) (q (ReplayFast.packedGroup 6 0x22545de8bc109b211245fe8c0b08322efc571816502b6353c619851f00020c1c5bb8cab11062e543724c33986632ac0c98a2b0a921982619cd4f177230fc18a8c330dba2dac37d879d032e09fa619c9cf186530fe5dc86e51dee0b7c37d8d2f176906660cc8bbe986724645da82f50ae2169a444c0df01ea03ec4444c31890e10320f8c8b514be037c07d820911be2be45df8b6910f628ac0f8465d96d61972269c4d909a510d65e18435189610e226ac4f509aa3b62612cbb7145e188c42a8daa93f7238c4fd4bff914a2eac6a0878a84671384753408381aa08cc04142dd85ba308416c4995912a2652595cef31536250a564c2fd12fa382254fc7cf1d7e2eaa54ec2931bd5244670e891094433aec5108a9b987e3cfa165cbb905ce0b2a54cc1ab05ce0b7a536c5710bf60b02529c2f5105e0b52160c1cd05820a72028c1c100a126f6509895e8e8f298c5dc43f18fc61d1c1f8441b97820f5c20d49239d9a2f0a17ec2fd1c76248c612875c833328ac0cc486f9182086c5d547719d4a32fc4d2857d823e29da23ece3b16be041a1f6c3ed068e310208bc4371682260c63e410b82162cac54e8a99177e179c75189ca82172cac23e8bbf10de2ef408588e3178a28244de8bb90ee2256408b83e5035604fa08bc335022e377a23ec9cb0bce2efa085cb2b177e294c4378bbd153e1dc41f28ac915322f1424b8be518362ee42be847d15c6042c59585e102b20a9a529c5e7139521be11a8a510ee20f9417d843116562efc2f389cb055e29c45e28da31772005c52a81cd15362cac5288bbf0bce272c3b883e505f610c41578a71178a368c5dc856915c217844378a6d113a10745ee486f9656179c4e58bb914a6295467c886f0ad22b840e6891512052fbe0c281cc938f138439347718a3e2f123b4c1cd05e11a864e387690ee118fe5dc8ae10c7d042e5dc86b902161a823eec81b10421f7254dca51046a2f1428f8a9d15360f945f78e2105f63d5c69b837d086206fc6d188eb109e2edc0b28919174e0bd46ba8bb497df2b845e2851f153a2a6c5de83351a9a15a45da89cb056221146558ba7176d07ce35e81f30e2d2e1e65882de96ff113c59b4b7786fa2cda5a9cf2f17711f363e68bdc969b147c6a44b2b978a147c5954b3789fe08b47754b2b95362efc67783e503d1255641e8954961b15a46034ad18eba2eaa31fc5690c7d2a165df897119dd27de515897113ed29fe5158f0094fb1ff437b4a779ce22eaa3facab70eee1fd2531c57114262402498caf9117624c2083c1071c76248c6128ebe92231304713892312fa382475f4697977a22845aa869714cd0cee488833a90ff125c43f409181222ee2181c4c1060528867ad8e28943f3d6c71549439eb6250a505cf591c55249e64789269407323c7a248439086249a4dfc8431e890ec674883b0934b3a4472a436b86d639a24d0c36b1cd5002e1b5800a819b03347344985819a39aa3d4c0cd0015036606c87a8914b036445247a381b2399a17ec2fd0f45234e17e88d2820f041c3d1498395c6126c23e46cf95c21b3a448c891053925ee6648bbe92e73924776496b9d322f124a8cc7911011e3e07d8d988967380c25941c381f6070a293c0130a4d11063c7844092933dfc5e243f987f2378a492c0fb1291212e5ca8d66905b1bec425882d10510586530816091d73c4c5df45058df2141246ccee9178905561f181bf02a922fe4b68c6882bb18740ae422999522efa0bdc22902f5202e6428bbe89db2d4c4054159821205620a3c14717810bde17b84ec90f733445e14149861a0522437c0c312a1218e1ec8cbc81cb03945da460592d61812202ca55080921165df8a2f18bd1fee0078a628f4f23544df47a591b22d32389c71313011c26174851f1962287a2eccbb71b2230ec2ec47019a263c52367c6c3136e22845aa8a8e8a7b1bec5ee853c8d23236c4b68c308ce7235c50146618cc22efa31fcbb9105e2e1a19dc913067518961768a0a8b6f342c5df433b92e60cea260c10711a5126673887b51b8911fe2f48b7518fd10765bf8bb887272e64611887a86e325745df436385ce16da1a0c6911de10c267fc894d112e2cac51042f19426185c381425398b62ee211dcbb5134203aa00cc0190c2e2ed20decaf90b99064e009823a82c31b64668411998162b4418540e18df61c2453c8bb8818f121c513847e817f064c437406d80ee2ffa017c8eb11f60dfa00ccbbf1f1e031c0de8b9512de28ac2fb8f63117e28540368bbf018e25bc7c785f7037a3d8c5ca8a2b117e038410c8f91178a006466f802e80db260c35389a4805f260c5de84d90d4e0f7c7a140198982031c5df896f1f1e17dc0de8f63172a28ac45f8983177a136450a86a719de15243118bb70c52375c25a8617178a0f7c45d8e6f0c4a024c646830904a60ebc1dc801902c20d8c673806d06810066150845700622fbc1788019005e3c3466a8035023202fc5ef4207831e0a72070c0e112de2efa070c0c7178a121c0de83df177e22ec28f8e6f172a188c314862b145633e41c98f63176e12d400086a7144e0ad407082370f262f3c4498bbc81c303845428a7d18663cd449788ef0bdd07c63698198837b2f1406383df177e22ec7378f8f0c4a030c07180fb0f4a29845ca862312de28ac0708a8503e22efc4b78cef0a921e9406180e3172a) (q (ReplayFast.packedGroup 6 0x415c46745bb812a16ea1c9cb95072502460488bc08d4334a414e453d905e14f22a3c9c30d41068e0d18546833b041c0ce41af835e2f12397cc3117811cae4448bbc8c7f030431f41f383e62ee232ec65d17851c764b7871c81c7038c07d8b96838703d40e14527801e149a28ac0e312490bbe28b82ee89171454245405186be0142384c6bd0e110fb61f68bc281b31c9406c416182c22f0a1eec8bf177d05763cb815c82f70f740bd415982020562392c2fd0f4519d65e18bc1046a3d7222cc04708b119ce39d8ffd0b5e2f2c3e5439f846a3d7204ec39f01390c0e1818e3a8cdf26dc63f82a68bb709ec4a6420191660802276c7db0eee1de212ecf2309d905c6129817116e1080651d892c834304a4430414196ea050412e405d978a01720a7c787189101760d0805d177e176c311851f029e0804763466795fe19ba2edc1a1176e017410041a18cce2efc02e84d7034213ac5df41a19dba06843c388530bb616345b9827c834301745db851f046a068213ec85711ae2efc5768a2b1dba1e1c13e85db16c20d3433e85368bb72d8c554874b14fd13ae28f87468403016428f867303420d742ed417d86ba340a0bbca131ca1017602e8bbf11ae27dc5dc87870cea188c632885512da291202ecbc5177220bc3618c9d15c2135c5df8c75172a2e4c5cc8c070df61cbc023856f04a61d9c39287650e621cac275817d0af61a4414e82b10f3606dc3e48bc509420174100817710321f4c1fa8d0882fb3ccc5de84d7177e05f43c387e711ae0cdc57287ab166113ae5158e4f11ae13945de859b12522f0c6f784eb07d62d343f347c9976e28bc6e647ab913a281c59f417d978a2f0c1f58a3f184605f233acbc503ff32d45db414f83fe053a339c51f1dc5160e2f387c887e72edc31183f28897160c33a827c86133fe45e090571f063e747d78d5d1066112c7fe87ab0ce63eaa0dcc7511e6e37e4779900b17821a2c7fc90571e56356442d81b90f5e3e3418444e98ae2284c48042ef890a13a41e082ee920b1a9c20c48fd95c610da435cdfd0c2e164a3facf231e6e1d4475e4437941210da276cf2b1ab1135e5c684ec8917122c26b477b9af63bba384c6d50fe911463bd84510e11216e5058a9b143d1a566d386951b49112e5e4852108951e4679b8ed10f2121267968f3f120d20ae5e084db088d0e063a883808fc73a1c3fe8e848f4f03f407f844c8f330414084844c8f231d4475d431d83860a72058c0b106391c266e9821a82a3054448246739f1a3e5a309cf2319ae1dfc50f45db978a0924527414f846a053a276ca1109d916fe2ed85bf0f21052e0a8814b11f902760f2809c88bf357482b845e82fb05f44d3414f829e2f12261ca091c1d053e0a787091769053e0a78bc30c26130c5df4613977220bc3618799193a2efc51588bb0f4e2dd4689829d0bce1f22261c14f178622ec3c384c30b123a2c689822289872ed40d08bb684672dd42f38a8483df216c3118e8310aa17a45ba86730c2628445038aef1375053e0a78e4f177d053e0a78bbe83ab20ac42487eb000d053e5de81ef178a28fc5848bbd177220bc57086c3029e327426181d483df235c4ca8c8510d507561f5808114561e1c5db88551a1e17a431181e50fc60bec7a881b103aa34dc45682330e1a07ba112c9ed13ca0892642ca5b1c8127de31489f696132ed42c681a1176d21ae3c38b45172a2c220eac78710aa07946758aa9054e07546898228898732d45da41ef8bd2130c0408a9708b617744358ae5049a07ba0ffcbbf03fe185c5e283eb03d20c824fccb95041227e20ffc1ff1c9e2efa63fc89d151d31e67528b7698d3230c7c0447d9c4e11f20a0cb750281312659887e694f32b7431a41e183c23aaa4d1c49b094224ba3d3c96d0f4d07fe5e2851f177e07fc5e080608e8f090416889a2860b090418241ff977e2f145de8bc3189207fc3c38b75036e0f7c554814114f222ec46b8a2b095624bc15a824b090e1d1a53ccbc51426128414c8a7908e62b8c5dc88e314c62b4c69d41ff978a185c0ff83211a6e37da2e4cae50b910c1618282d105bd317e3da8e8e8e5f2ee43978cc48b9317241534c5b9cee287a625c61703fd202e5de895d101507fe5ca81fe98932efc30b8a2b1036330a1edc35d07b51de63bc87da987f3e8c1db8fa494433cac510419d9cc606743d14c339cc63a923bcc779059d053e0a7814b0e2128865018a2098171aec12941b99ef206e25f6c1ed03a11bce5e283df17d915ce379902b0ae52ff650a8a0091ab23544ca41ff92de07fa513cbb90536289c187441b9782111420d4bd99a6e0a5c5df475995e21d625bbc11f197d26fe4ac810c92d728ac1e148df89f613d45e848b597722b846c98bdd1e9a0a9a44ac44700cd22260498cb891072f14009800f034e25aa405cddb17791e3e24c8e5d130d1cce79589be883b2ee45ee82a70ade1072185c6a7061506be24381af18911b1e5dc882f1ec10ce61248caa84472efc51d8bd883a33bec0e841ff942619ca0f8cf2d0efd05e60bc8b6b01be03ec46f820914be22d457c86c7033105e60f880fb01ea037c10488b51d9e2f0428f800102f207fc11a880b06722eda0ffc0fb01ea00645ca8733177d07c607a8af903e22edc2c6878e83e308d444486dd14be2be445a8b6b155e088c0ff86a703e20fac28f800112d2) (ReplayFast.packedGroup 6 0xcc2e88bc1003a2ed40488657177d044e3278c210a490246277822713162502019cbc5176a00cc29188d718e22efa019c01d00662efc1138bc315f22ed45dc857111762ab45db8307182a235c5098565145633743318739092a155447886e680672ed40488032814b161451584e48123195c5df4033978a2ed4019852311ae31c45df4033803a2f145da8bbd177e180418386e5038206fc5bf401f97861b7457c801e803b2f145de8bb5003a02445ca803281232ed400e884b177100ce1738bc102c6121c02281ab0f4a13bc6b0803301220b340328d2d08ba3d4c46b8a13022627e2048cbc102c60b9c24381ab008a3584019869310a61ecc0488bc30dba2dac6418197035e203c04e867f07ca3b6c05241af8dba214c4148b4706a60a7c13085bc813b16143a940919782058c0d582e7090e078c2e883d7012234845f9401f8f36155200ecbc5177a2ed41f3801f003a2efa00fcbbf1d362f141f3902b035e079c0d68bb50c023de472e8d7911da39945dc87cf1c3a381c3ae877104ba3e047388bab0a46234c06689871cf61fd43a88f371e461de4490893f04f6027436e8a4d037a36441b188c511921f247db801e813b3de472e8d7911da39945dc87cf1c3a381c3ae877104ba3e04738852311a603344c38e7b0fea1d4479b8f230ef2248449f827b1f6e02720f3cbc315f21b741ab8b1e835f2ee45e283e70a461b9418a81af178a0f9c29186e5062a3de43a88f371e4635e44698e5d019a1de44768987124224fc13d8e9b1cf61fd470e8e070eba2ee43e78e650ee209747c0902b16da083457c86dd1a2a065c2d8858b096a30340f38a7e841b39c42918fb7013906be5e18af90dba345477285b0803b06ac29185d11b3a0abc17382d717821ecc1068b6d0356148c2e88d9d05ce0b5c5e08163090e0f5c20a81af1db61a9c01581e314262e2c5c786e118221c3c00e8be71df234c2106cbc3041a1b742f38554918f179c698401f97821a2c7bc8e5d1aba1d447fc8bc11f1a1eac46388971ed620647fe883317aa303c80f898f11961f6c6b787e31d2e007a320c8c106c6341c1148d90813b2f043458f8d20163fe45e08e5d0f563e5c44b87c912ee35747029023181e2f2c7fe8d47013a1f8c6c243e791ae2ed46388bbe86c739744608db5068106a67388e79197e19043b841a5846a13bc1b1898b035206941f38a7091db234c56448d18aca25ca41fc75d1c963afa3d4c8d31c9613022d9cbb71b2230ec06c43898fb6000c7d18d43071216ca3becf811aba3e5c3d44583977e2db42c144ed977220fc16784ed0efa3c1233ac3f507ee19d2437c95907dd1f2e6ae8e050e7725346a388971ffa25fc80790250e751bd61fa83f71d111b6e510845e8ceb16a419545dd945e36aa1f7cb7507dd06e65e181b9177d16261a682a68a3324a417e44eb9b922e72254cbbf12da146221ac6df0869128636b8d12872730b43e8405d977e0e4c02e8bc5036e147c27584a90bd205d45ba82351a1a23d425086db1a2513ae12084ba89532f1428f8bc307d62efc0f4805d178a147c0db8bc3177e0e4c2f483eb147608d42758d0d05f2032c678831509422ae45de8081095113ae02e8c8689530f7472484a8899b182c1904153a0463e5c3a38d4707923ff40a944a99e7a365a250ca3b0c4216240a442239c0a0e1411143f1917a23aa1f7c8bb145618e2117cb2f1f0235747cb822e87731d4450543b38ea23bca0ffc74b1a8e07fa117cd470345007e7918f8d177e3cdc45283271182007c4628d6f045d0e4e5e28cb5176d0c2e398851c84fb3e8c7d283af076e0b92111c97711a107fe3c487ca83473fe41dc409d9ef22ef46a38f6b1f463e946a188c7076621bc462405d80ba393c5df405d978a02745dc8bbf09d601745df8ea1178a07fa0a9cbcb0de901765e1809d17722f1402e8bc10a3e068a04ecbbf013a25bc5ca8e1702a507be19b8b3e82e30c2c4814153978a32d45db409d978a147c0b88bc5013a2efc489805d17820f7c5de8df71a6e3c540a9839282e32f1404e891300ba2f045de81b70942147c239835d07be0a6457188d918462efc2f488550f0e28bc41786fb1d422f0c47683291a6e113c04083ef0bba0fc4299816502e102764898bbf00ba2f045de84d9178a0f7c04e81ef1a6e188c69f817515ea2f0a0f7c51f099902763118bc1177a136404e8d3f171a2e4c311858d04f905d645d8222813b147c5df85e910aa1e1c46b89e1145e2f041ef8c2b013a19d425481ef117628dc741817515de2e344e089cd13750d9e1b683671e2124b67fc87ab118e225c7b583b892532d7c73f45af9ff22f047cb87c91aba16bc7028ffd12fe351c3a58fa50792276c39883771a4d1cee3a5873a924b1cc41e4491786ba300a489cbc5196a2eda476c3df0a3e308c3524303820e2d7c18146f58dea1cc21dccffd0b5d0e9e5de808f07720e9a22fc945165e225c22f48d18e961f2e811873b87921cec39845af9ff22f043e58bd50e761cc41e485af12fe20643459008919f3ff43e548bf9e6e1d4449f488991662f6a276cbb90fb613b4605403d9f5600f242dc8ed20410ff61fe897890670ff480a4819906625e23e5c83320291f267ce8fb08f573e6c4a747a99f363ec23d1c7a9122d002e00589168ef31ea448947778016244a3a5d05713111d1e82b88d08e63)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfc31c88fc841315c450e8c891e36226c5ee86351076210448f8c7d054e098448d8915120104b65da856b041224ca04fcbb7025a027a18ec55917860c745de8bbf12ba2ed42b28ddf0b8b184425a431d977a2efc4ae8559176a377c308895d178605842b288bb06390ece2b886fd076516be3468a7917a508465e188b1042238fa2accbc1177200746f443efa016117a1f3c2650f8a0bd451943b9a0122f0c7d18d430f5e2df42d743838f3e0e0a1a0ce1d0b890cbe1138640861339746bc875d17560cbc5da401d803a147c5e2401d803a2ed45df8309176e235c27b4309803a0c242ac8bb5178a28e422e8bb884472f0c8048222861335e44698e5d019a23b42ac8e9b0676261c73d88bf068208d400e8f371cca38745da8bc11ff2136c79187511bf23bcc5df87af0c023edc6788959178a40ac1ef8a391f1a32cc5dc8e07128a1f3c3ae88970ee209740dc83b90b160fbc69e845f2012174c1848e7107ce23122acc01d1c9e2efa2a3cbb70ab2178c38245258a8e383a1d8ce5d1af223b47328e7911a603344c38bb51d1e0ec4292888a8c830b9c74e46318c2e37d21a0c01d176a1f641a0457d9d1e15f41d845c59772381c3e78ad0838722cc0e145b18c2e2e54525459f90923e021a0c3411789162e2c286dd037a156c0d68d248ab72be436e85b0868300745da89630ab60d0451c455b976e235c770434197722ed400e845d068115562e2821e8a632be45fb4357837e05ea1a0cbc506822f0c57c801d176a1b745df8bc3025614c2122c245117a0d5a298c5510aa90d0600e8bb5141a258c1a0860b146a235c4ff45258d2a36d21a0cbb7068228e2272cad917cd0d068158bc10d160d047bb8e5d1af223b47328bb90f9e3a6c70e8e070eba1dc412e8f8111ae234c06689871cf61e445da8565003a28347fc833b117e09ec5df8f8d19121ebc51585510f563e5c597842b07a22064272900b1c0a408c7fc8bc11f6e153c6a385230ce5139646b86dd096a258426e8ad9053a17f45ab44ad8d960a7224acd1515b10d8e233887286830d045e2409197822ee40f185d101210cbe197810106c50ece37c82c086832ed41a0870b176d0d065df834117862da457c801d12ba2ed451585f70312263424a86111bbd0d065da801d14722ee422e8bc10d163e345df87af1e6e35e44698e5d019a23b44c38e9b1cf639943e78e1d1c0e1d743b88ed1067622fc1d989451ff209741dc8b2f07a23edc6ae8819143a17bc58c870b1b2225746ef902b0ae2235c7468a2b07d6147c26f8c89095a2f748058e052046303c5e58ffd1a8e3e5c7c188c507ce0d047388da71a823a5c71c8631112a06b4272450d86f60df465544e595c618d2256cbbf1176355c28684ac898f2f041eb84ef0eba1e047038d411d2e121c44a44ad99122efc5b6895d12d202946c484b515b217f4781829c88bb22845708f1a84130c5460a401d978a2ed42728209095a2ef422e801d1042209440d8813098d13965df8600898f147c11a84df176a388c71084c71bda0f941fa83f70c4e2f0c6a78af91c220c1c54c81d0895b2ed41048e93177d11761048bb518962efa225c3f91b6a305a20acfff10650b2e2cf848f08f501960d582e709de121c03282ca84132f1400e8209082910865db858d178633745df441580c22efa104cbbd003a082428f823509be2ed46f6837b06fa2efc6558601123228e417a81d0859706ac1738163059634b421043e79c3a35e4703875d17721f3c72e8bab177e2ed43208101065e3644305885d08950ede51588d51426235c39c83e6875f3e8c7d283af076e123a166c8df1dd506a60d482cd18f2310c06c43819e6e0e02104cbc504110f9e2b2886483a32ed45dc85650ae22b8446b8a130b4e1af42ad861103a108265da82090c022efa104ca3911ae00745da8a131772159448e8c6304120a743088297177d079e5378a6a834b24740f340338d16352a00ecbb5177a2f0400e8237082a00cc5e28e230e1a2e647498bbe806710545de8bb500662f145e083e70a3e0692019cbc5082a2ee45e0801d046e235c6708f791cba35e44768e650f9e3a6c70e8e070eba1dc412e8f81176a3c8c46980cd130e39ec3c8833b117e09ec5de84ef1ad60f9c28f8bbf1f1a34dc0198fb70c8a0bec7cb8e71176e189c3e48bab1aba40ac0dc892d014a19044624415803a2c8c5da87a10f3e242c6388bbe86230b9c188435797862be432e401d86ae00745de8bb5178a0f9e11a860d178213bc1ef8d6b177e34dc1904357976a007430688d714262a8c5158bbe859b2ddc0d441e3978213bc5dc848702c617440d582e713160b2c0f180270a62355449584170f7a34b467642618ebe3c843ab420d8dba2be42c6885d0b61079e256829c835f2be436e855482272db457c88bb0dba12d4557401d978a147c5e08bc5003a0f7c5de8bb50066044c68c8e231c41044e5e08bc5003a0f7c5de8bb50226388c71041139ef235e44698e5d019a23b44c38e1d1c0e1d747328bb90f9e3a947388bab07621fd45e08bc5003a0f7c3a88f371e461de4490893f04f62ef45da8e9b1c4208d43b88bbf1f1a34dc12e860101023edc2668f811b223e5c3e48d5d205624b4462864102020cba019cdf71c460dec1be8d37177e235c4de8cab1c6d00765e28bb5003a00cc0d781130cae2efa0d7cbc5177a) (ReplayFast.packedGroup 6 0x1f241e889771f6e028208ac037178a01547c68d91176e39c41d88d7911a6397406688ed130e1de41fd8e650f9e38742638bb510963a6c3b889271472381c1848f2d14062cac5e0801d0c261eac11a891905d60bd466b809f20162efc4b783d709de32cc2b88a130d163fe4815863705323edc4718ae3112e23fc51989770d4e106408a861105a62e144748b2f1aba38148118c0f17963ff46a38f971f0209847bc411592de2ed450982968143402c7fc8bc11f063e5c3e48d5d1c0a408c6078bcb1ffa351c7dc8f6a813f2efc4b78bc107ae13bc11a8cb3109615c4509809f037e070422789171956022c6b8854919dd027e5e083d709de18dc48c829911c60d7c17a8ae311fe28cc3538419084e10a476c8527089d01565e18af9013e2f1402a8039176a284c5e186dd006e2f041ef8a7306f60df46558bbf03d22dd411a801d05322f6411988d7145622ec32d851b1eda33bc1698ead040a15e418a84e4813f2f0c36e8bbf16ea22ec43a409d9f2e0ee46cf87ca80ab01545da80a1177d015602a8bc30dba2dac5e0803709de2f1400e8bb903c6262c0d582e71c5e38d434982d7013e0f8c3e98557013a19fa050cbc3046615940d74055976a1c2c02a40918426083c1084055976a2efc4b780550c1a0c8202acbc517820f7c5e28bb5006e02445db830700aa1bec0d686e480ab2ed400e8bc5006e02442b88bc314262edc1838227182a2a645df896f16d22f04277812d003a2f145db8307023e32ac0508115003a2edc1838bc5023e32ac0508beb176a00dc0488571044e305454c8bc3178213bc0978055178a047c6558bbf10f62ed45e2803701222efc1588bc316d21b6439081cd14621a841078f9117b904b637282d3053231ec77d8ae30b6204b431a412f8116089c5e084ef04a618d405681651dfe0cfc1158265093a124424482eb025e0a4208fcbc1006e0cf45da801d178a02441138bb7060e2a6460a8bbf12de2f0c5b484ef02662f0401b833d00022ed400e8bc501222edc1838227182a2a645e18bbf16d213bc0d68a130ae202b402a81350db21c84518829d0c223bec3258bdd030a047a09ac87b177d04ce37282d30df6284c2b88c7b1df602b42d8812d80aa193208fc8b10426359202acbb50ae2284c5df896f16d22edc530811f1df621c43258bdd012a001454e8055111a14cc5f789fe823f18542e240ad9e76094a048cbc109de2ee404881e3131617441978617172a16dc5db409f978229ec5dc4055813e0154150405f908a0a72020c5df0d9900de5e08bb5177a00dc020805f073e2efc4b384cc80bf01045e28bc3041a00e2020cbc5178200dc1ef8f77177a3fe400e8e5d1af223b473288d3019a261c3bc8e1d176e364405687cf023e17fc7388e7907620fec791884304f62efc7c687af128a40ac53d8e0706823edc44b8133003a2f1401b8bc107be047c1cf8fb71af239742ff8e7114f60d0481584db046a2efc6598bbd0f5e259c7c68f7711a6033447689870ef236445db83b107f63c8c421827b015a2ed42b88a1d1cca39e43458ff90df620d430b858f1a0a025409a88e300be3c9c2e58b8d1726288c56e87ad182e0824511882117262e3442986dd0eb61f7438a89a9008207ec0968872841328841f74135846a125c1ef84db1dfe18dc51982b304c504ce74d8309134a3cb466b8a21045d04b612d8492823f02b43e78d91176e2f1401b8f77177a3fe472e8d7911da399446980cd130e1de470e9009177e3e343d78f231242047c7388e790762210c13d812d1d3628e47038341061226947968cd714423e045978f97085638148158fb70e7504b67bb8d7911a6397406688ed130e1de47918921023e36445db8e710762210c13d8e651cf22f0c36e8bbd176a28345e08037178a0f7c5df87af1f1a402405687cf1ff2007470e86fb106a185c4298d051df61d6c8158a7b1a7a381c1a08fb708be112c510411f9af2234c72e80cd11da261c3bc8f2312422ef401b8bc517822efc3d783df09b608d42658f8d20122f0c05687cf1b222edc7bb8ff9003a399470e8bb5023e134418384fd051e09e425f8e070eba3a942be884304f604b411a8bb707be136c5da88351962185c2c78beb1a0a0254099813504ce2f7c1598298825b3a6c65f8fb71e5628845978d5d1c0a40ac22f873b203640747cb8ac7158a3e04378874d19ad02b65e28bb9176e28e45de8bb50c2e2efc4ac832080732f041ef8bb90e5e32ec056848702c6136c11a81ab05ce329a01bcbbd176a0824305836d176a08243058559003a2f145de831d0ae2287411a8bc106e2136c1eb849710c613fc03b8bbf12be15d44718b1f16222c8c78f8db117ca1554536803700721b2c54e83e706c60a54001812d06890db63028bbf07063ca2104cbbd06e22f0418e868b0ab21f3c7bb8bc51ff239746bc88ed1cca234c06689871c3a2ed45db8d91177e1ebc506884b16da154474d8a39067639ec703875d0ee2249c13d8f231e5628844a68fb7112e40ac1b68bb5178a2ef42ac8371003a2f0418e8bbf176e212c51c8b6d10c60c1c1ab80771a9e14ec0d68cab014204541eb84971dfe08221b6ce710612335c7c08d9f1aba20647c68f971a8e3ff44199023181e2f2c2f78cf1145615944b4858b163e2c8c2568510822b0dbc1b6811484c315c450e88d71456159448082c1121a)) (q (ReplayFast.packedGroup 6 0x261c73d8843031a3cac5018b2b20563e34054408b82062ffc5bd88a91ce1009e5df80831bd23fdc0ba83e5026a3edc01b80d717860e148048d7911a639740328f231d360f4c06680d51c120bf44c38e7b10862f1451c8d8f176a2edc33d83ad031a3cac5018b2b1a3218341cc8315205604cc013818502ca1f6c153834b03163e340d44027976a020c5e28a3907320c5468c860d026605d409a8a131f6e035c26f8d7911a639740328f231d360f4c06680d51c120bf44c38e7b10862edc33d8d8f0e4a0eb40d5902b05ce00dc1318d2d012a022c54185a3054e009c00281eb0436080c3b88e1d1e561d345018b2b1f1a02a20d4cf790db5063670487251cba06a20c5c4f711ca1d020c2c5dd176d05d609a8bb51426020c5e28d190c1a2f647104135976a020c5e28a390e162eda099cbb7145e29d206ac08301aa035e5e28bb51a3218345df8bc507d607a419040d5806e04cc5da8a131786020c5e28d190c1a00dc26f80d5176a020c5e28a390e162eda06ac0d5156e1b545ec84c509920f9406b40d5976a00dc0418bc51a3218341cc831514722efc5708bb7145e035453a82a7113a1b8206cc0d9177d04ce5da845d1779035e313873c81ab17745db40a189363892041cbc50a3e020a04ccc950141020e5da8099026600dc06a8bbd0106137c7118dec81072efc5e18bb9013200dc5708691010503565da845d1771020e5dc858f176a185c509883511ae0c84041818d1435026601b8bb9176a026422e8bbc818f35744a6842d12ee07fa04ccbb50132007426f8bc50266284c06384df180a183406a80d717b235b2063cbb70c162f646f6842081532f0c1c290091e461dfc48386130f56117c44b87af0152088a04ccbb5142604d43058bd9006e04cc5e28099147e2f0c1c28f8d177e40245da81350cf63edc26f8f231af2234c72e8065019a381c17e898712423a6c73d884320562ee426284c90e1a078c1f28ff71b1e031c7958a03165605d457d8e1d0f9e1d343bf89070c261eac22f88970f5e02a424f41758c4e00dc5e28a3f02e902a67bc877c81332ed409a860b14262f6404c8bb5026a137c5e28133006e2ee46f684c509920f941fa83f70c4e2efc05482f51a9e246460a8cab021e022c6b840a997861b7442e860b17722b842b88a2f0bd23b1c0348ec30cd61f7c2fc873f03e502665da81350c16284c5e2803717722b842b8809910e23bf40c28d3706f60df46558bbf145e17a44de854511c616545e18b75015207b432c86a30fc2075c0c58de4830b00dc09a84df026637b426284c907ca189c0bacbb514262ee43058efb1dfa2f0c4db8ae10ae21b8c0d74135976a284c26f8bc5026600dc5dc8ae10ae22edc0ba81e306f60df46558e390a76061406b83f71366074409a8c7283a308146e74175978a2edc7c68bbf1e4635e44698e5d00ca033470382fd130e248474d8e7b108639940ba8e1d0eba2ee43e787711e56280c5958d911f6e137c8158133006e2b845da85711ce20c2430981d105ea04d40d681c1037e1ae42278ded1ada1c345e1900901163fdc1c28f7d071e117a0e8c1d1006d081613b884e83c7137c26285d507ea0fdc0f140a9977e17e42cb80a883f739747038e71114a2ee476b874c835f06bc5dc41e3995606120d7c6ef0d7a169a0c2cd4f0a7505d65da8a13006e2ee45708571036e0c3409a82d31df6235c5318217148e0a9c35e85a6826b0bd441a891882672ed401b8bb9076e2efa097cb231a6504b65df8a3b12ea222208ac175177d020e5da8bb90ae22fb201bcbc5176a284c46b80370b821c2c2908bc109b6128c69b83df046a131201bc12d11ae2ed401b82f1177d00de5db8037022a020c5e24115822a08d401b8bb7061a2f045da8bbd178a047e28f811e825b04545db88d7006e2f045da812d025e18c45df412f978200dc08a8bb7025a2f14041c08319e22efa096cbbd0a4208d41868bb5178a047e50981b70e1a0b4c5ec4115976a284c08a85ef177d045601b8bc5036e2edc1868bb502362e5465686e50c1a0c845df40d992de2db458940c79cba381c17e8e65177203641e58cbf192a031a04ecff90f56225c804809c818f39743b88cbf01432e6c228409f8cd21d0a04ecf810139020e28f8c0480cb03343bc405597ba02b201bc0370a3e2f1201bc055178a2ed400e803700ca15c45098083178213bc1cf823506fa0dec49e8cab013d020e041870b1769020e00e8bc1178a00dc02a808306ae218c5bf837d03822522041c01d178a00dc02a8065176a15c45e084ef1426020c1cf823506fa0dec49e8cab013f2f041eb86370532386c4718ae302b6382c47f8425120901965e083d7092e13bc5dc80651316174406382310fa5020e6c88bb71ce20ec46bc88d31cba033447689870ef20fec73287cf1c3a00dc5e28055098e2ed44258e9b0ee2249c00e8a39177e381c4b783091e5a280c595809f022a08d45db81c1037e113c5e083d7122e32ac0458d710a92020c775900b1d3639c46c88a391c0e0c242778bbf19663e343458ff91cba35e48158f2319ae184c3d5811f08d63edc44a889700063a5c4bb80a1079e341c5158532823f2f0481584fb09ea402c74d8d91176e28e47038f8d177e0f5c34584971ff211e477f848509022bf408f8f231ce239746bc8bb5079e1f8c5cd88d7095613a208fcf831f2e) (ReplayFast.packedGroup 6 0x21ec57185f0818f06b461e40859696217201fcbb917822204570869e800f235c0a4809d16322c7c591801d176a06145dc8bbf000e3444515816f11a212ac2114007977e00740c28bb5177220f45e2818107be047c0a4809d16322c7c5918b211426344400381ad037e0704054816f0a0a00fc0018763151614d40c68ae302ca136422784170b321a9c19e81511956353c518808519963da201fcd11163e00fa003c09d02922e3c5c5801d177e2ed46888a13030a2ee42b8883d178a06041ef8b19163e2c8c5908b110a420a645718ad314c623fc19b86a7018e13640c5861513de0b4c18a8aa90fca320c4b985a717ba04d415386df178607f40b2895302e605fc31b886908c60254003835f13b2113c1d1403f942615c401f88d08317338c0c5418d976a2ee42b8883d07be2f5c26d80ac83172a541534185823e28e45e2418191ae2f040a4809d163e2c8c588801d176a060408f8a39178906065dc883d0ae22b843618f930e2217240c08a6282eb1834190411f976a2efc30040d787d6092a063cbb5107a2ef42e78649177632440b981b519d102760a48521176a2f1404e8a13018e035c386837d06f632ac71c8bd881af2f140638bb51426027474d8f231af2234c06b8e0705fa26143bc83d3177215c400e883d029214845de8f7702ea173c6fd8a5d142e3fe4815860d1c722edc6c88b0f035a3edc1838e1d069e1f3c3ae8bbf1f1a398c3d78a570d1e1e143788e7b1b8e210c510827b129a2cbc44b8d5d0346351c7cb8f8104ba2fac1478552818f00745da80d71782035204ece9b1e4635e446980d71c0e0bf44c2877907a62ed45dc8571003a20f45e281490a4239c424c8e7b1086062c1ef8a13019206346c881850e1a136417d8fb7177e3e341be837b195640ac04e801d02922f1406b852103160f7c0c28bbf09b232cc815870d06fa0dec6558d371f6e06345db8bb514262ee42b8883d01923a6c7918d7911a6381c17e89850ef20f4c24c8e7b1086173c1ca8a5d0c92159c30689ef13ea2c9c0ca8d4d1c3a1f3c09a875d1cc62b8c1258d2b0532107c63681b9158e360a04ecf7904f602745e2818b030a06345db8bb5061a047a04ece1d01aa1f3c3ae819d1a563cac51081a915c6169c0b286bb0d66073456988ff0de21a9c777841919ae3e0404e80831f2e1a2c2138389018d06a67918a2104f640ac14c847b04ba06e4217809c818f402c0634185978a035c0c5818d1b222edc00e8bb514262ee42b8883d01920f7c74d8f231af2234c70382fd130a1de41e984991cf6210c73881490a422ef47bb81850b9e297413d8ff90ace40ac30689f3164e3edc70e8bbf1f1a1f3c09a875d0f5e295c4a28e6315c6225c6958f2b14422cbc6ae81a31a8e3e5c7c0825d19260a6477781ad069e1bc20c6cbb5029214845df88d70c89062e06b801d176a2f0406a4185976a11745de40d7978a28e406b4175977a37ec53340d7976a2f140a48521176e035c46b8645177d035e00e8bb5178a05242908bc1177e1a5c0ba8a3f17862edc5178bb50c16344406b831f0b0e272a0bacbb7177e00747508bc517860fac5e08bb5003a2efc34b8bb70c16284c5ec8e2081af2f0c5db8a2f176a182c509885d063e2dd476180690e5a39b406b4149976a052450988d70a9e2efa0b7c5e10fde34c20a4cbb502923a4c5df415796ea1b74429857680f72be445d8e250da60f94296807a82932ed40a48bbf11ae28ac69189591a6e2ef426c8bc507be35aa0a4c01d176a2f0406a8bb511ae284c2e08bb714722f1209acbb90ae20b041d98f9881e73a845db4055916e223c3538b5900a9035e5da8aab1c1903564aa8bb881932ed42e185f4815303cc5dc401d803a147c5e240a180663fda045c8c91c85020e43b87c880cb1ff45d6405197862adc6be40279786214c36e8af90cfd0076013801d177a393c5df401d803a009c5da8a130c2e014426f8e231bd901465ca835b12de2efa00ecbbf01062f140d582e717862ed40138617142600dc1688c55062a02a40458bb7026619dc06480d501062f140d582e7004e02a4182801d11b22f0c01b8bb505a2315418a8617011604cc06489b7176e19dc517869100ca284c26f80a1035631541738005116217ac02889b30c4e09cc507815681430a9c36980a10c2e2f0c4128821080a3a02050c2f11e2a27ec380871d12e214bc358827301422ce46048d63101a02542328bb481ab2ef44ac8575104a20842aa8f291396101428a8a8118d605946f840a981aa06ac1688c55062a2ed430b803709be02a41868bb7184a04cc517814917862dd43a7879b0dba19dc49140d59c9e2ef2054cbc3006e1a445da879b145202a406a8b75176a284c01b8813104228f42028c0902de260206ac2f10ed2074c20240a9978600dc348879b14521b7400e8b75176a185c50980a905e21da40e98a550d5a065c0348ecb054e02542b6875b0be502a65e186910f3628a436e8b7503562ed430b8a13102620840cb80a9136e0a9c43f889d00d237fc37589ca81532ed42b6875b10e1022e17382d10ff101960138bbf176a284c5ca85ee804f020c0138bbd178a34646788bbe804f020c06b8bc5147210845df80270fc63a6c6bc8e5d01060b9c5e28a391b1e2ed45db867b01aa38241d6808b1182035c01b8de91fee04d47db88d300ca3c8c1e980cd05fa))) (q (q (ReplayFast.packedGroup 6 0x1d447918e1d0f6a39c40058e9b07a63cdc49f87a907be2ef426c878d1ef23fe47db8bb91c0e1f3c282897d107e07f44c2878f1ca6032c73d8cbf0fea2f1c0e98e5f044e225c7cb8d5d12ee381402581eb0a3a15cc80f8baf1a8e23a461f83e2819305bc36e8af9117613740648c0c833b2c645e083df177a136458f8f2300ba38743da8e7100162e5474d83d30f1a2e3c5c58cad0a463de47fc8fb71bd22ee470387cf0a0a0c8c73f89850f1e39ec42181131786402c3458bbf1f1a05bc12681ad03fa30ec065819d1b220ee465f8a2103a6225c4bb821901063e5c6ae8e05009607ac28e8573203e2ebc6a388e9187e0f8a126cb190f1a2f042918b95195a2e2c5c78b1f02262f0c5df816f1bd22ee41ef86370532238c1af835d15c60ca468683151b662e9c12643e38a560c5418083131b662f7c223838e84331ed473883b9197e2efc5dc87cf1c0e3c8c70e825f1dde35ec2b8883d1a2228ac2b284b30d4e08645ee80ac833b1e345df816f177221742f48a2f1bb208a430387eb0fe20cdc5ee85810ade16ac342834d033a31dc1cb41fd977e1e345c78b8b195a2edc42e85e9145e2d2c6ec88eb1e720cdc4fa89e9185a07f459f424d977e1e345c78b8b195a2edc2f48a2f1bb223ac79c833713d21aaa089c05d178237a45dc8bbf1d422edc5de84d9174e06b40e081bf089e2efc36e8a2b030a17dc330812b1176044c0de824d12e62d9c2bc8d9b07522aec42689d8823307040df844f035a017470e8e07019630ec36e8bb90f9e2f041ef84d91d3639c47778d7b107a08d42958ed91aee109c2a48119067a05fa1e8c2ed035605043f686d116c61dca1e7cbbf1456235c5b6878d02de06240c288bb09ba044c064c663158203242d043cb8dba2efc0c283ad875a21ea1dcc9111c3a2ee470387cf1d7e394a1dbc3231cfe394c75f82e9125624646c743b3977a258c78c81cd1a390ec60c283ad825612d215aca2b15d222ec15a84ab053224ba1cfc0cb05f21d245db439997822b8448e85fb186d08fe4b18c50847b08f411f87d2872b15bc2d5438996da1f5c79e436f95b21c5a1b6cc2d0a010d8e50485ee86b30b9c0d58b8707310d5e5b78a2105d50cbe12f81f101060c760eb820c84270ff4109421183da084428e430d85ce06ac48c430b9e6e3b4413b430990be13e2182d01f0142216a181ccbf167a0a52178c3e514a229ca175cb2f041908ce5d7823285a7214c57c8546814302847fc42cb84121dda160c2050eed0ace4d08776841308244d04205840a268214acc3316ee29dc4d24227965e020c3d78226852328b442c428f89c62aba13dcb591f510626515818884ef1d440e8422b9e6e3984115416182c22eda132c69109d5024604882a684c30f6454b425f83e231a212ec3ff0822131212dccb708a9095672b8f370b3d090e4048ac10ded08ce80f857283ff012c0ff8924845f372c655422b8ea2316a113cf791cbd088e57282a70da21fa2106cd5d085a25dc0f6820d0a39084e02581ff061508463988baf0405075e7c681d6841f30cc2be408b9a8a022a106ce0500961cc2104c8d30a3223b2102c911098211f2101d025191507fe81187468097408c6454049809601220f9cfff201d07b6815874a83d740ac46641e39de61eaa0ebc9430f55074e13d87aa83a33bcc4a241b9928625120dace630f0906ce4618a1e835f230c7c141a99f762ed20a0ca7b0281068e1658bc4833b16bc5dc40ad994202b203dc07b1785055e3c38156832b313433a418d8bba2eda0c5c5d9176e364461d8724806f06cc01b418584662efa06fc0df0c7d060619d88be82ff06fc6558d4f032505de59a8b5b166505d6724816e8117022c14e41739a72132c12f82d882d7372436541618b0e0c7a0a9c7610eca1f320a4c30311d9001e11a800682832f1424381ab08f6126c53f41359786402c34589771c0a3e340a9411f942617ba064c84d0281031e46b817681532f140d5894880a3148c028409d99a625ca045c6d70c8502160da86d71f6501565de8b430f8101461eb8a7a803b351c7b9808a800f05242908007003a2e545e28bbf176a393c5de8e230e1900760a4800718ea2e545da8a13178200745df86970a4201445ec84df0989014600e8bb51782001c0a48bc518ea284c02a86c107ca0fac5e18ab711022f646c0862700a1015600381490a4200745da8b9518ea2f1402a8bbf010a388c3864085976a284c4188bbd0b9e29744ac816b1772175c633405597822efc02a8bb5003a05240038c75178615ec04280c11d0102165e1857b0d22300202acbb5000e388c00e800702922e542908bc1176a2efc34b84df1bd9001e0038149013a2c6458f8b211622148400e8bb5178a02145dc883d0ae2031c1ef8a1317162e3c064870b176e0c1c09a860d1c72129c0d681c10152047c26c844f177e2f845e1816100a904d65da8a13052e2efa02ac1cd177e2ee42b889ef0c2a0a7402a8cca823f2ed40548a1317722ef4301818d0b9e226c3b287610f9a3242063c01d176a02145e080d4810b001c0a48521178a06ac04e8b21176a2efc5098e39052d00fe1218948800f052404e8b19163e2c8c5908b110a4200745da8bc5000e1fb45df803f15120c540ba8a8c807f2ee441e85710d760d6401f8bbd010a2edc06383df17721aec2b8883d04aa035436885a71b06) (ReplayFast.packedGroup 6 0xee474788430f5e3ddc504895902aa28842ed8ff91f6e235c57c886f145622ec7568259041a3e34597415596ea1ed465f8e9b1be6204c76e88250e2a05bc3df87c30a6a2a02033cf2300ba38743da8e710016381c1918bb90f9e39fc4c2878f1242148c00e8ff917823edc0338bbf1f1a25643d7817b1786402c345875111ae393c6788a2b1d3639ec4218155177e0f7c26c806f053218dc2408ae906be0d7419486a50996020416a8391071a13ec27a8b0505ca1b441b38b63176d055679b8df902aa2f1c11a8cbf0e1a0ee41bd837d1b1e32ac5d3417b803a2efc5e0806707be148c7508bb71c9e0ab20aac1b918b60baa033cf2300ba38743da8e710016381c1918bb90f9e39fc4c2878f1242148c00e8a091ff22f047db8b95195a2e2c5c78e9b1cf6210c58f8b190a0a2efc7c681fd0f5e046461d8d91077232fc3998155177e1e340b784b100ce2ee42828bbf11ae17dc0c2812b131a1a82033cbc317822ee406584d91412235c2958ba7062a07040df8db3089e23f45a084471616000c0be806682ab3cdc1e7830b0ea2235c62c8bc71786402c44b8c5b026e1a2c4bb8b2f1af635747778e05118a012c0d781eb1f2e14746a38232826f34442b28eaf112612ca064c8d71456032208cc5c716da1e345048383145e17a40e68de51a62224c0f740e18fda0ba44a340518bce03da00ecbc5177a2f0402e8523003a014446b80e118ea2e546fb83df048234dc6a482fb177e2f0c31388bb062e2be40cc8e010d8d038600e8137003a014429180e11786046209bc6e9176d04665e08bbd09b2090473a837b06fa32ac04740e587ae23a461f83af1f1503862c68cdd177d01465df801d177a2f04177852300a237dc26c83df048234dc1bd837d1a9213f417d84d119562f0c313829909020394658881b026e2f046f4805d0d8e0f7c0708bb90c4e24cc08c4137976e0c1c0928beb0a9233ba08cc22902ad03965e083df04822ef46fb837b06fa32ac17d828b1a19023e0bd89ce80a3065c5ca8523003a32b40aa8cad172a00745de8bc105de148c02e805107ae2ee4376808f01ca06b40e08119176e032c1e3819d05020a141418b8117d60d1c09b843e833b01745dc8119176e032c376808f1ce60d3c0984155833a2f045b683d702aa125c0a18bb910ba17a451788eb117a10f42248d830dd23ce417c8e44833b1ba45db419787962f0a0aac30705160a1c5db83f11881050e17681ab14f6220c34d83e10b5104c636e8b6d145604ac57c88bb030a06f425a828e82331e3442e847f145e24cc1c440e58c6e08f4686408f8f1a0c541838bb7095211fc2f48a2f185a2ae41c4401d811e235c0ce8523177e28ac0728bbf17820f7c5de8523003a08d4040401d9782023c5df8a2b1f1a235c0ce83df177a13642918fb7003a04644098c751dba214c3c388251552050453f84ab17723184331855f0a6e22b4459856f0ec614d47a186350d660cf4117824a823334e408c40e597862dd455688bb176e198c35480e5065d04665e083df177a08d41748eb3018b143416a401d9176198c35480e5155a2edc06586dd018a3fe479b87511e46017470e87b51ce2002c5568d91040a24443c78921127e3de474d8e7b0fea074c44b8bb717821a2c5de83b9197e2f1c72f82271f2e357440c81ed0a3a1cc402588cf003a231408c8ba681cb1e1c38a40c585da06ac6518330811f2efc5e083df177a1364291808f10fa02045ba837b06fa091c5e183391291023e791805d1c3a1ed4738800b033a2f046f48e0706462ee43e78e7f130a1e3c4908fb71f1a2efc2918f79177a3fe40478f2300ba38743da8e71001606745e08de91c0e0c8c5dc87cf1cfe26143c789211f6e3e345df83df177a136417785231ef23fe4345806f0c6e0a64471835f06ba2b8c2408699065234dc22782fb02aa13d427d814301ca204c63a8edd171a1e1c5c9897b071e05bc0928219201603145df828d0452093423140c59b220ee462f884316de08345978a2104fa305a047cbc320121b747508bb71b2230ec1dc8c5f10860cbc76e88530df62e343c38b931d3e065c38a85490fe61fac3f88337059e2dbc1c58b2f041a2af41bb82590262124c04781210eb6281c43089d101890e2e1918e7f130a1e3c62f87b51ce23de45de8f23144208d460b827d0e190d965e0901b203a2b142008f42859f1f6c1678af1168d0cbe5e083df177a0ab65d38235038206fc538427d914e388c6bd424d82ca107210cc7870df6214c6588ea1084e169438a8549066e2fac0b88a63055a011c4c840e5977a2f041ef806f0c6e0d7c1ae832905f613d41778299090213ec0a184d90d3234dc471868b1e46017470e87b51ce2002c6f48e0706462ee43e78e7f130a1e3c4908f791ff23edc74d8e7b10860edc65f8a2103a6039448c827d165e083480586dd1d4200d2072c3231cfe26143c78e7b1e461ccc7bc8a210f6a39c4005892110863edc5db8d8f1d4226f48058d7b1dde0cba037c1c1037e113c1ed86a4806b032c6f48bb907be1364177863705320d7c1ae8ae309021a64194837d089e343403782fb14a60c4c6bb88df09ea10c40928549078a0efc231803502ca0d942d38d7507aa011c1c580e4833b148c5e08b950f1a0f7c58c8bbf02de0f445e0805d17162e3c0ce8523172a2c7c58c83cf17861a2c8058f8d177e)) (q (ReplayFast.packedGroup 6 0x39c401a8d91040a24443c78bb7019600cc7fb8bbf178a007457086c302363edc1538c5d0fb6227405a801d054e2efc0198ae10d860d2c0858060816b2f0c80583eb1f1a02d457086c316aa28244ac84670d7e30e44f68372816b3de405a8b8d172608d404081ef13ca27b44f58a231872299410b8b3f169e011c4a5868d09260ba40ea812901d107be153889d0fb6317457087cf11c23e347918e1d001624846c88911176e032c61d8bc51f6e285464f89e7142630a46bd89031eaa011c7298e8f02fa305c45384531c0d078e5de8219086d074e69b896a8373091c1248bc3178a25241f68338821b178408280fd1d421b743488b7502ae2edc6bb816f01962fd411b8e491ce62c3201acbbf178a0074570811b1d422f0c1f58035021a04042b7853d055904365df8ea1145e00d45e28bc307d617ec08d82a7021a20840a280810492091c163894911ae163429b419d95c21b0c3628c070e2e06b4529415f978a125c1f58249048e183c05481ad0e2d051667584a1045103de124824701ed04365e2811b055900d65df803513d210ca01ac05d003a2efc0198f8d006a3de470e8d8f040a24443c78ea10bd221745178ff70f6a39c4570811b1e463edc0ce8c5d0fb606e405a40f7858e183a05ace1d001624848058bc51d3634e473d817d00a332fc11a86c5077100d62f4885d145e2b843618b55141222844ac819d042a19b2019cbbf178a007457086c302360f7c07b80351786046c5df8bc507be13640198051003a178426c8bc507be046c42e815f11ae163457680b5045e31d45c68821172605140b78b610cf901465db8051104205bc11a8cb280a32f141ef82ac8067046c00e8bbf178a0f7c57086c3028208cc02e801d178a0f7c08d8bbf028200d48058ae10d8600cc0288a071422279c0e98825172610745a981ef045101465e283df0236050457080511026209429a88e080a30ab45e24033823604347bc8bc507be050406a8d7b1c0e3e3401987b503723a6c02889e90865014670e8209064625f43c787cf1ce21d747298e8f1e4632fc399800b1242210c2268a2103c6363c2f4885d145e2b8408d819d0fb63c8c7db8cbf144201447388f2304be3bbc6d38da511ae1a1c5f14233976e032c0e98813104a313c29a81fe81ef2ef44b28b5501ed08be1568bc4816b217451785e1023610cc34e89f3016a08d4659415f89b22f141ef849700de11cc23d835f06ba103c34c844f0652057c23186df16c508665aa8a0911423c5a0ffc8d703ef34045f141ef96c21a320e9cbc507be0ab20dec4d9178a125c037847311c60d7c1ae837f1a6e1a620dcc5e9182506762b7858115d6326c480410d95c210da01acbbf003a2b84348810d177e3a845db8b750dba2f141ef801d023613640c28141033a065c01a8af914fd067600e8061177d065e2bd879b01be26020c7c2ad176d00d60378034830b3a845db8b750dba03f4082816f0bc2055c11b81f71aee143468640f7941222844ac8c67133e03dc2b7876302820dba086cbbd12ca28244508ad906f219444c04051965e3e5c6ae8d47085a0ff43c481fe803b046c00e8051177e061400e8bbf023604340288bc5026e1b1c0c7811b003a01440868bbf178a04dc02e86c702f6256450488d717e2046c0d682e90d35063e3748bb6830b2ee409b8bc482f721745f341558d8e032c18382410a7639cc0d6834e821b00745df805102aa04345e2415597722f1409bce4f19e21892086c01d177e393c00e8bbf12b20144504810d17162e3c46b8c5902aa01440bd801d14122efc4ac8051021a2d2446b8137131a03620bdc6e9176d0556405856f0c6605542c287630ade24e42d586830d0a19542ce83ab016905563748bb6826f267c7cf410d92b228245e083df0482235c515810d1456235c12083df12b237dc17d826106fa0dec2818bc31956272415a8466821b04342c28939126217fc5e1410d84b60432095ca2b11ae282443788bb15f23ab45a0411984820f7c6fb82fb06fa0dec1458f4681ef282446d88931da501460288bc480cf063c07b405180a2148c00e8a0911ae2efc4ac839f1c9e3462028c05d1c3a1ed4738801d1ff22f045dc8e0700ce3ddc0aa8b95195a2e2c5c78e9b00a22f0c805868b177e04645db8d9118760ee465f8f8d11ae282462c8fb71e461ed4738800b06461f3c73f89850f1e24845ca8e9b1cf6210c3d78a210bb6225c4bb8cad17162e3c08c8d91165e3574702804b163e07ac28281370a3a35ec2b98eef203e07c46348c4480a305543c68067177200745048b6b0dda2efc46b896915f228ac45d812b1d5a0a74028880a82ab019c7bb8f2300ba38743da8e710016381c1918bb90f9e39fc4c2878f124200747fc8bc11f6e2efc4ac87af030a00745df87af12b2019c7bb8f2300ba38743da8e710016381c1918bb90f9e39fc4c2878f124228247fc8bc11f6e3a845db8d9118760ee4747884302aa28842ed889702f6402434588d715f221bc7278a2b11763ab474d8b411b062a4c4b081971a2223420cbcd7b1dde07c46348d9f1aba20640f6851d0e62012c4678d471f1a3e5a0c2cbc320161a2c7278e9b1cf6061465f8f8d02f9061670e8e0706462ee43e78e7f1ca60ee43ae8d91099a35ea0bec84306ad05ee7918e1d0f6a39c40058e0706462ee43e78e7f130a1e3c4908ea11b22) (ReplayFast.packedGroup 6 0x46c1f2807b18ea2084063807b1042206c63a83e5178a00cc5dc848b0356007408d8299027e32c424180c9092e03dc17d8bbf0c4e13ec27a816f01362edc171812514820272064c07b17262094410881b171a31d400e8bc30dba29545df8b750f361f9c0b789cb039a0cdc2b182a71d2a22c41a18af1139a053a063c0c9177e0b44219823505be0bec1718081062613d40d1816f024e0efc53f824b018e347a064c061177d02760638d1e813713d427d8627177e2f140d586af06be32c41ae8899092e03dc47182990906122c17685e919d60a3422d86d70136049408783330152213c0ec8cfd1321026e5df8a2f036205840a2407b978a00cc5dc801d023601ec0858d391a3101ee00e8061177d014674d8050806b39c470e8e0701aa1dea019c01d15c21b0c08d8bc5006603fc0818035177e01ec6568b8b171e2d1404d8119019201ec5ca80350236040400e807b162e2c745df80330bf626642f2809c8203315c5db40c9974a1fdc0648acb159e235451588d70ebe17ec266858d1b92040436585e50c3a0db460f8a071b86219c08640c9976e032204ec109020603fc42e822281372efc00e807b006600d404d809c82872b844cc8ad90ad21ae2086cf6f0d12347c332410182d60a7204ecbc3172a2f1408d8b1f1646090406484ff0d962edc2fd88d50b1a30b414e82b112ca179429c8d3500ee0c547a3409b8ebe1b0c08180ff136e1b4c37b8805168a2b845288a8f04861a443768b8f171632b45ca8bc502362c8c0648bb7145e2ab47bd8c2d0286179410f889f01361ee41278c0717a623cc161407b977e00d400e803317662f14570811b1f6e090404e8ff70192363c0808035013a36e45de811b04822efc00e8033178a28fc03d4101978628fc5de8b55114222ac7278bc504822f0c51f8bbd0f5e3ddc1f584ff2016017470e82c1040a24443e78f231d3634e41e986251c0e3afc0da8e7b10863e345b7820d165e05cc3fa828705fd03267008154813b00d45df801d0066046c04e85ff1785027608180ff15c202745e283df04822a5c03d409d977a259450488a10d9e0de44e5403580662f1400e8ae102361fb43688035172a1e341748bbf16da36cc5b187e1062a2edc2f38bf50196251c16c81ad03821ae42b4899912e62a9201ac05d00661d7c00e8e6d2016360c70e87e31ce2002c5d98bc515c21f3c08d8f231f6e2efc76e8e9b1a720f4c05a8e0701aa0c8c6bd897d04121d743c78e5318be32fc04e811b178a00cc5df8edd0ebe00747368bc307d600d45e282ad176d02765de8f7712ca2d5450488a112b21ebc707837913be027436887ed135a26ac78587e1062a1ec4064409d813a29a47fb8f8d02f9032640e8d92816b08d436240358da22d8c11a80808067046c01980c9172a315c064801d0d862d1405a8035021a2eda05ac03301922e5408d8c57003a00cc0648035177e02d46568b4514922e545db8a2f0bbe2f145e183d702362c6426c88071aa61a7403b837d05d20c546558512816b2e5408d8691016a315c5db40b582ba3dea01ac033178a007408d8bbf016a00d2074c4970c1d02d608080b5048100d608d801d006603245ca8035177e2d146568ae10d860a9c44e8f930d7e19b458b8a5b064a15a461b80e90bca315c5db411992ca0eca01ac0c9172a046c5df8bc5003a00cc01a8bc307ae050457086c3023215bc3b18c070e2e0bd40d6869b01960be45db8a2f0b020c7a08cc11b006603245df8cad172a0a9c08c819d96da08a208ccc57176d00d65a28b95178a2b84361811b14a21a4433782410ade1d8c0ce803501960be40a18bb70e2e28bc7bd81ad0bca343418a8ab8819300cc00e811b1f6e032407e81050bda0754064810501fa00cc5e2801d02362efc10c8bbd048228fc5e18157023107567fb8bbf04322ef47bc8f8d178a090451f8bc3070a40243ed805d0f9e3c8c70e81571d3607541fa83f70b52189470380d5064635ec4be820905961d741e981b51cf605f46e38d8f011238b20eacbc504820bec1458d0d038206fc7ab415f9a2616fc4c040c98066032400e41298ade3c92074c533044a3592064c241178a046c5df80b50202032408d8bc504822efc51f806081932ef45aa8a09137d02d657082a717ba15bc29e819d01960be45db885d031900ce019878d016a2efc5b6816e816b00740198bbf016a1d8c2b78b95178a046c0748b1f16da2e543c6801d171e2e2c5e28ae10d86046c75080c9176e032c0ce815f00c103a65e1812901d22b8458f87f70ec615bc5b6891d168a2e3c5c58cad172a2f14361811b073228bc42e85e90b02187440381fd0ce209b4065834d033a095c0af8a7e82532edc0658235033904360ae839881d32b843b186c30ade046c5e283df02821c5c37e81ad180e0bd448e8b9501d206b43b1856f16da2e5408d8ea116c62f0c39b81fd14fe057c48c40e9976e032c48c82d701d21b7468a898081d32f0c0af8a7f11aa1cdc24a40b5803a0a9c0198ae1177e02d46568b6d045102d65db80cb11ae07dc581403591ae12ac26e89e5120100ce00e8ae1177e078c5df8bc5003a046c019810d17860fac01a811b0bf62f145e183eb0bc208d4040816f07ba392201acbb7046a02040b78787055900ce5e2801d15c2046c01a8bb7019600cc080856f0ec614f411a819c80673c8c02e8e1d0f6a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee2037cbb914b21e345b6816f0f4e1e642268ae5118e050a02ccbc500de09045df8059003a147c052870d1a6e0dec1be8f1519561ffc5db40a580de035c06a8bbf00b20b4400e8bc10d2215ec67c80a505da38045db8f15145e1c042c38971160e2374383899d02cd0296348857b19f2135c5dc80df0df620bc5708d131bde057c5a980a50fa2265c45a8dd50e3e11b206ac06f1786035c5e240a59772037c5a9882f1bde1ca4414406f80b22efc00e8edd00de3a7c2f080d5014a2f1428f8100814b017400e8bbf00b201bc06a84d91e4638743da8e7100163a846c8820512221e3c4908bb718763b7474f85e10a921b74429878705a22ee4703819707721f3c5e289971ff23a3c28f83df0c2e35ec7c688a7182e029446b805d003a01640378bb9178a147c37d8bbf01aa3a7c2f086dd0522214c76e8a2b06a613743b281bd140e28440a740a5a01203940928a0506ca02940908299057e2faa072cf230df62f147db8e4f15f217347bc87db02f903565ba87870e2a1b74148879b10a63b745e0869109ae15ec51481cd130233e475887030ac61eec3db8a0702ae053c44e8adb1b6d01be02c88530f0e2efc76e801d178a147c06a84d900de01140808aa91a7e21f2037cbc301aa3e345df805d00b21e1c4298bc507d61d44177868b0a3e402c70e87b51ce2002c168801d1e463edc5dc8e070f9e1bec4178997064639fc6d0886b0c2e26843c78bb71b22394c6bd89211876229c7478c1710861ccc0378bb900b2007437d878710a6265c314862b177e3b741688c4f15c215bc5a9813703fd01be7fc8111178e3cdc11a8e4f00de18dc17d8f7906be0d7417084fb01ca05f2088cbc518b6089c18e40d5803a01645e18bc501aa0fac5e28045022103565e0900b00ba38743da8e71001601644298787177e3b7400e8f231772381c06a80df189e1f3c37d882f132e2b841918d7b0ade39fc6d0862916a608243c78bb71b22062c4908c3b1d1e229c60b81371f1a3c8c3ed8ff717822f147db8c5d02fa393c7bc413797862f141f5851f10a61e1c08285e10fde2aa422087e708d2116c04086df0e461c840dc81cd0b35044669f8e2080b32efc00e805909b204441208bc50a3e0f7c6b58d3706f60df46558d0d060e2edc51787d105f20312088cbbf02223a845e28bb7019601641ef80c4824b147c80d901d04b22b1c0c24119945e0e4a088cbc500b22f0c1ec8d39018900d65dc87cf176e364461d803481ef2ee43ed84ed1596360a02ccbbf17822f1402c80d700c101665df80f700b22ab45db80cb178a147c05a811080b32efc5e08bc500b2035c0304059977e03dc7508bb701962f0428f811100b206ac3628195048e0924064806082233a6c02e8e1d177e03dc7508d91040a24443c78e7b1e4639c43da8bb70196147c028873300160f4c4218c3b17823fdc7db8bb91c0e03543e78db91af63bbc7bc81f10366097c0eb808301e60fac0c7410d9456235c504810b92b2280207bcd3917862f141f580c58a3e0ba47108235018903a62fd8bb705d2255a06bc3eb169901ee28f8e21046a1bd2019ccab05a900765df8bc500f600cc5dc811b003a04dc5de401d977e2f1403d80331772046c00e8b950c4a032c17c8432803b2efc5e2807b00662ee400e811b01ae09047008bc3176e2ab40748c7510362084658857b01ee042c08685a3023601ec5e28033177203a41768241035632c416f828b05f504365db8a2f05620ccc09e8980821728bc17682af00860d7c4c0899115aa17942c88f9481ef15ec33b871281d3046c0198bb900f62f140d582410c4a3434068819505160bea06bc241147d03260748bc4813b2edc51a8ed48137137c11a8dec80f700cc5dc801d00f62efc5de8a0911422d5470789c312b208645e281ab023602745e281ab0236026c76e878d1632032204ec0f715c62b6c56f80d7178a06ac176811b05320fac1fa83f7178616a436e8ea116ea0b5c04e8bb70fca01645988b930329035e53f80d700c104065e283df028103de5de88a114122d5446b8ed281e72f145e19009070a083204ec11b046e2084362407b80662ee45e281ab003a046c03d8b950f1a2c6404e80c9177e05bc46a8a7f18c228e4070cbb71d8e0e0c61640c98da22a2407080c790ba374204ec11b00662ee45e281ab00f62e5458c8b1f0f1a00745c78b8b195a0bb45df816f013a1abc471835f06ba0ca4289832b12320c5417c839f176e06344f285e90c0d02763c6805d02de2f140d58f85027e23641768bc30dba3a844ee8bb70196246402c8bf505ae251c1958247049235dc3f5833706ba183c6378daf0cba05344e98111136226b4430407b80662ee408d807b177e026e5e28edd016a032c064407b978a00cc5dc848b0356007408d807b018e0fac04d88d7177e28ac04e8c75171a206c410882517260b442198d5b046a0bec04082e309f613d40b781a314fe12ac15e8c6115e6198c59885371166116c6d48b28813b007404d811b00662f145dc8bbf013a34e468c409d9456235c348818916ea05d426e409b978a031c1f580331772122c0d582ed003a046c3578299027e0d7c1ae848306520bec5df862709f613d40798c7510362084658809b02de22645db8301024a290404e40f386562464064c0f31a71031e00e8061177d01ee5e280331772122c0d582ed003a) (ReplayFast.packedGroup 6 0x2fdc7ba41718b1a2efc5ba85311e3905be18a88570a5505ae4db8bdd054e1b4c53e4167862a206c295414b8ec6052c23040d59f0e035206ccbe7191203620b1c6d10ffa1f92004cbb90df615bc05283970e36260c249800882bf30cc04c415d8c4e2dd45b6893d1785055e5de8627196624f42708bc111420aea0aac6fb00722f1205ec071017202f45e8409795c224cc04b414f800e002c1748846829b35cc06441478016001a083cb6d177d038e0b280e2806b041c70e87cf006905165708619027d049e509823a81e3049c1df80f08287235c4b18a0917e1050628b82f682771f8c09d413d8462385200ecae11272007204cce5d1d1e02642be413797822284548412d9cba13040668911130e38745dc8e070f9e3afc107412996da2efa090c7a30ef21ed472e80cc81d7023409080ea824b2f045dc85d1144d047e26d8cd882272f047fb8bb3022503ce2c684ab01e6377208ec9591e0d01ae70e806a823318ac2af406380c6113a089c9771c0a07b4089411783d615cc088411380961cc4088c3c902360b12080cbb70c4625ea07bc4670d060eaa072c4430c0d02865e287890141035606a8478811f2efc5db80e5116623aa01ec03d011d036650488d7022d02165df8bb70866021409686f9185902165df896f16da2edc2948433025a217406c817b0452021461640f38ec60e52050c0f312fe028410840f384262f12076c67d0b1103a65b68a2b12de22b406f85831c05039675b8bb681bf22b467b40d79412140206ac49b18f902d62b08908807f282446b803e811f2f1420a81f312fe080c0f5851d060a15ca037c0890b46090428f8e2d002e29c2035cbb91c0e2a7a033cb6f1d8a03ca02eca2b132501662f087de80a33abc6fa403f95c214dc255801d8ade2422005cbbf00162ef400e810c806b3afc14a402f9782121c0b1806b1721002e5df8059001625bc00e802f003228ac3e8402f805e2efc02c800b12de00745e2804514561f42017cbc5177e01640058d0f176e00d40178bc309fe0224120851f0a7201dc716402f80b22ee4005882f0df61e4c5df896f003a2f043618ae101be313c38c803f059225bc5ad8b1b1baa00bc0a3403f9e9618a451587d0806b2f0c04982e9177e016400586c70f262db44298aa9003a2ee441785930c5618a44b78f4b17820f6426c884b0df6343c5db82d111ae28ac2f783c3095626746bf8031088a2254571817080172f1402c8bbf003a147c01a808f177e01640058b6912de00745dc86ed016a00d4120800b0a3e0144005805917721bb402e8797039a00745df851f006a019c5e084d9048225bc3748e75176e01dc1be8d0b0bf6221c65582f9199623e447d8a5300de00fa028c05118ae2eda05ac18902f2235c1aa820719dd023e3128e0101070be46858bb680df05942d3406781d2099202ec00b006a090428f805d001601645df801d173a2f041ef896f09b22ee437680350482147c3748e75176e01dc1be8d0b145e17ec6178cab007e0be430e8ccb11b60a64529816514022b8c47d85a680bb014462b8bb680a301645dc86ed0a3e2efc5b4896f003a342c51785fb185e0be430e8d951996000446d8a5f116e223c2a485df0caa197c443887917ba0ccc47c88fb11de32ac2d58a530d3e09ea01acbbf00b2002c00e8ea1176e032c01a8bb90dda014428f800b00b22efc00e878d173a3a845db80cb16d200d45dc82c912de0d8c1d88309022501465b4878d02de06240bc88d714560d5414e806709b9002e5e2801d177e016402e80510016342c17c86250a3d017600586e9176d014602c801d177e01440058bc30a3e090427f805d09b239d403b837d1956023a02ecd0b0c3a2ee42fd8a2f059225bc5e08b450d862b844cc8951186e275427887950df21b2c7a58177014a2d94153805d11ae17bc2c68a0711f62bb42738c0680bb177c5b287950df2190c3618bc307d616d455088bd159a21b432988390ec2214450c405180161ba45db400b977e016400e800b00a2342c17c803480a3002c5db80cb006b147c05a400b978600d402c878d177e2db40b7896f003a0fac0058d0b070628bc08c8b6310ba2d2c30e81cd17fa1b7c7a0806f0bd228bc5e1896f092e2f6c06c8607117a22e40018439096e0e9c222400b9d36017470e8e0706462ee43e78e7f13421e3c73d8f230f6a39c46c883b9197e1ccc5db80cb1876002c1e98843178600d4345801d177e01644b784d907d6402c7db851f00a23fe446b8a2b06c6047c5fe8f791af6288477781f104be075c04188971aba25dc702804b03d60b142b9901f175e3e3417480930a5612e46bf8f9700620c4c18081271a8e225461f8bde80df21742c6811d040101465dc80590f1a2efc5b6816f12de00745a2891d15c203b452c8a6f14d2360c46b8a2b0956129448182a70ad222b42c1829c806b01645df896f003a2f045a280ed14b2296c08c8bb7147201745df801d178239c402c896f168a03b452d8a5902322edc06587b50a3e36440288f231d36387410289110f1e39ec399800b07a6210c7fb8fb7006a07c40d981d7112e01bc0d68ba680df2ee457086c30f1a2db40b7900b014a31744bb8f8d1f6e25bc5a280ed00de07c41138d5d1c0a2ee457086c305921e345b6816f014a317402581eb06c60b147bc857304be407c7cb8baf1a8e199c07b40a58252)) (q (ReplayFast.packedGroup 6 0x1f3c5e2800701fa2ee40d5803b0016009c08d8e311f0a042c6f38d8c81571f3c77a405b84162ee43e7403b800e009c08d80130251009e013810d177d009e003803b177a002c02d87cf17720b9c7198e310ede08843ba82351b1a02ac0e283c1077e28545e28bbf0a3e002c11a8bcf17820b9c75a84df02ae147c0058235179e2f041738eb509be2afc006801101a2009c7448c551eca02f40a0415782ae033c0418d6c82af1a4428f82f109be08d468c8c55008a02f4381871d0992237467a89fd1b7605dc59d849282832edc38e8f148077002c5de87cf177238c45e281ab01fa2afc6c6837b06fa147c013844f0b5207240e587d300760dd423b40fd8126002c5dc82e717821744277813d1316289a041c0cb0105016e02d800700162ef45e187cf177238c411a8abf1b1a0df45e7844f039607145e08027178a147c1f58ba280b72ef4003809300162f0c3e78bb905ce08747198e31044208d426f8bc502820b341df805a81572ef426f809300b71cac1d280ab00b6086a06ac7ff176e044c68540bb96ea357a056cbbd09de024c3c187c5081602ec1d14051819e015201eccb50ec61e9c07e80ff15f22f0c1f58c6115e630ec005823517823fe43d984db02ba23f406a88e3086e282472789390ade2b9c59f8e9b0b561a9c01e8157015900f67c686d72016397470e836b1c0e0c8c4be89871cf606043e78a2b1e6e1ebc4ac8fb716260dcc4038d9111661f54035803500a23a1c460830b1da235ec1158e61112e0e045978f23035e357419387351f2e00f20abc1f9075505360d686fb05a9031e08d80c702cd04ee5f38de100b9005e00880150066168c00b811b03563d5c1738235177a001c005813b18363e2423a8a09178201540a6893506b22f0c0ab8825177e0c545de8bc1093625647548bbd12b222840ee814b06a2119c76084c282af004400a85a3002e3d5c5de8d1919e22efa019c0070236005c00a81ab002200cc0a683cb178500ce08d801502762f04019413b87c22fca097c9a5197e04ec4524129801a005464b41158236033c06889ff0b4607a45df411385f2188c16a406785f2209c16a40558066001a024cbbd1eee1ebc03340338066009c5de8e4f177d00ce013810b178a00fc65a82e9046a032c28f82d50a5607040d683150b462f9c019810b178a00fc65a80cb0a3e14ac18a82e9046a0b540d68be7004e2ef446b8ae11412152c487805480672ef417488d715c2228419a8b01008e2efc03081e900ba119c0ab402782162f1401f800b196a0ba411a80cb0a3e137c0498d8d108e3ad4019804900163634085803303b6011c0b28027172a235c57085a710220d545df404985aa14ac37481bf038206b4655831506260c0422785a31eae00045f384cf0172113c0d681db008e059446b8ae10e2e0294667876717f224ec15c811310020a94154816d009205a409180310826103c203823b148212bc0f3867908e20912013cbc5007e002c0858d8d0066076c02381650a3e04540058d8d021600cc0ed804702ca2f1401f851f002238b4013411580de009e37d84df046a2b8405285a7101a20444098d3f004d00ce5e281150066285428f8129025e0fac0308bbe804f29cc04d84c907ca189c013412f94e6074c5df4129972a17bc5df4115806628540858ae111ae002c6c68165046a0ba475a8bc5007e32d4065851f0d8a0b5429586e9038206b418a85a317ce02941568be302522efc097854e822715940d2403382162b8404982e9046a00fc0658bc50a3e039c22e86e10d4e1cac1bd8e230065042e5e28bb9007e002c51c810b008a2afc17481ab046a032c28f88d70226010c2d18a7111460d545df4113977228e402282e90126147c5df806107d607a4190896b0d6d042e5e2803f177a2ee451c8e4f177d00fe00382e9046a00fc5db8bc50a3e21742f1810b05f2188c31086c505aa2ee4655891d154d042e2198bbe81cb2efc4b785e901c9028618a88551a1901ee18a88571a1901e617c8623190d00fe03d8bbd00f200fc5e2807b177a001c11a851f190e33c45df40799c9e2efa01fc07b177a2edc5e2851f000e08d46fd811502ea04545e2851f046a028408584ff07d617fc03d8bb7146a00fc08a8bc50a3e001c11a80a1021613fc1f584cb09c201ec5de8dfb176e01e469c816e80f32edc2c68a35179900fe03c800705d23a6c0bc8d8f122238741028007001639744c38e7b0302402c7fb8bb70b1a3ddc5de8a351f6e06ac7038035177e3e343c887af06162cbc44b8d5d022600fa0bccd3905a905d65dc8e191a721b1208acbb711ae32645df410b97862edc5568bbe814301ec7bb8bbd178a2edc11a851f02162d748058bbf1b1e244470e8205000e002c72e89871d3639ec0c08e7115ae2edc42e82e90b1a3cdc7db86011dbe1ebc6bd82d50d8a0d040d68bb9134a2fa476887911f1a056413b8b2f0ed635740fd842d04aa0282085cbb70b1a28d41f98bbe80f72edc51a8bc500f62f1408a8bb70b1a08d451a851f01362efc08583f3000e34e4643411580c22efa03dc58d000e04545db885d000e163449b855b05a6042c0d6807b177104565e183eb177e0fcc76f80c4821734dc08a40fb9456042a059c44f19e502c61d2803100b63292051c0fb0165013e0388271009e028c058831a80ab0dc402a417397862be41b8858d1bba) (ReplayFast.packedGroup 6 0x1c4b78015123a147c11a82e90082032c6e0814d00b5017e01e83cb178501065df8bb710ba28bc2f484a9185a05840fa40339d92201a017c00717720bcc0174015977e25bc5158015176e019c5e180070dd22e5400c87d0802b001c020807b008200cc00a8cab00ee000403581ab177217ec02e8067178636345df816516d22ab4041835d16222c7c5918f670a160d2402f407b82862ef2020c033002a32ac03b806b05d2017411a851f00f6137c75a8bbf099e09cc020407b80ce2f0c01981ad03562ee40db851f02de24cc5de83711c8e05c200ac06b006606dc0d58bb900ce2f0c0d682e9046a147c00a80cf02de2efc4998b691a1e2ab405f807b046a137c1be81930512133a03dcbbd02e6025a035c033037e0704174805d046a147c1fa84b1097a168c2d48bbd00fe3ad45df82710083343c7224033977e0ba411a851f02261ffc02e8067178625bc5178d0f01aa343416a8b8b171e2c4458f8b2300f62ab406880cf0b460a64571803305d2017411a82b7008236344278bbd04de3ca4035826a80670a6c3e9860f000201dc0198bb90bf601f40b2850b053a227c2f2821f157216ec0cd8c47173e09cc3e2407d80ee2ab45178b6912de0ba402e82351b1a2ef4504807d012a141c10f86a71e520d2471e407d84c6136c5e0895b076a1022035c5e50b750106517816502b6275440b8bc1156e2ac455983b501da0102033c05d007a2ef459b80770a3e08b41be84df00d62efc6878067000d01ae65580070126343413a83e880cf00f45de8b3706fa01dc5db851f1e9d01760058006807b235c01e4041976e28bc020404d977e2edc51780e1020e17f442e858101c900f65df8067176e001c065800b05d203cc11a83710a3e03dc01c814d1c9e14ac37483151ce2041c01e8f2300ce364407989111c3a0814003800b1cba261c7278e9b1cf603dc01c8235176e147c1868e07006a1ccc5e082e91232136c7c686e91ce201ac15989211086032c2958315029a1a2c7fc87af14123edc1f5849700ba000c3d3876303a2225c03e87a701fe1ebc7918fb7046a32540268d2d118205940f881b3014a2cbc77f8d5d06ba20640bf8f771cbe3e5c6a388cf0096045c80f8baf0256402a03ec44501fa2b8c415841b05421a9c03e8b3f02a22cb4230843480bb041403380071c9e2edc28f86e9019614ac18a8a0900ba2c8c07d410581ee2f0400382e900ce2edc28f82351c9e24640df80cb0a560c54079800b007205341f587c5010e1f4c06c403d86c628ac5f38c8902762e3c582803d18d903f60528b831d710176083816300b9008e0118bb681ef393c11a8067176e147c1868bb914123d242b780f3000e041c065852b062a0ba448c81ad17ce03f2079c067176e32d4003406782160414174823506e2147c504823f06fe2c944ff8b8b171e2c8c58c82f900ce01e43628167035a2ee42c68a25177e2ec40e18c2d0d9603cc32a80f7100d013e227819309a6043c27d804e821728bc5df4105976a13dc5df40fd80ba2efa04bcbc112c628244ad8096817f0b7468681bf0b5102a65dc8835198d02365db81e512f5016e5df8be70261014e5dc87cf1c3a381c0298e9b0c46185c5db8d911af630ec1fc405397721f3c703832312fa387401a82951b2239f43ae403f938a054c3ac83aa8047048c672402196ea357c5bc401b80360084011805280772efc23380bf054d009e5db8d9118760522007c7cf1772001c00580270076206c4138bc5035600e401f800d001e0044068810b1e6a1f4c5db8c270b22016c2a08a2f177d016e01f805b0f9e2ee4013803b178a06ac00380d1001a003c005803902161f4c613859100223cd45db811b01522f0c1878235104a38c4174876d0f1622740468319093631bc23b8d6307ca072c61a8ab48157138426f89df033e1c9a01fc027007608d43e780070016209c40d882117720ba405582b1019e021c01f8c09177e03f45df8e310f9e2ee4013803b000e0ba4055800b007e2b0c0e48235010e30240678bc517262e34413881b1c661dbc3ba8ba9020a194c03281151c022edc0998a2f0bbe03bc2dc839a822b2efc013803b046a001c00580ab010e1f3c5dc803f18122f14410811b017503f63c58dbf009a0a8c3f383330dae2ef4515811c817734cc05d8cb2807f001c013803b0f9e002c5e2803917262e347198e310ede138426f8bbd1412228401f8bbe8157009c01d8b95046a1f3c003800b178a00e45dc81ab17262e344108e331c621dbc174811b0216168c14c8359039636345de8a09114202ac270803f177d02ae1348d2d099616f45df862704e634ca01fc525177900ee3e78007001600ec01c8bc4807702ac01d8157028208d43e78bb916f62ea400382e90016009c08d8bc501fa06ac68c84df09b6019c69c8bbd195e295450488a10cda0da436483cd007e001c08a8026807f14fc3938ed30b2e2374323836080771f3c5dc8007004e046c5e281ab1472346401d803f01a206540a24157815603f426f8bbd1142282426d8157046a1f3c5dc8ba9000e0ba4013811b102a2f140d58d1900ce34e44db8b89022b27ac4f8811482af138407e414189c203f605582350f9e2ee45bd8ba9000e002c013811b1c622f140d58a391a3200ec5db803f01a234e42d18d6d0532132c69b81cb177e189c6c68a2f08762ef2055c0ab177a))) (q (q (ReplayFast.packedGroup 6 0x4d2014c0010bfd00960008d3880470004726401f8002154a00cc00114e1005600089b2801300042654003977e189c6d64001978a005400180010f3a041c5df896f006100065df8001036e08d40018bb7002a041c28f85e912de28bc0048b23000e028403c8d168013000411a851f000e020c6434003800232d40034001977e001c00a810712de000406582f901062edc7638b23018e28bc5a585810b5900060128bc10012136c00382e9046a002c1ef80150a3e370416a852b00020ac406080f51a2a32ac36e86d100ee2f0c267803d09aa13ec5de804d108e024c1778eb5067a0c041d1801f0e5602dc5ef40018012147c01280070a562f0426d82e9046a002c1ef8003090212140008077099e006401e8bc30dba0eb200cc4db177a024c75a833d074602f405b872a800300945e080030902002411a851f000e0ba416a846b037e07040058039029a14ac6e084db07be32ac0438d51198201c40008bb70626036426d8ac308162ef44d7844f015a2902001c01906c6006401280070012002c5e083df09b608d401b8001176e147c17482d5037e070401c814d0a5600546e0896f020e2ef41778eb5089e133c001879f039a008c19e841f07521cac00f80af01ba30747844023801200945e083df09b6147c11a800705d20b545de800b0a5600dc0008bb7012600640bf80f9024e17ba001c02517820f7c00484db0a3e08d400382e905aa06fc0e08bbd089e133c0058eb505de00dc0008bb70a5600546e0810702c6007c19e802500120054003800b046a147c5e083df09b637041748bbd1d6a041c69982d5037e0704227817f1a06152431e8bc3112a000c5158606803f02e45de83131782136c003841f00ae0ea439580af115e02dc1dd8b85077a143c2844019804a001c0058bc107be136c11a803700022edc01c8b1f164600645918b1f046a147c012800705d2002c01c814d002a3704083803d17862be47084019977a00646c680e3039900665918b1f004a001c004800b17820f7c26d8235006e147c17482d5037e070429580151b8225bc01c8107177a0bbc75a844f02c634cc00c86a7067e0cf40bf8d030a920a84698800300ca181c5fd89e5167d00665e084db000e107c1d4872b1c2602dc0018b850121000600482350a3e009400382e905aa06fc0e0852b002a37044b78bc109b6002c01c83df0bd20e0c2fd8a2f039a0a744de80011956021c6a88019164618f45e1803d009e2ef200cc1cd1e8228045de8a15089e01fa004c02517820f7c00380150f3a214c5df80d300160ba40aa8039172a212c00c800907962f0a00ccdd700b6007a004c025178237a400a80070016055401c805f020e1e745df896f00622e5417480d3046a214c1ef851f007a2ef46c680931d6a38540b2802f0a9a006438a8549005220a441687d11006290c011883714461f4c004829e805f00945e08007001600e442582e9172a034c017405f9a1e2efa018cbbf176e188c046402f802a214c28f8025000e2efc4b7879d020e28ac221808500be00bc5f38bc109b62f0c24b83df021a235c2f78eff09562ef450a899b133a333c0a780eb006212dc1a2405f804a2f04003800b09b62efc471835f073a153c0428a09133608ec5de8cc11c2a02cc22b405b91ae2f9c5df80071782041c4b78a2b010a110c06f8a011f4e0a9c50a86df00061d542c280eb09361114255862e80832f0426d83df0ff60102017c02517820f7c003851f035a1bec5dc800b0de6047c26d82e90e5e0c3c01780730ff60a6a020cbb9034e00ba012c00700ba00945dc82e7035608d400a851f008201740128bb905ce06ac11a8015020e147c55f8bbf12de016c4b782e7046a06ac28f80cb061a228c0228a2b0fa1016e5db885d0226343c51785e9139e345c0b08e5a80832ef41b88b43007a2f0c528857f061a0b6c3628f85176e0c540678cff0a961c9c50488a10e8a01545d0819f053204fc09b855d102a238c0e689b718de073a012cbbf000e147c012885d1ba23702012c05f177a01740038d8d02ca08d426f809305d233040208bc31aa20fac4b78015123a041c28f806b029a00943ce884b172a058c699810100b6247452c88d71c81016e59981771676025c57080b101aa375402d8811008a094a02dc07b00f9009628f805d046a001c174801500be2ef404984df1aa236340b2806b029a0b5401281c1037e2c7c227805b0bdd009602f8bbd00ba001c6c68165046a137c04982e9198201045e18d5107d625bc00a891d020e147c18882d50a5607040df8071089e135402d8ae1014a023c0128ae100ba36340b2823509be024c1748cc11aa2041c353841309e2186c58a8a871a660a9c002832508ae019a012c72b0752015c1e083bf091e0094570891d01d22274036837905360ac40e68890804b019415282a9055605b40c383bd02d2060c5c2843911ae22f40538c190776009435c81630ad217f2047c96f020e023a06aca1517fa33344fe40b182ca0ba404981a909721adc22b81db000a04e204bc05d046a2ef426f809305d2330402a8a2b07860df403fc0b1135d01f60b28ae1092e10740d581dd08f501ee02e823509be024c1748cc112de001422b823b06b501ae4b7810701960be45db818d145e17a40ce85ad1e1601943af868080cf011c2b8899080b72ef40498cc1142a0e8450980b08083) (ReplayFast.packedGroup 6 0x2c4128813000e0ba45df82d1046a2e4c5c6800100ba00445dc8ae11b26008c000800b102620945dc8ae11b26208400382e9046a046c5e28bbf00ba34dc4ac81e900422ef41f283eb00ae3ad403481651a661072011c023002200040058813104a2ee45708d931042001c1748bbf05a208d408d8bc500ba137c04980571d6a059405485a7008e06a44c880dd000a02ec20e4023977a26e400dca0904a21c9c2a184e1012a098c0b282530152169c3b287611baa1a34023846f01de239c0d0401180362efc5e2800b000e206c41085a50a9200447278bbc80372efc1688bc50356002c08d8c55062608d4171800705d201745e183eb0046006c049848b157e01c40d1804301e1006e5df8e4f1779004611a800100ba137c0498a4300aa005c046400b978a2efc0058011177a011400d8bbf00222ef45e2851f000234dc0338060803728ac3e840119c9e2efa005cbbf0036002c51587d080172ee4008802700362edc0008ae1000e2efc72788d7145601845de8bfd178a0fac30b88530df62efc11a851f00ae002c40f80830102110a00dcbb902322efc4ac8bbd12da34dc5dc801b00022f1403f83e500bd009e5e28bbf1e2a17ec38082350e3a189c03c4011803601740008bb915c21bec0038bc5177e08b40148bc5000e009c044801080532edc42b86231e623c542fd870105d22ef469b871d0d6a3ad459b8627014a2f0c4e58069013a05aa013cbbd1c9e2efa00dcbbf12e218a451587d0802338b4008803c802f0d7400b400f8002014468c400389c232046db400180ba00045dc8bc1178a0f7c3978007023e02440208a2700e6005c03b810d177d00060018f77177a024402e8bc109b6001c7fc8e5d1f6e3c8c504800f004e3a6c11a8bc507be147c02d8bbf1f1a00ac3d78e07003634dc1918e71019a04841e9802912fa00045e28bbf0a3e08d40018bbd0122001c086812b19e22be4037814d1a3500064c38bc3201639ec34580008053221446b839e8037009c11a8bc1178a0f7c02e84db0a3e00243138003177a2efc3d7802b1f1a3a6c0078f231eee02440038ff91cba3edc00d86e909761f1c0148bb71b1e38744888a2f025a2f0c804836b06762ec41bb8000804f000c5de8e4f177d003e013800f1af6182c0018bbd14122f0426d8bc507be016c5df8d37052d003e0138003177a00bc007802d177d003e703800f0f8e3862007c2fd00ba08b40038e5d1d36003c14a875d1c3a12ec5e2402f805e009c0018bbd006e188c4f180d6806f39c402e8e5d1c0e0bf456b80071d3602140978e1d1b1e32d45e2402f977e00b65e08003177a2f141ef851f1c9e00ae0018bbd12b228240038bc100ba01ac46b839e804f2f146c88bb7000e017472e802700062ef47278bbe804f3a6c51c8cb50069000e00180271c9e2efa013cbc51782001c049806d09b60f7c02d807b06f616a2001c00701262f045e283df004e000c5df402780f6147c11a806d01a20062001cbc1178a0f7c26d805b0006001c3118bb7178a0dec1be8e2d0122001c02e8093178208d40018e15089e18b47c6802b0c2e35ec4698623004e261472e8987179e381c6fe85b301323c8c7fc8fb70c2e35ec46980070c46009c4c2877900ba39744c383fb10863de404880931782136c660861f16de225c1318165179e1f145db8bc507be147c65a88231022207c65980530a6a288414f8b2f0e2a3574017402b8006188c5db8bc10c2e001c02e809306fa02441bd8f231c2a113c3168bcf1c0e136c1318165187636446bd8bc51ef239740078e2d196a208c4088e711c3a014c29a809f04bd000e5e08bc507be136c02d8d3f10262f045e283df000e0174049809109b608d43e28263179e385466081651e46000c01b8bc1000e01740498091046a385426d826302ca2f3c5e283df1a6e0dec1be844f177e06ec0168ae311ae388c69f8bd9145625ac08d8f5f1846189c0158bbf070e182424d8d691346066447b81e10e2100de5e08bc509b60f7c02d40038df614d4129875f0eca1d840258d3706fa113c5df82af03820e3c001811b1a7d000e00486271a7e2e345c9803711ae2f645158a0700fa2f4c15389d70005012e5e084db178a0f7c02d40378c4e3e345df8e070646017472e80cd0ef225f44c389210df61f3c70e816517822f141ef8f79000e3fe47db87d305320324279840317864024054901b1af61d74027884316de225c4bb8037009638146ae8b2f1442022c13c86dd0952362a016c44f17820f7c5df8d37000e024c0488e231a7e25ac08d89b5005700b401580e681230ba40034085828e3974042408f82121af40b5408d84723cd201ac035177101d6589815d1966271c5e0401b845a006a035c2e9046a0b54035811f03be071c03a840c80ef2ef403b8bc4810b381c5dc82fd0eba0212036c2e900d9022e5db8d9118760642042cad70605020e06580b0809b004c094400b85d2002c4234037809a00da000cbc5000205f201dc03b177901fe37d808a80fb037c5df407b8002031203cc0c3014501de092800680e300047ab406f8236059a036c00b027901ae0008ee680cf000404d405f8002388202dc235000235aa02bc00b1b19013e72e815e806b381c01a404d809a0442005c00b000d0136000873080930004024403d800201ba01cc00104b900de00081ec8063000469c402f8002)) (q (ReplayFast.packedGroup 4 0x1436e800f177200045708bbd141222840a58bbf12b2001c04a8c530a862d442338d1b0e122bdc01f400580060054233872709c22d441318cc100ea14440b28bb71baa0cb40108717000a116200ac103011d0046000800f17722b84005800705d208d402e80571d6a004400c844f02ca005401c802107ca0d2a00bc51f001e2ee400380d1002e33c45df4017977a006c018400f8016001c11a8bbf00ba2f1428f800f061a06ac68c8bb7009a0be40688a2f0b4607a43e8801705362afc5de8a0911ae0e7a00fcbe7003b00045de88a11412256446b8a2b02b20074153803b015632ca004c01f1fee08d40008fb709c200241f58f8d0091000e000805d04ce1f140014023977e2dd436e80010d2228244ac8bb915c208d402e83e507be0fac2d18069056200840b286b504c60a740e684e1015618ec59680b480432efc5ba86dd00022ee457080a502d6019402c401b977e2dd45e2805702ca017417482351d6a000417c80cb019e2edc76385a3145e17a42c081e90a6600cc0b54015846a2f0c012806700c60b52008c05d05d208d475a8bc5002a09cc68680bf037e0fd400c400b8016004463a8433177d004600588251026001c1748bbf05a208d45c98b8d02362f14000805d002238043ff8bb903822b8401e8d93177a26e44ac801a8023) (q (ReplayFast.packedGroup 3 0xba40078bb9046a005c0a682dd062a0b540df81c100222ef44508a09177e25646438ae100063c8c0058e9b00ba39740078e07064603345dc80070a3e08d400b8c8712fa261c73d800518ae363c01a873305d20b7418a814d00022b8416a81bf038200445de8a091142052c5df89590ef20f4c4218015052609cc23380db00121c9a001c003012a295c2a189c904fd0016005800705d208d416e831500ba147c643800f177205340008ae105aa06fc0e08011177a2824450814b177e25644dc8b75000a0004005851f000e0ba40078bb9046a053416e831505aa06fc0e08011177a22846438ae10b46021c0118002800b) (ReplayFast.packedGroup 2 0x5e2800b001e00045dc800705d208d45df851f000a2efc005851f000e0ba40078bb9046a005c0a682dd062a0b540df81c10022321c0018bc307d6007a002c05500a20034009848d029a0b7418a801100c22f9c1f5801c80070004005851f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008080000000000000080000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008080000000000000080000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008080000000000000080000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 115, 175, 183, 205, 207, 219, 234] 0x4000800a000008080000000000000080000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
