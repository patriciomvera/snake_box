import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ea1d439865) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdc5b1360)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10d613424)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x85)) (.fork (leaf 0x10d18f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf4de2258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11d88a)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13b846)) (leaf 0x2023846e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2022043f871) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c668cb)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x101dfc260)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcdd94242)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e638c69873)) (.fork (leaf 0x10a177) (leaf 0x146685508))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x12781e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1d22a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13583a)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfbdf03de)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xb5d64234)) (leaf 0x1de2bc558a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x11fe38270)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x107607262)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13b66f280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1ef)) (.fork (leaf 0x1ea1d432835) (leaf 0x144681286))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdf5b724c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x110619268)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x6a054)) (.fork (leaf 0x1a224446889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13c8c8)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xe95cb252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11be3026e)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x103e003fe)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1386694d0)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x17a2ec568ab)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x114e22442)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xfedf63ea)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13365f4bc)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4888f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x101147) (leaf 0xf0dda256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xb9d6c236)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a844)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de744e6)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c678af)) (.fork (leaf 0xf21d432835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10e615428)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x4f01e)) (.fork (leaf 0x14224447889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x12d8aa)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc0d7a2f2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x12964b276)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1378be)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x102dfe3fa)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e434839) (leaf 0x148689510))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17e2dc578a7)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x113e2043e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12620c09803)) (.fork (leaf 0x13225c4a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12f82e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13165b27a)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15a2744680d) (leaf 0x149862))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb7d68236)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x121e3c272)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b414)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141852)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3d479873)) (.fork (leaf 0xfe1dc39867) (leaf 0x145683504))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe05b924c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1111a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x11161b268)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x79072)) (.fork (leaf 0x1aa2744a815) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfadee25c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12d653278)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xeb5cf252)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11a804)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11de34270)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x105e04262)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x123816)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13a66d280)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba354668c5)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1368bc)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xcbd9031e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125643484)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x10c611266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xdb5af24a)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x142854)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdcdb2362)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10de14426)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x87)) (.fork (leaf 0x11718f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf5de4258)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbfd782ee)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x128649276)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xe75c7250)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6b8d3)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x118e2a26c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x136e664ca)) (leaf 0x1de39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e43b839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394568a5)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13065927a)) (leaf 0x1ea3b4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb6d66234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1398c2)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x108e0a264)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13be70280)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdfdb824c)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x110e1a268)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x73066)) (.fork (leaf 0x1a22c448889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x12e82c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c651278)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea5cd252)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x138840)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1318b2)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd259d338)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe45c1380)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x115623444)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x19222424809)) (.fork (leaf 0x1b22844c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x19e27c4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xbbd702de)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x124e42274)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4548a5) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xd9dac248)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13ee76282)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0xea1942a835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12689c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1348b8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x5702e)) (.fork (leaf 0x1a224447889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x12a64d276)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11ae2e26e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1035ff3fc)) (leaf 0x19e31c4784f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x137e684ce)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c5b8a7)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x114621440)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfe5f525e)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x132e5e27c)) (leaf 0x1ca31452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19a2b44680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x12b8a6)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb8d6a236)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x122e3e272)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10815f) (leaf 0x109e0c416)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d673282)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xee1cc33837) (leaf 0x145e84506))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe0dba24c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1622a453889) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219422825) (leaf 0x111e1c268)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x610a212422843084)) (.fork (leaf 0x10e195) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13d84a)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4d62234)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11ee36270)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x106605262)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd45a1246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13ae6e280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 13 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe65c5250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c678c7)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11762726c)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x130830)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x121892)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf3de0258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x126645274)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2b452825) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ce12422)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdbdb035e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x140e7a284)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23bc678af)) (.fork (leaf 0xea1cc2a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10de14266)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7)) (.fork (leaf 0x11218f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf55e3258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbf57723a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11862926c)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1025fd260)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xce595242)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e6627e)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e43b859) (leaf 0x144858))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x17a2d4568a5)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1358ba)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe214427849) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12fe5827a)) (leaf 0x1d239462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2744888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb6565234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1328b4)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1181ef)) (.fork (leaf 0xf21dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2bc53827) (leaf 0x2b3))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x110619430)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x72064)) (.fork (leaf 0x16228448889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x12be50278)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xe9dcc252)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb255d2b8)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x11c63126e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4d897) (leaf 0x151872))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x131832)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd1d9c336)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x140850)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x102a03) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe45c124e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11562326a)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x15222414809)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215429845) (leaf 0xff5f725e)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x107147) (leaf 0xf15db256)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xba56d236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10ae0e264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xd95ab248)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e675282)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c6786f)) (.fork (leaf 0xf21d42a835) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12681c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e440879)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134838)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x5602c)) (.fork (leaf 0x16224447889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xf75e725a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x129e4c276)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe7dc838e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728e3)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11a62d26e)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x122894)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e42c839) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c578a7)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x11462126a)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14620c11803)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12f8ae)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13e84c)) (leaf 0x1ea39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12b826)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb8569236)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12263d272)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x109e0c264)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x124898)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1418d2)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfe1dc39837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe05b9370)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x11161b434)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2102202402803004)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef25c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12de54278)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12a824)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb4561234)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11e635270)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xea1941a825)) (.fork (leaf 0x1422744c821) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x123896)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1021fc3b83f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da394668c5)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x121812)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023fc78881)) (.fork (leaf 0x19e27c4780f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x125e44274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10ce12266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdbdb024a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1428d4)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf21d432855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b324a)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0xf61cc35863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10e615266)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x4e01c)) (.fork (leaf 0x12223c46889) (leaf 0x14b866))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12d82a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc05792f0)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x128e4a276)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xe75c738c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13783e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x102dfe260)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xcf597242)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13766727e)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e434859) (leaf 0x148689288))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3945a8a5)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x113e2026a)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc214427811) (leaf 0xfcdf23e2)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a)) (leaf 0x1da39452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19a2b44e88d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11b806)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10960b264)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be704de)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xf21dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdfdb836e)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3545a895)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x110e1a432)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x7506a)) (.fork (leaf 0x13625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x12e8ac)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12ce52278)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1388c0)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xd2d9e33a)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x139e6c280)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021fc3d877) (leaf 0x14585a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x128820)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x17e2ec5b8b3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13683c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba15429845) (leaf 0xffdf825e)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcb58f240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x125643274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x133836)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x12581a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13f677282)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1ea1d432855) (leaf 0x143856))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10fe18268)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5d03a)) (.fork (leaf 0x16224446889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x13c848)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb155b2b4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11b62f26e)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x103e00260)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xd159b244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13866927e)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe3dc024e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622bc568ab)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x114e2226a)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12222408809)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfedf625e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xf05d9256)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb956b236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12363f272)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d264)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd85a9248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13de74282)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x146685286))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe0dba372)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722a453889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x111e1c436)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d8ca)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x112a23)) (.fork (leaf 0x15623c45883) (leaf 0x1488e0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0xb5563234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11f637270)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xde19c17827)) (.fork (leaf 0x14e29451883) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x106e06262)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e4da)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xe65c5388)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de39c678c7)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcd593242)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11d80a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x126e46274)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10d613266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x14167b284)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x984226444f85ea0e52226c66b1125112e2d684e88837216420d42cb859223dc1654449911a0efc1f1444799320d8c64d440f99be103c67044458db6245436c444399de092467844418b8216fc0fc441b8a2217920ffc13703fe106a21ec69b084d10ee20b888e832f065c44644398dc21b8c4524437908e213445244338cee1b42198c33111ee0cca216c13507720662215c6d312821b42214c895078e0a8a213c70b0ee61d8a212c5b710a21792211c71503f110862db8898883f0924216441b8b6e10221f5c3eb1131105e25e8886882b224c196833501220d7c0fe440b911a04d41dc827883a71cd40e9873a8813214c2f24407826a0d321fcc67b0e690fd6404880b07c7064444643dd90ce20d43fd8876879718341e043c98daa24fc36c43c78f221e4c0fc43c18dca1b7c10443b58a1a1e4c27443b181ca039c0fe41d591221c840ea8724875f0abc15681f6871b3444690428385062dba1c3c28316d90dd61418b6a869f0a0c5b4434585062d9a127c24f15090d061278a82867f093c5404339849e29fa195c24f14f9094e1298a768653094c53a432784a629ca192c25314e10c8e1298a6e84af095c52c432184ae295a18fc25714a90c6e12b8a52862f095c528430f80162922179c27b13e50bc613d89f085df09ec4f742e984f627b2173c13d13a109d613a89c0858309d44df427784ee26ca13fc277136109564d1827f04aa2652158c27f132109b6441826c85472254427867f0f910a86446857d122a15ea14fc6650fae1a5a14cc0dd11110a0e5b1800116c909f62f985f50bee17e410486f70df6229213cc18d111909c603a806c84df27244e580838932020c4484257949a0894527425394d629b409bc513111a04dc28a889484a3296c46c8a5c849f29e41188a7a849b12fc44740d3947228dc50588d11419031e51080c71445002e0058a331442288c09f800b04d609ec51980d313c627cc501800b04f604f451980d3146a286450d8a0b141a27fc4f8828313c104fe46789f681a7288c51089d91192276a005c29901a609ec4fa826b13ce09e44eb8275138e04fc127825104a6095c126800b1a3e34744ab400b80162592126c24d12e5095e137897c84a7095c4c5425184a6266a127c24f135504fe13889b881a709ec135813d04ea09dc5038a0913ee27cc4f189e513b2276c4e989c11366034c12a8251132626544c78983027e2602069c9a3133a267c069827c853309ec135813d143a287c5058a0d0502280c4f989e5050727444e488c513950a065068a0b119a27da13fc27f12fe084c4c0427f84a2260a13ec4d5111109ee4f4822f13d509ae09e827913a904f613d827d04d6095412889a5134e267c4c98995131e260c09e898084fb09dc4da427b84ea270a13cc27904ee09c44db427984ea271213bc9ad000626ba13ac9bb043226f2138c24f04d626a2127c253049e2662129c25704a6262212bc26f04ae25ea137c26f04e2347468d895484e3002c4b1426f849a25c2135c24f04aa265a127c253049e261a129c25704a625e212bc25704d6346c68c895284d7002c4b04257849a25ba12ac24f04a22612127c253049e25da129c25304aa346468b895084ab002c4af4253849a25b2128c24f12ea09441298d151a262532129c00b12b509461268968849f093c1288d171a2a253a128c00b12b9093e4b5824d9106259a005c87f12b10026004890f0015092e004890d00150926004890b0015091e0048909001508ee00489010015001e00488f50015001600288b5000d08c600288b3000d08be00288b1000d000e00288af000d000600088ad0005089600088ab0005086600088a90005084e00088a7000508264428881114107f6441887f113d07e64408885113907de43f8883113507d6005887d001107c63c0800a83db1a4400341dd8d1e001a0eac68d000d074e3438006839f1a1400341b38caa000a0d8c653000506be3288002835b14ac00341ab8a4e001a0d4c51f000d069e28e8006834b12dc003418b896a001a0bec4b1000d05d6257800682c312b4003415f892e000a0a6c493000d052e24880068293123400341478916001a0a2c489000d050e24380068283117c001413f88ba000a09ec45b000504ee0038451000904e6003844f00090486001844d0001043600184490001041e00184450001041600484410015040e21d8008820310ac00440ff884a0022078c4230011035e1e3800881a30a0c00240cf84fe0012064c27d0009031613c8004816709dc00240af84ea0012056c2570001028612a8000813f094c000409d84a2000204dc24f000102661248008812f091c004409582960012049c149000902460a28004811f050c002408d82820012045c13f0009020609e800480d704ec002406782720012032c1050001018e081800080c303fc000405f8142001202ec09f0009016e04e800480b3026c002405381320012023c0970009011604a80048083024c002403f8122001201ec08f000900c60358000805f019c002402d80ca0012015c063000900a60308004804f0174002402580b60012011c029000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1696262888e85f7089417d81130211168e10c80a5011201b222fc89907fa117a1ccc225073112a6449836109510a7e002829e876b226441c878d1049038e11283b4804b2224016802501c5167e0c088d50305037606e80e086630cc444940a3845e028a2bbc577111915f62be888c87df0fbc44c43e787ce22621f8c3f111310d361a688948b3b001c327457b8af62232162c2c51121166e00086568b2f1ecc44945958f9622522c4c7d31129161e3e688948493092443245838f92225221ac24b086902ee05d88868aff1c9c44845798e46224212cc00104b115d63928890865b0cb44494571844a0422161c2c311210b1e163889085930b2444842cd859a2242297c2310a5d156610c806c816b02d444340bf817e221a05bc0b7110d02e605c8886817b02f44434033842600ca0c9c19311190cd619a8892865f0cbc44943338666224a1abc35711290d561aa889486a70d4c44a418f831e22322abc00300d10e761ce8896872f0e5c44b439b8736225a274c22509d10e7e1cf88968aa71ed444945518f6e224a2a7c7b91125153612588768a9720a444c4009801221e22a4c8231131136e30e888e89af1ebc449443f905622621f4c82711310dae412889881b7036c44440d981b222221b2c3e911310c7e26b888885df002421f427786ca0dac451413f863e04fc5208a43147228dc06982ef027e29040698a371472290c26c8a23144e284413b824d13ed0bbe44380ed111228845138a1104ee131c4fb413f89b60bbc5118a21027e0bbc510854b09b6152413b8a1313f20ba4269826f058209fc29482b1131a22e44c7454b85de288426d8887141a28442a48276827f282c508813f04ed152605489f68a83308c2488c248a730a1414381f68a5b22340ac812f04f110b644681290336065a180cabd0b122afa017c30103ed009e01780270859037e06f88888a5314a44d042ef85de28aa200c40119c914ae2008ce289b70bbc516426f84de2732269c4db13b9133e58585fb161911ee6118749184911362c881bd041200140fe43bb969209145a3435196322c2c4798b0c861f2f4c3738bd485e3221c05b88cb01690b9e40583bb11290aae09a835480af015c23d888885031b641e4868106a506560ca888c84f704c431c888c84d71d143a188a484af209c382889084a70efc0a883a0848b223c12982450c862232129c645111109462268898849f2234288849c827b0b643a48890818f0d4444a40c38a1217d42f440ab97a60aac5ea400b84a214ac127825304ea29a412b82f105ce002c09e826b04f6292451b8a4b13ee0a0406189f7147228dc4e489cb0156133c44340c393a2279406389f7147228dc4ec89db0186134c44440c793e627844f88a051432031c51742e785ce27fc18780d314290bc618780d305e22864518800b149514ae0ab8a9284a32a9c552852b04a22a5a295c27514ca0ca41a0832182ae2a4213ac3210a560bbc518827505e2286a295ca4705de28ac5108a23148a28e44698a3685df09d450b8a15050209de12a89fa84eb09541738a0084ab0bbc295852d04ea09dc29482548a5b09bc4e7452b89b6277a294c5291112267423d899e8a53267402b899e8a4f2d540038b568a4b2e3c0028b908a472e743538b9e881f314c3bc8c50880b10144498cb70ff232d2202ccb5075632da200c40119c2101466f44019126103c670840119bd103e20788988a4334041258d0285e734240048d0a85e30b9c50282f309b609ac4f142e785e2148413782e68a43136c4f0426f939209bc443807f1395055e5438a8902ae225a28fcb810d022e0a28ec5110c7217b226ec88d033e01241f144db93b2129c4ed4425946e28e426e84db04110646288863908490636446818d00d6064228dc22f03f9146617f825d066d145e2fb85f507810de664c83791935145644a82f706c60d42289cc9906d2326a27fc4fd0c1e10e227ec6110c260f02200c40109ef101444943ed87da226227ac539111d101641d8405113113c60df81c103ed139e33f873e89cb054423ec1170336061202bc47d00ae2232271c89307520bfc19644e186be0d840fe44df862a0c4c0fb44d5874a0eb445144d18dea1bfc10444bf9122199c3b38707106e12de3908890896b0ff417e83f289671ec44494217842e07f2258c07d016d12be64c87db193512b649087628957078c46081e687570eac44b44a982320cc2144c289073512762ba888c8937225c1ce88fb072d1266449836102320cca24bc35711be0d4224ac59f0b362292211c7170845124e34f81f8881f337c670840f107e2242248c7590ea60822247c8dd0325123630388a489172b0c56c421b9616086c586446d912a143c23640e181c22222244c897060e0edc23044878e522242242c67f101210aa241c897060e0ee423044818e7e246439e447f8a1617921bfc37f114511be446819711be0f8a236c89510a20f1c234c7cd127e1f421ccc4f109d10e5644b839512060e62227c897076e113a230c395112d091e66482471995117e17e83f088bb326464d87e10fc6082222dc88908b30904071443b81c6222206ec889118e037201ac0350875115e5fb8c0a8477317411d8c5e88a333ac228445591fe0fba1e2c2fd07d109ce1e2827288a712f44474443888633d2228c44319e50b2e1658890889b0fc447783e684c3)) (q (ReplayFast.packedGroup 6 0x2af42cc8abe8ea732643f68c9a8e9b2af40d18abe8bfb07f433e80390bf91d2644a80c711f20d52127cc7b1919051e446824f0a22051a3a3cabd0b222afa3a2cae315d51d0e08e81e08e83039c44441a5961618245864175834a05d42ba44b7823a0cca0d4c5eb035217920bec48702fa12da36bc08701451b5636a893d0dad162e55e858b157d1cf644a8c89088e190c6488ca10ded1cbe5b8826116e51cae12e81f68e530ec405e4727988a19b4623472596e219a45b9435d89421cec0d285ea86b70d741ad47238e7e058439a44eb89d613a20a3c1470af517e62f985f88e43244c35e46038bea180a07cc03903f903d651c8a3701ea03e40fe471f89d207e22fcc5f911491c7660d8c2e80df01bc2ac4717985e30f2389c3b7073d1bfe338873f03da1b6a37ec3c1041219c436d46fb98fe1be66488ca0827b04f40fe46f78ba6103c221852b064211441a0435b86b6228a37ac5f704111b4e5758afe85ff0bfc44b46cd88f21212365c5f70bd51b262fb84a10bd51ade28285f50bd9052e35b814b0d7d1b1e44b83a9093513de201836484a70ea41294411882213da34ac8930d1a1a52362c2e7077e1b42331c6630b4d135e27c87ed09ad180e28485ec8bfb060446b818681fb0f0430185fc81f703f407d88a28d6b14f429d81f88d67054c0fb446988d22252358c5370a6a07e2357c03709611aae088869d826215c21ccc53507311a5e10483c10ce61b6a34ac8930a9e154433284f9041107762a881dd09651a4e3c3878903f11a4632f859a8d1f17bc49685ea805b00a401680bc8d1b1f5c3ec82088107020c443448f911a123c1f142ff872e239c1cf402f85fe00ba258c887046a12c2345c899080607241f64689839a072c0fb468791320ffc0e283648d0b097412c4683825e15c233ec19b033e07f2337c07d0589125e24b88948cdb0b943b788908cd701f4448465b8f1a1e3c0fc45fd887217f41e046598f1a195e33b859a838f071c08881e08c6322443b384b68a8f223c299862309b51516265888e87bb151c2a284da84971da4125863107b9195644380bf118602e2329c07b0175194663c8c8e867f31b4624833e8c9f309c61c45d997fe30622e8cbff1825173e5ec8bee8b932ebc5e14523975e2f221ddc3bb0a4516f65888b268a532c44596452786562bea292cae715f514865738b00851f0a3c56c415782ae2ad228fca9b1569134e0ab8aae868b2a6c557431b8582149c5ed42c1858214945e242c189a60b0418d834516f1134e28f8bb08583134c16085d1167d134e23685cf165111b622685c91625113619585bd15f90cae195852915d10cae147852115b50a3e191832b158901a600c801b000622241d8804b01c20a3c034432382ae0c8c5584271843200441d7827082af0c5c0ab8a9c85d71dfc175444b8b1606e422644058a761e24112850d09e6112a200c10d020e11b20ffc4a7048a07fa12ac2550bb109fe12a8a2704fe134c51f431784aa0c5c2028a28848f091c20045d5848e17522e9c5d30ba9193664b8ca68c9732546534645992e3292321cc95194918ce6398c848c5f31cc641462d98820dd2315cc211869188660f8c348c3b30846194617983e30ca30acbf71819184e5e78be48c232f445f2460f97a22f9a306c33917750a0e59982828c172cd4141460796122c72300cb071639178e5848b1e8bc32b84579400b80162b422eec00b159d1766513831684ab176412a89fc8bb327e450942f399f20bca1a0ccf705e50ca667c8cfc864333dc67e413f827e2ae2158c13f156d002e09f800b157509d61588a9e827f17641908341065204fc13a8a668bb30ac455145d785622a82179ccfb05e5110e67684428803337420045d599b61002295ccd70a55091e65982468ba732c41234387995e0e1a207ccad070d0dd66278374869f31341a7423b989608ec2078c56847708ec63145279782149628f8bac86732dfc19c432796fa0c9a192cb7b0649148e5bb831a8a3f0d14291852516ea147c5c245258a4a2e4a291c52317410a0e5a28282861b2d0c18642e996820ba21ddcb3d05810d162e883450a4e2cec1dd8b4a8a4f149c5ac45d1964a173e58785c995f216f6572852995ae1486560832b955a0c8e0ab8a98862f28f413f415789a6055c195832314be28ec18b415782ae2a2a269ca25080b27e4507426f931e09ba1c6c98d04dd0bce1c682f30a42341a179c2f31a1d0e361c684050a423412202c2f31a19091e1238cc7080a32f2123c24719a10e1e1c38cc5080a32ea1c3c247199d0dd61ba840f18b50dd611d8c66869f0d3c2078c58869f08ec632433f867e103c62a433f8476318219cc339067e147c5c6433f8a4a2e6a19cc52317510c9e19383390a3e2e2a19cc52517310c9e2918ba6864b0c94193851f17110c9e2928b96864b148c5d2431b86360c9428f8b86864b14945ca431b8a462e8a141c28306360eec5a9431b8a4e2d82186c387061a0eec5a8430d8a4e2d7a174c37505d20eec5a742e98a4e2d72160c34f05820eec5a642c18a4e2d6a158c2b1067e04fc53183268563055c547427f84fe0ce4192831b14c109fe0ab8a8c84df0ba4269826f058209fc158852886070c3444a83030f16224a2ddccbf05ce330212bc3ff0822103412b4109844a056409781088b4f000435186790cad01b610c807300d9) (q (ReplayFast.packedGroup 6 0x217e57b84cf10b72bfc58a4761910e28343b046fb881e19a437d4851923a109a41fc039033e062236bc91d0ec5085e1d886d6842b085410b40c5869a03141aa483b8e121c340fc4835911e13240fc427781d203ac13b83b08f070e9c3c1435196360d4457b8afe906709540d2820890630dbc451437f9932326c1bc837e8ef30f1c3bc466b882e1d9c33547e1814a029c0fb406386c60e0444a81fd0fc2018a415cc2f194230f4648834f104319a463f454d8c4e1fd42a647fd80fa12fa263c89507720d521b8c3710fb62252030c7fd00c2131a3fec88f097a221a318c4cb099207e20e7c89104be1fca0d9c1cf08890186410881b00c2089444783cf07be06cc264888e8367132c3fe81f9036618c44138773095918c603e807f0c61036e06c88cb01b520a625387348d3b056434e48278eda1d9c16448258996223a408c7730e69131e1ef8061111e089426384cb099207e41e787fd10212056429882c90231a8c33b859a8ffb132c11284c903f212f444382610cba1fce44882cd11860b1a041c63b0bc9012e02580dc80ff01fc04143db8f46000c0fe43918b6220f4416433b8ffa22320e3c04b01c10186447806110e222443b3843c80c7000c1044061879e0f6c1f081c700c60e4444784cb044a13240fc84c70fe6018434f833b0d3e197c32c433b865a0ccc130833b112a0f1c39447f38ae20442394c67b0b351896061820880c7071c3f9888f10e20f3c1ed83e1102a0e4c03144cd8ee6121213dc78d00d5048e446819311760652031c88f00c613344478111097a204444785b10ae21894091832d04f60aec40f44cd903a12f44434063911e12f426684c5110e222440e81110ae21894031832d066622dc15d80c901161ca2411c24509b9207e26687410af120760888817846a078240ac153073501ae34f869080c7018c0308029030a01ac13d41c78fe6223c43883cf07b60f841c581c69027202415144e78ee6139a261c89303f2196c2614811882e223a407c76d0ece0b1235fc1f9078e19ec34f859a8c5318a4447427b80c207f406480d10c4a0cba091c88f024618a444641c78752224c44781110ae2214c13d85b1038e08d435f427b8e1604444078137111e20e4416878d0f0a225413d8133026217b4204888d0b8e128c35a84da901f078411a88870ed610f2405c4bd099a1d0405f4625826e20e444785b10e16214c4168785112a09ec09984090946151432d40b98c4a13343a080b88ffb01243fdc24104f11fe626288888fe7223c438807d110e1dac21e47f18f0a1de6427882c8e8312f42628741110d18a631c85468173221c314803901711afe25e8886824f049c0a98570807f0a6401f80d8898f132c21140a98152131c44441ed861e2f720a5c6bf029607b410441b9957a2afc0dc81bd03f9023e0f0808f03c91a2e07480eb11450f1644c83fd07890fbe44c83ef062a1a2c26f43ef9132100c1f783f1038a0eba345c3af0d150b96172869b09591d86069831701da288239ec40305891c9e3b6877f0ec51bde446812b0336064a269c92109b511ae25e888e871b11ac1c6877888d7224c1c68c930c9a1f0c37b428f88d62aa44438761141a134c446848b0f5e0a3a13ac46b1556223454b874d04ea2acc563462d871a1cf22ebc38d0ded16ee393862c867f16ec393833e84771c9c11d446d88d6175a1ddc72507750c96392832484df11ac137846d16590c9e39283268c1b1c9430642b188d60ac23f6c46b04e9055e137846b02ad04fe235813e858311ac392826f0581149e235826f0a4d1136235826f08990c6e137846b0e4a0c6c5f747e984de11ac26947e784de11ac2368b268fcb11ac137828e864711ac1378322862f11ac137831681a711ac13780d2865711ac137832b1601178600585e08ba70e342e94247871a091a2eac38d0ba90e1e1c68386881f0e3420746338b7618ca317c5bb0c5d0d3e393834e86eb1c9c62183748fab16ec63746698b7631c2130c66904c222423e9c88701ce00e405f47d1826615c2014c17f005206123e7c80b08c115e605e88b7017515d62bc89390ae91f361dc813104f11f2e44b83bf02b611823e4cb0b045a2c323e3c8990b6e214c2a444d99472136451b47c39942328c2578c8919191ee644380b9118202f23dbc13503291d0e20687428f6b2f1c5d58bb28f670e34649876f0c9a1754207877188861cbe29584510f6117762f389330bc90dce3ed83731129002e23585dd00162aa43a6400b8562002a2ddc89718d20c0c635446b94b6047c52e438d8b76225a137c26f0ec2221c235838c8e4b1c9439788908e4f311c62287270ee2221a3d8ccff05e51ebe1808a968f5b0edc1a647a7806e0ea408e817e8f471fb43f5820889af135c44940ed947203b451b44c38cbe12ca260c4c1098607e2028c0510d95073e0f681cf0e7d1b2e01b8032893f127c36543a187720e823d0c67f0fa90eae3fc83ab11251e7e12e879b84d209623ccc0d105be07f21cbc3a9072d1e5e04981fc8b0322342c0850505411e2e1e082090cca1afa390c7210d7d0a9615281fc8f070e8c45146ff8b0208220b0c7350dfe1cfc0b082088f03214c3bdc4a50e691de6649864d0dee1dbe6508ca3088e321c646474380fa1d0a13fc1370bd9095658586051619034e12a80d304fd1d861c6803b04dd1d765d98bc68b33) (ReplayFast.packedGroup 6 0x13f60e58682808713f402147e3912a14243f1859491a70004318431b8636224a2e7c5c90b9d036e06d88888c83190400448b1822a15c2330c4570c2e21ea32bc6610cad1f7609781f6837f1c144584111822206fa339cb0b045a2c320eac8950d1a162423486730a1208220bac1d502ea0822019c03500651bb63ee87df11491bae37682088a5717dc2fa85f90dd60822228c52b08a122ee33b84448c5b237c46e43fb91d60fea1c6c8eb06720e3431688ba90ef237c46988768ca323ac328428391ce23ac14147b191d61ec2481c8eb07191ece47587b2851f234c46f828e920323ac31645d791d6175a2e7c8e70b9d09be46988df04dd1856473861488af239c22b415791a6055a293c8d311be149a226c8d311be11323f4c8d30fd11f9e46988df0fcd1f9646988df0fc90c8e469832281a7234c069448b91be122a195c8df11a60caa2f0c8df0bc1002e46f800b15c22bd2221c8eb08851146475845091ff239c5f948fd91be2b7a478c8df15b913fe4738bf4879704741ff8336808713fc1e584388067010c01943f191320fc447883648deb17d437a48fb822615c218dc11d07fe0cb2092c1250ae10b0646f88e711a60b042e7864f06351dc647585d50ee123e610d8af68f470dc411787a2800f001c45148f7962e2b8c29248f5906e01f444848f391be234c3f4848b0e9914a629482e891db034404a81fc8c9f193c5df48eb99ce217467448e797d21c3c5f54351960a0d42116c22d045207f2341c1130d05237e5698ad50b7316e4447430d98560c32359c82119211a9635186a503f105560aa86b28b7b16f41dd48dd91a606e4077887691b70bf41ff84b691b3234c4448a2301da0c8a39cc739128a1cda2cdc1f91076166a3b0c11502110c5e46983170ec1234e05489f691a31f345e546fb87fa0bf41e288f107e116be1a786fa896f224c1d484b689b316b42d781f8862f0c5c06984d91445233e4488767090d105644981fd04be1052392c88701ce2322334c2e9162a2caa186c23b18f50b36089832c80b30b1402c82cc85f704cc17d42e98cd20ba2141c6690bc62c141418b190c1a2cbc309830d08ae1f3430b8bcb10f62f843218bf50e4a175a1ddc66907752336334830c8c1719a430548cb8cd20a0a160c66905810c6e334831a87f7321c44a833919220e343268c7b0bae31dc2578ca087ef0fdc1fd8046886b0fec21a48c9910e00e432a48c7912e0c1c1cd48158e162052462c89705ea082e1d4839a840b082c102827886b304d41ac48c1913221bc38585488237224c08d836106651d1658c8351099e1d121b8c37106e607f2181c303112d22f631c887303f2142c2f745a1957a168455f46ef97a61bbc5ea48bb98ea31ea1edc37307b522e635284770da122d644a858312921652459c7670d3612b219ec5a9111e248431442a5990e0cf464440639932326c3f1806281572f4c5ea80ab054922c641b87f0915f0ab4448870f0ece1dcc34d84ad111d161623985850aed22b6002820887b70dc41ed48ab912a1eb41db88a981160d5a453c0910669110643784410fe1219e03c88668f5b1eb444a48a1810e21d231bc61f0c6e136a268cbd309a22f5244fc8950786101a44ec41107fa152a334cb39046e2cda09fc669027e226c559413f827e2b2a44dcabd157e2aac4758aa880c732640318c9a9117196c38f41bf837e0c2c3e841e180fa08d40f088ed03bd22163b3876d104e0324162426584ca0962203c895083a101a27bc899075e13da389c3070e2501460aa80508aa31f84138405b9126165c49d8550808f06840ce88a28083011c02d804101451c966038ca118363244617834f104118ce54b851f158e2b243a68aa9068918be23d8c2a8c0f01f40f045e38c0e178c5858b0d160623cc57b44b3912620e425945bb8b7618ca1bac3750c650c961ba862e85d30ba419242b185622b2a334c13f159918ce3348632867319a46404327864e1c9419c8bbc90630c9c5dc47cd864e2eda10bc01f042d19be44380e70fc202f21c8c7070721134e448840d0cdd049e269888e8217042c0934051814e014238ac1590f990be617c879e8cc71e1c33146598e221962355c14f0d550aae44a841d055509c6006827086130a14184427b8e2a09ea289cc991936144c41840638706018a34ec30b0d3915d62ba889089df16b4277853509d1147e236851e8ca7194c44340df9112021c06f443f909e10fa1f4c85307d1220e44c84df06c90e4643783908d7b118c35e488189be096243fc30711290c26184879a869f30f41a7458789e613a22bec8950fae19d42c3414d829a05142be424d877e0e6a054c0a9049a221a43ec88901be22ec070487b8b7618ba43cc4af112921de19187e509161d3455447c38f8611ec44848759112037c45e843a808300f402081e48fab30ac11dc7d5187608ea02dc05900be0792023c04700b6079237fc5850dfd21ce2da85b303f1219e00f801d002e085410b47c398460b7c61240ef803e007451c8a3701ea03bc44384d911111ec64498c7518f6324c32685d308861ec4228852b0f86103a397c0010d611c5e60d8717069d193e5e988fd17a90cfe327833e8ca331f464987b30c9a31d42e986510886328c207872e89271a84249486590e2223a431c88f1236136a430c5eb125217a22bcc579110d079e0f0805303cd)))) (q (q (ReplayFast.packedGroup 6 0x17fe2ff80fc8ee3225c17a83b90739173e5d585ce8d2317543b8845110e20c8233cc6790d2119263bb864891f3019c046812291ef16dc480481b9132213c46047a7846a1e9a40cc19f009a123a351c819103611a2326c7630a531a8c318444d9912193444a426f862e11b4559858b068a122c47b8ae3089a09bc47c85288de717e4379827c931710741f5498989c2099c1ab408b92c6022a40bc11d102d261e44483b103fa021443a48a7914e0cb2038c07103ed261638089408117024c0458198859f0b5c167407192461f8403849019112015448082988133026413c4569848a15a24c1c1c315ed260622b861692ff16cc3f0497d924613da177c24305dd25ee0a8867d033125e602881f68ec31c044a0452d848214b2131c6a70ece12b210ac92304c5026604c81928083085402081fc89e307dc278876087d322642db83e886df225409a84c681ef03dc0fe436986de0da445148c582a223124bbc09103bd036648080d888170904205420b82a2082a4bac3ab073d258e0ad896292e7022c04981228ad304dc2b4827884570c2c55542278456089c0fe46ab838a1aaa4b8c74d0b1525be31a84da92db32a420749378256131a2f3c5e7126e17a2036c1c900d925ae03c80be91cf132c26488e6808301e40204969838a072429c485b95d6216c4874967878e1ca23f3c889031a1f9a48fc7670926247a458c159038a04c445848a1911203944504965912a04ac1b0874892af16dc32d895689d7140c275496382b207da06fc88901ca037a4b0cb151199257e30288ad0459149629283171249257601c80e70aad076e0e881db07d513f60698317144613f4506494590b225124a8c7cd12a1256e31a85ec85cf0b9c44b4869910e283446c45fd8032005c00d85fc90af2f8427f43bb8776149c26785bc8e770bf436345cf977e0c3c2e746e9834a1f24225452b8dd214aa37ec639046e1b3649084da8c93129439d417d88e605f2004c77510ae19240044337875204742068336865321a431384da85e70ca417946c580ae1b122c7c4bd111d0bee0e582fa8aef18e42d48504890f1df4366417d8b1e15da0a5c17d0296121a2cfc8311795134601c859e815702ac26846b7839a168a21ac2370fa508f611e84348a0b14142fa86b68dab0f0437e84730da9246620281f88e3f1ad438f45ef923217ba473c69300d607e2088c1530221195e43d88e68683132c264865b0cae07e2190c3210681256644a8511122d141e283859492af21bc41b881492ab08cc32a46b78bde246435b485f90be243a482c90506c9075e11a81d705e1254e069834492a32f2c4a7cbe111f9253660785d083cb100c03e81e481f728e407d8a3692932eac46749418ee622ca48bc89510b219fc45a48f795c62bac29088f691d7307461748cf8a460c3c49443bb95c611342de88f9077515fe3b388cf122e15fa225c44b15790f6e64c83db1935232e13b82988c9b0ce43d88c91088e328432688ea8c1713e429745518022004c2a843278c160c9a30ac8cb064d1836305860c8887232c306432988860ca2190c443064113fe27f8614927313fc60448fd89fe301a158c2b111f904fe09f88fc919b2cc446648f1959223c246dc939112511063858440903f250444c4703898a223a32bc7030cad1bee37d88988e271c4c44b4715897a207c4434217803a085a27ec4b9111d0c1618284fc8b0f1e242c3433d91b6224a185c33d111d042e185810a8b671c5444643998b661e24287839884db1a0413648ed80be23b22dac03901ce067c024855686f70dec1be83b0883716d425186390835012e44480e7009525162878082928701cc2d146ed8dda326a041c4a50105098e1ff836484b3098c12c47e787620a62038c08500e10eee3f383ba923b247464c490990b218e4484464190aa1902415cc0f182d0ba6607882a84df09bc174494187fa0ebc1f845ab8a1e16ac2f4493f8dca11cc36e41ad835a1652473c34f190e22544498c75095e239a37cc6430df124e644c83fd07e224e4196493d8916148249cc113075d24ce42c84a50c8e242628885dc8307061445b818284eb09d447846338c6623c247fcbdf11fd240612284da91af18e4431451b9042240222ec4cf16290e0e449833511ae0cba055c23101550e0664c8c9b08ba0e0c1c0851a89fb053c27e47b387020cd2377cc910f66193463d8c77095e24220c0c19d030118b619c8c908b0f16ac2c3442594162a5c212848b000a18b2375cbd317aa1bbc3754925952e2234555874d124907b60f688fe92632f1c49448f791ee086c58a428389160a0a497c039030d06d60da88a2925b2cbc466492b99320dc464d458b958e23c2212ca0b110e2a5c24588770b161092225c44b157d24a65ee88fe924b0d142454923838a07240fb491f8efe12b2141caed0505247646f8c9a91ab14243ec84f90bea14ba415c643183620aa0f1c1e311aa079248dc48b15d92456245852492272f7447f8c02906719cc002883291ef2bb447b482b9056175a485c82119aa242a488c2e915da2cac47bcaf710be2bfc47b490f96560ba22acc48b15da2bfa038c0710ab1243610a81ea92173244484cca111d7103c3b8402b833e00ac2cf48e78c86208437cc6f90bad237e1c0838303f9237623186b88d0732643d18c9a8b0b16144464181846606022c3c50f0b0d) (q (ReplayFast.packedGroup 6 0x1f1a303c88103ed173603a86b68b971dcc427867f0e161c8a2d3c871111d165e133889e8a2b17e42d4868e89df3074315887b0c86174c1798451081e13466508c9110420d3c259c82b1861126625c888e8913162c180863288d714fc44744378a721222219c8a9069910a60c683e3004a07f2211c74f0eae229220bc85d10a60f9a204c65f0e510d0e1a1833487c322544c481fc87bf225440488b481c716fc07143418d4a0d02137c26f121d0f563b98480879f097401e439180fa105a1bec89503fa138449b4377905210ea13dc7730865098e44681fd0cfa0204091405d90ca098c432888f097a221c1ef83cf04f60174432888f097a221c03e8235098a22241f083cf03ca0f7c02f8997110a10f213dc07d104e10f2131c8910ece10f2119c4d103f9087611a860683ff223433e81fd0256048a0c8c0570da1032e26584c900c30f1c0fc84230b4d0176030859704c2223c2d8805d07be0f84432870b0ee6132c065888d02a2131444484bd015213244438941087a1a6c448876d03fe224c1d4825f043a223c43284cb03fe1c2c44788650b2e131444484bd01522504443843d0eda224411a8190843b22541c88779078e089410e8263112a19fc42782e708521b6c281823284c7048c13d8137009e012427781f7030601bc131427b912a213c09183e3091e04dc12285cb0bd9098e47c81fc84671c8c1e0421d910e066c33e83b1040701ec2bc41ff89921c2c2d888530fe1032e065846b00c2223c26587730e16165c13085b1079e0f544838865098a250421e869b0ed21d9444488910eda132405481ff024214ec09382370c3e087444a819110721fc432d871f09e621344238437026e10e43f784450f7612cc340851483ff02a434d888704c218c41c88659112a224c1d4825f09320ec403e85788323221c1e7890711260ea412f84990762194c11940cb8c72223a030c597111e16c402e83df07c22664065888d04c622241bb8891032204dc030805d00ea01ec0ff406186fa25e4030885304f6080c05488a084f72224072888d08d6223c2d886390bba17b425385fb01460aec054857883230f544838865111e16c402e8431085e0f841ef899901962234385826311120ddc448819102aa25e447d8893043e1eb4340822504f618c21c8c70b0d7d0df62a886b7094e18e420442338762017403081fd0fc223220c8c46b111e16c40088219014a01bc03a88530aa21adc25381910a8a22543a487f11126138401c80e7119219bc11982e106b50dde447870b1281098e262888e83ff01844bc40cb8ee6223c2d8890710ca1c2c1318865120e10c421783e1079e01742cb89990ee60f54385899506ee22540a8888f0b62032c262888e8197032c112898f112620e4429837d1059032e4448055112a1c2c1df81ff0e1616c41c887e112f2086442980cb0e4e1a9c35087f1092e224a1c8c4c5111107fe3f0897910a6154425387350d0222ac3d6835703fe232a131c891107a098c4298391105a1e3c1be4391892e224a1bec78d0c610dde38583bf02a2098444785b1043e224c1d484c511120ddc2d8821f11260ea41df8151044a1c2c14484cb0992259c31843778fc20a24256876d0ece224412f8377019625e21bbc7e100aa213c38583bf133a0ddc25387e70d3e1ca21bbc7e110fa03ac44785b1043e224c1d4884f133a0ec41c8811911220ccc2a8837706fa1732065c0750aa2032c2bc45cd8b9a07da4bcc53912f11f9e444888f0fce091412085dd0a1e18c23f3c88902a21f9c14c803f03220ec4094897a933b223c3c987910c6126664438995897a223a4abc53f073501be042806e92ab224c1d482cd859a224a3f8c8390cb620b2383c4cb12ad173644380a7006e228c34589548b2f223c2cb87071281165e1ef83cf111e21942cb405d87be0f3c4478865132a01742cbc891087a12f43b6888700fa0b1224bc3bf0415087e41c87f0843b16c40fc83c70ef217344c9405d8b2e265444883df079e0f54483886500ba26544488865133201f4443405d8d36223c4ce82bb00ba132424b888e842f085c10e821f11451c7e2d881f90cb613cc38f47f18e161fc24d0c3ab0735017602e8851015215e224bc2bb04ba224c41c809b04c216c400084cb0c62125c32d84f30e2a0dc422080c6933f064c09b848f0c7617722cbc9951122165c03e888f097a221a4ccc76b0879165e4ca83df079e0f8443285971122096c0f189a1111226644cf888f002e265a4cfc99f03f9165e2cb82c4934313144474819911a05441df8818933f017c4cec8270879266e443823500720bc24ccc08f046a221c3b5843c932f12f40548887046a023c3e981fc8b2f1db421e44979126132c31884c90cb613cc2cb40c7892e031c44681370e3d26564c2888e9327143438f499191260474271498b93162262379c86510de0fc2378c88d077e0154296427d8de61bc413e40f3910e01ec17080f3016925c6236888d15562acc4b8495995d62c143a242c7912a20244ac403d807a0114163405380be014c163498f826223ea04cc05708f2026222ec8950256048c049835284df0c5c2368ab30b162bb4195845d04dd235e35a88d68d23103c3484817911a0654062867c86cb22641ff82f706c91af637286bc8ddb1bb464c407380e6205a4c6c25f0cf924064448a2301da1fa2278c02f09e1) (ReplayFast.packedGroup 6 0xcb20c7c88d078604d4332824100aa063a47fcaab0562002c13a8af10bc6283418b892515da0d4449683270c2613fc5f08bcb17561f32355c6ab1131237e49084da91532fec2ec88a88eef1ddc36846d58d361b5246ec2450bdd164655e8abf0ef61a0c2c888d98e9a223245cc88d008e054409142f791320ffc17b81c313150f7e28883de87e7100c1f5805d060e0fca2e4c92911fe193c2e4488b80fa023a408c77b0b4220ca332c88d00aa0f0c3324269912a09a444f46f99912306c3158c3110f60d3c1c6882104761be461587530a81023604683308f33124400187988ffb20e4445469787820f2440484730d2d1b1644b8151104d03f607e895b08710b5e63a8c7b0f6221c448142d185ae0b440234195911a065c36281948ff7015422441ff82a2008400e8019077207fa017c02f0d8d1f5e42e884f07cd1c9e0c782788e3f226443881c311be0c1c44b46ab860e237a060c039018105a60b488008c6722345548301132518464ac892c87db1c04387889108060fae1f6890707d5108e211888c8c1f1c7c09e44b98cfe202445c43bd877a308a1afc67f10210286050809d101d099e44a826706be1afa246c77f0e4e1b5c2bc431186221aaa245c60f0c22193c5e541f583ea2224262888e884b2c644c18b02802b00543e583450026248a1a2c897077e1182147c317068907d60fa80d31446223c18b84b9141907d654b86330ffa223c492848b15520d140fa8a23084a03b425e828e83eb131444740fd8dc61b840fa848d01f9005600780151245122e54b86330ffa1d3424587d7110e283446c84c5111d1f5e25e888e84ab1dac34d8255034a1af2041c85d01051af61e088dd0f15199644681350ff510fe44986650fae10fa231c6bd0dca118c49d49939566162a488cb21125910fe21f88928ffb070c59089108fb70b9c1cf459b8992132c294859a89e3224427884d2883f007c010801b11260ff444043699146107c3ed8369112901fe03f87fc9323213c382882c931f1dcc33b873493132c0c58c4593977e0c3c498458d957a2afc2c68593114922fe20888f50589108e094819b117d01862648060800f308c61282d5000e108a041c137041a020a474c8e911191dde0a486da83a712943bb81d28be3082437a84a10be1249e0f981e4835318ec25281a891d30f0c13c48df913210741f3425984b6096242ac1f9092623a22a9cc2305aa3092276c4ed0aa5162666a84ee8a9f015c173857304f110fe2a789270aa50ef62118c2486db0b9c1ce404d911a067c0264125878e10fa087c10f02490d9e33f8855100a162213bc34f04760dd4226422784ee0d9c1b6868a8447089c111822704420ef2111c3bd044607f23d9c89307fa237c3d98331023207f23d9c89304be1eca49dc93b0d7104b6096835492cf206c44a464d8eda19324afc88d02b6013c20544a9898a223a0f3c4a911ae007c1014115822a005449183ff03cd0946491831304a1118644b853908c1253644a88590cfe165245fc88d032a22fc0cb494b898a222218fc88908f21df432384a5063d251e385843e86f70dec345459b83f219dc2cd49438dea17ba4a0c541000604f249bc3ab05ce0e72471c8e3113124d636483c0920b0eac24d48fb90ba214c1f348e990761022472c3c71035238e32d883906d523861e0844491af12a435243e988220ff41f448cb87521dc2013c19f0092039c01c80270aad0ef61d983bd11452316404893e9163209c1ce82e70b05195e0fb802f11f5138e449825d09c5175e44c83fd05ee262a2a4cc75183a18ac259865689a3300c60e862b10f6190c26885d6887f213c21f89350a9122ae265888e91532534616448588ee1212278c25d09e1222e44c890507d9220644982f70d4920f636b876301521db410146a5912607f427086a4905304dc09a85e48f97225c14387ca904f225c1dc83070739201e02b84790ded2006120805503311fe644983a90951080e44383b1040607f23f7c121021a047c08e888b11251f9e262888e8f6f22341dc87b68e8708d43a147e58232066c0c141cd8396073429c43a182a20e8212bc3ff04ae22623e8c3c107910ac61588abd027e1fb454b88e9157d1f1e08389928dfb1bf4447445d88ba2232137c7e504dd17fe46b888e842b085444c41d783ae221a0fac1f50bfd102e205888c892f125c44b46798f0e19e2204c78708111eee1dc88c48417082c44b452d8a5a22323cbc4bd111d190618888b0847b0b8c11e43298652223a2a5c8070c81115618881cb0fa10f9e44c845507cd0dae44c854b128e0daa2e6c2af0b99038e29d80e280df029403745ef8bde17b23c6c60912bd07060e0894280a30a1c028413d827a308a244c48912e110fe21f88988ef7006c00b81b8869b008400e81b8815b027c056834c8a37224c63b851a8e9f09043fc457f8afe2242014c3330052061231bc637111d0e7e44b846111ca0e7a3a4c963090509ae400826a829b0534104472990b21dea38fc2310a811bfe37f82a0881b224c206889304ba264235fc89506ae23841a946b7811a07f2352c25f07050cde17a81fd09c2097c19b413d984a1f0c09e402980521e5a026c04d07c5176e2ed87368d43224c17a835b0661165e1308720865f097419742118b2e225202fc05f008a0842347c569031f238c0c74653913221bc38583e91296))) (q (ReplayFast.packedGroup 6 0x156c0d1848e919b17344bc48bf8b62226243bc74d123511de23b89188d9f1b0c3678876843f16c4437821e9163133c4b048418a8230aa1c1c0d1070509264208248913b1f844c343e192ca0f823fdc2f70ff521de5ea887685bb308c16e8c248c9f2ecc3274347868e0d2c13c489b923624f243bcbbf1261193e356864e89a32fec26847c797660d3c35687c6872f225c17e8396909f1ab4008443b9112021c072843a90871db43b146998d3211aa31fc1f702aa1e9a24cc4990c7e28342a38a97062d1c16382882c907f086c334483195c61ec2317c62f0475207638785d690271dcc17247fd8832104c451473d8d02111238cc88701ca25aa20ac30305ea259a08dc11b0829148e262888e805f01f439e40119756148c467871909a1003e44b8011001e054c01747e587521f923fdc42915c625623f7c897077e0e7a34fcbb30d3d127602b849c80d707e441d867b00d51f6e11a811d075204860a8883e820f04340838693024110d626d886308690c66098869d0632131a084c00f0d120422394c77d0e5119665da85228287050c35d431b87520c6a317c62f115117a62628888812b02544bb441188221ff21acc3b906b111ae32f865882bb0574235888c835717ac43081ab0bd11f36590892c84ff223426e819f048a09fc0914633862e18cc54b471b95521c6a3e3cc2f1836193e4a7871908b3193c5e340899112022402a83b1014a11623d4c5eb0ad2179a18bc3170b1623c444d828e889b31d460d862b10f6224c6448c17096613bc1a78c9919361d4c226837386e61ea2393c72711191eee3b981608f6324f433486790f57086c35c47a98476250461547a58b161d32377c3390dde1ec23c4c9150e991e1e3c3888f0f1218c224ec05509391d5644c81cd0bad1d461d787a0849309243aa875104111e8620e81c307e51e7644787890f0e18c23c2c28f122914ae29586f48e1b1c341af4783904208ec16b46d58ee61b5235ccaf71229179631c85e488cf119c3b586b88ef30ee44bd4745801a223a39dcaff12c1034e069858b11e2226c4a9471b88fe2acc4788633152e254a180c51f12362a5c18088d889a7178426944e98c2a19342f1842909d1055e23f81568e332f8c47e471797c624e227fcbe309fd1b365f08938891720c424546ad90622f32351c7cd09151a7e3e68bcc8d1f2c5c4664679962e243a158c2b115dd19b61588af080170ac4005413f827e2bba326c13f15e1185609f800a8a4321dc290451f90ee2bb218bc3170a3d11b618b846c81a7034c28f461182ba1b32092c125113100be017889687db0fb444c45cb91ca22622e0c1070fdd16fe438864c84a3094444c4437886e225a090c1210f8d0f7e1ef88948a9b1fec44645298e76225a28dc709131d140e25e888e89fb210c2a64489928e22620ffc1ff11190fae1f5889886cf0d9c44a4115801e0452220c6990cf1109e3dd889688032c8418b846d027e222451183a101da122421386150b5224b4220840110ee18a454b44ed8d3e1026384840888032aac4468889144603b4479434196422aac1588af7068213f430a89710801134e2f184d289d324b430a44d38c221852200c401125911fe069846c88832bc4576835088532bdc2678988884f002c57885e288032bc458187448743222451180ed02ad0d8e1588ae300162bbc2f1434195ee002c30085e3099e2b8c57743338c7211fa17fcc770c3a21ec38b851a8547221c33680ba82c705940b180be801b003425e8886837f10e445287ff0db506ae4468245026e1a3a071c53f0d8d032e23286b8814325544bc406d8f0610a2006c70b0142225c1d480e305fa19fc02e800d109e21bc26284c909961dcc3188529019622241e3800104c205541b6806d0b7216c43a1865d112101b603687790f5225544bc86db0d5210f2071c89701420bf4006884f020e043409085bf0f2621bc385806d0ef206ac38585bf020e0434437877909ce1dcc3c9822505fa19fc02e869b084e1db438d80e30a720ea40a8836d02c2140c45841ab911a20243e3850d1026047c3d587a106c60ccc1d440e38b7e041c086877905fa19fc02e80e30356224417e805d0b9622bc12e84d28357094c0b0c77702c1038e3c985bf05fa017428180e302ba1f6c24182a281c7140c3c982fd00ba13a40d583a907421a8a050c86f112619fc44b800d037e1c2c47384cb00ba04841128441082223d43d2879d01c622340508307080102863b983ab0cfe0bfc3538539084e1ab405086db12c60db20dfc89309da06fc2e085bf0681172e3e7880912c62232276c89111261e140548719020e048411284bd0e1611042e587730d36104447a82e5096200dc01d83af120622fc37283c104c21a342764719912619fc38588e686ef01f4201807285330a643bf83768433077c47687f280e7071440e406d882222744c88890801b1dcc00688910e0a21bc427821909961a6c25684e700da1c643bc85bf019501b6273871b095900363b9867f0e16003400883af109e02a439a84a700d9004e009800d124601ca060c21d046a045c0fe83b101810b3603e881c829f224c089814f059a26340c144ab812a12aa492c7e50761241e449840d0f4e07da3c1c23f04861e0a481c6bb0d72098440740cf819e00a2317c5d90c5d195e0aa81330cad19960aa8656865f0cbc44940cf819e) (q (ReplayFast.packedGroup 6 0x225c2d988e901b6118409b84a7006223ec2ee43b390961b221d6c88901da288c59083ba87431ad42b2856704f5001625e8004871f131444441978092065a1c6caf7099e1cea106c30f177e234442b8c891126111c63b8cd51766164c10684d108f6303c17f436787460ecc1ce431588ca240a084c31502110d1e5d58bbf061e2542192ca0d12010c0e480878885d3217c5d98592858f21c4413429f897a21a2141c6e70dca16d43d1420790d6081a11ec3ad0479092624c82748457044c29c40158b32168400a420d8d9a116438b41dd977e167c0b741d78c3e25ba0bdcb0d0c0a2c2a0b7c30f129d05065d58bb2800b13140024015915a06e2002c0050386221c00281411112225c0a88051112e0054189892282832834443846d07421e940a082c71556240443b8895043e26145fd8bbf0c9a10a44888bab11a20c3c4a786150bc60c9c35188570d361dcc0b78bb3178e24a46018c37183a18ac259889702a2335444a867f195215241a782fd07520dd41fd836d181e08ec48b8777182e1424420416f9642217a0a0c89707722614002888711221dcc0ee8623111216e402b81510d8a05ec0b78603028215bc2b985050bde17dc36a414188de091446f81410a6a20ec17281d683bb2efc0028a23141a221c23683a10f4a1934214891103ea167c187898517f6253c30a85e3064e122c42b869b0e9a2a5c2678af7111203b46548c3701063354106840904562aac0ee8bb5178e24a46018c1d096618ac1a7837504920fec11d85cf1151092644b81511952209c2e783a9115231d43c1422b883611da106cbfb112e05443a681f5152e2efc2678af7195216e444a8c89104e2eac1d48bb318ea2f1c4948c0309a230742598c99193618ac1a783250fd60e3411d88a90b9e0774555856f0ad611cc4a142078ed213f20eec527164216f20eacc17183612cc3158277089a30ac2fe813c835719342128910813309a434440119236147c3f48a970c522aaa002c897130a221c0088b21000a2254654830f043e054461b8bfb1122015c04c82fd06260c5463a84c5111217343f088cd09be2efc365838f1756156c4448241110e03b45118cd50e9a22542578c87141a133c46a82c7050502660028895043e004444880570fae0f9c04c82e7112a19fc45a84410a1e18c204cc2c70285004600882e7000a225422089170a1e18c2008cbfb000a283423688870e9a02640a2847308e228e45558a23074224042c5891b164219341a8885f09d21f342458457186e22542578c87141a020c2208cd500220bf463a81ab152e0e643184011995205443a68af717f622542578c87073a2eac1d48bb30c9e31d435684d100221b3c1dd8917152e05bc3014099800a026454b88950732110431841ab99521d3457b8bfb07762ed435680108133054461b8bfb000a22542578c8700ae020c33f8859058e33540d48aab0d1a32a40d5830305fa0754234836718ea1b0c3ff85690a12082421f829f0fea1d2c28a84a5013106ae002889502a232a41638aab0106335433f85a9186e2fec2578c87073a0ea463a809908ea251441d87288133283423683170c9a10a430a84cf15ee18043a6828f12362bfc4b0832717561a8c22b88871112288c07680990a4e2c845d985bd109d06a62d484a10bee1ea20bbc85909461c320a4c2490871050e103820d0e4d00164c280048277187c31a85f30b39020e34d846b03ba06a2002c8970e9a2fec4488c37141a11b4443805707720c1c0a8869b01f6050c63a8005027604e42f486eb164205dc326847308e22aac37b840b1202250427484290f9a246c42f848b08ae32a45d580830c9e2ecc32f861d10f6052461b87870f2a322464d81dd035505260d48cd5181e306c617834f10420b5c11d8c2b182e300c4948bc7177e01440a441dd8f1e18c20d5ccd505d105de23683170b162a5c1158ab2828705441d4877081f70eac41340059122001435584cb0352132432d40058ee60c3c63a8891060e23ec0a883b90b5230dc506846d110e015c0a1869b000a132c235878f099207e2002c787061e224418388fb02a20ee42d48c37141a11b4443805707ce104c20c86c5074a0eb400280fb1112288c1d0868b0f4a2c8432684290f9a11e454b8623061605bc0bc817b02ee048c237869d048a195441488df0fc2128c397414383520f9c20984190d8a0e941d6800501f6222451183a10d161e94590864d08521f340d58411055a1c3c1a38479152e05e40bd8177028619520d5cb2102a21b1463a8891060e23ec1dc8057035611e454b84fb061605bc0ee860308de1bd446e43478b5210fc33f86f50e4614741048347048a06b20d5c43f0d2a1bd40d5447997f611b42748bab0d46115c6548891181e335428f885f0c9e2ecc37c8c17180624a45e38bbf0f9605220d4c5a9107221bc40a4149862213da0a1c69d0fc102665068317110e03b428f8b2110bd020e0a48142800b015c31d84a5010611c423c81a90132201c24f899f04121ff40cf816d02d6001407981fc835712840d548d980ae0b9c2b987268c07015c09b856b0325172649e883e8ae31724601442d95661e92141c47f02ae162c3268615181e2aac21687e912820a0a0d6c8590c05069e0d381ac80d7225442c857100d5233e17383bf0db5110638484408ae3143c2344169825e05a42b8455b80ae) (ReplayFast.packedGroup 6 0x9da19cc3390c890da6410864486cb2084649432b983a30c218dcc1b0c410c5660d8c3086231854300400b8016180217fc5e10c010b5e30a85e2851f002c2f142838bc2178a13fccd30ba509de669845084d333542e9424999aa175211eccd508a108ee437889881bf228406f4193891e064a10fc749112d075e2d481d684230544465420d8492223a105c31b1125081e17e8414805f00bc44842058802223a0f7c70b07d907560c8832a838310bc11e41a391be223a0d0c52103230c5c28f40df81be10ec3bf819083370704278418f928204f42bb85f504fd05ae11a811d00f205aa0bcccd5099e2bdc30a8601112a224c32684290c1a184c22b82ff129e23440d5836482db22240738049053105ae0e183ff121905a644a83c307c1055e1c181ce829709743444149975608320a1cc23184a15043ab849481f7055c2c5409988ae1872043c3c90a9e1b6a013c1510482009a021c859035a24d2002c897000a010c27684050c61020e1df83050a72082a021c4c50086020c04380830086026444c85b110721c2c1b583b50f1e18c2043c895077204d40a888891002066c120805500a20c1c44f821104d21de40448689010e25e406d81690526231a04cc8950772054443788711132232c24180fb01320c1c35388910556211433387010ece135c0a54083898a001431c85a9040e248426480830ac6159429d85670d6a17bc249800904fa1dcc33b86dc810722242d48921000a194c02189851122020c31c84db00a222540a188910d361dcc26586390b5215dc188807d0806171c1d785ef0ada142c318883b0b7e19dc164893f09220f520a1c051112a0c1c0a88483050a075209cc80d0011010e44a83b9000a1dcc34d84c50152248426584c911120fec1838143026a107415584070482031434084450dce0a0c2da81390d361dcc44a83070772101c3408445026a1074062888904820aac4c2889102a2081c2b6855d101a010c30583c1045e1de40fe804f012211543a841398da2015c09c4143800a132434d83a10b5218e446f85c70bde15b428586310ad609ea09cc43b0ef102fe39887330bc9001600284c51111001644b813902a205e4120818f043e22642e680051032108c1df80510de2153429c897909be0ebc12c81fd076201ec25e839b02da05ac05480be82732614448406b898a02a44504005831e19fc34d84c90ee6087c44c84ed02a205e412082070b5221640a484c50152132c31886930b0e143c03585830afa18643ec82e70be204e41f18057000a236421d83f502860814218842f03de19f40d0819d08b60b4407583f706d1052642c85a90cfe054412087b70816068c02b88d5079210ac37286df0a2e20143de87c50be218d40a4418f82f222540c7869b0ee624840a8840b00ae09043db81a3077204d419d81ff0ca61074183840706de031440b8681107a08bc36c87090a2e0f0414184f90a5e1404318417982f2131444441d5862225f20bcc1d502f2225c0ff85a904ee21642768151077e194c183823b0f3a000c2da827f051a1bd421389a1087d08ee09e84cf1556002c57b8601097a2834236874d1566162c3268429175618340418cd5130a2fec61b8b21089a24b454b86a3051e115c48d885f0c9e2ecc30e870317f62aac3a683ad1292300c60e84b3069e16ec0ff8ca9112204f422c8c7510420b5c11d8c2b181e305a0eacc87099e2aac0058af70c02248425e8a0d08da1d34559858b0c9a10a4329827702f213b45d5860d112e12bc4c28bfb010630dc590844d125a2a5c351828f08ae246c42f864f1766131454b8ca902a233545fd874d075a25246018c1d096613bc315834f18ea16ec37782fd092e1f9411d828d0b6a04f46158c0f182d05e644b8921097a2834236874d15562acc2c5864d08522c844968341112a07fc041898517f62bdc6548bab0d46115c0ea898517f624841a084bd141a11b43a68aab1566162c3268429164224b4329827717561a8c22b889503fe05441e1808319aa224407685a90952288c008885f0c9e0c5407385b501520a344648179118d0c566548051112a32244c28891186e04f430e83910622100c1d784610fee1a6c64c8c9b0d060a0c18a446188b231d443d86430d2232846488821069e30bc6078c1a83ab2a5c147891b10be193c0a084c5152e054466a8bfb0e9a30dc1d68949180608d460781d488b3014418883af060e125c19b828500e109de1c78921097a2834236874d15562acc2c5864d085226145fd8083061e2efc61b8277112e13b45908341125a184c22b844d152e0a3c48d885f03ba05042c98c03183a12cc315834f0b760cfc2628a2284ef09dc44b433f941a11b43a68aab1566162c3268429125a2fec54b828f1236217c0ee8af70282164c6018c1d09660d3c654815101da335420988a904760ce432882d70fca1f6c09e833f181e1742226c3990c61110601b8718882728341dd85ce84ef32a44c28bfb177e0c3c49083410c26115c25e8a0d08da1d345558ab30b1619342148b21125a22540ff80ed010633542d48c370952288c008885f03ba05042c98c03183a12cc31582770826303c22644138fb604f46158c0f182d10463b586bc87c71dcc34d87d08327064c1f18137048a1772204c8530fe10f9e14b83e687f722642d888e28133226444b8895060e1aac3e5809887cf))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c2218aab1952184c22b80f1000a226444b889305fa1a1c44b8899000a224c44883c5039222243f0830b1556001444c8897112622441e284cf144611fc5fd81f700da084c12f83470372264c0d5421397f62efc18784cf144611fc57b8311000a225c019889317562c84221861308ae052c02f8c3718ee303c18d887b075221b44358ca911320bf434d85a9190e1dcc33f836d0db6010c37086e30c6a1bb41de8643079103c64128797141a03ec48083010356217c1a38bb30b26300c07841f18ee619fc44480ed14462c841858825155632a4078890118060c0417440fd8b5219fc1b681f110b219fc1b68335114e03f43f187990bb507c602186da81e3216460783f700c612842fb87230b5620ea036c889009e084c185814b000a224c44c889705fa1a6c448845f006621642d4805f0ee619fc1fe87f301e207c429a861b107606b402183d50e6a058446782d505b2129c036836c83e3084c436886b000a224c34d85a90ee6188c0d1809f1076143c1d480fd90b219fc1b683350db625343ef80fc8297225c0a84109869e0f8204fc6350c7a1dcc33f83d5095a07c43ab81be80bf00cc4448899112e224408485cd00be1c3c1568963026a09043b9867f0d36021c25686a906161dcc33f895f081607dc02b8225029610aa02fc8990212107444488910b9a225c002889305fa00cc1fe85d707e216e40e5809f1126258c1c9838b00bd027e3798825026a09043b9867f0d361324043814912be102c04f81f700ae08bc000842b07821ac40fc87c109d5027e09a82410772224c19d895f0f6e13840fb8359065e027c12e82650d6d0526266856f0a8d042600288930ee6222444c88971122052438782af055a258c0848017003a007c34d81688213001444b8108842b21c41f64179847a0bca0a5c7c10b3505262678a2308fe2bdc18880051126111c5df888901da225c61b8bfb18ee05243e18bab061e105432687fb0c1a184c22b8ca9029621c43cb8b21061628344968aab068e240430e830110f6217c5d98593180623ac1a7836904d20bcc11e840f19420d9463d87d5181e305a0a5c8930421052644b80050213224c44c82fd11220ff43fc87db1101017e12e83430d0900ce4448899000a224c44b82fd11220ff444a83b902f214d429b84f50a6620ec0198241026a1074155833b12be13843b982e500f6052c15683af0d12042402f831d058500ce0bc8533155632a427a8005112622542238c89144611fc44480ed1132225c61b8bfb112231dc0a48bab042a0abc60780330f860a34438879706822c8450680fb12020c043268351071a217c351864f08ae101a146c8990c8210da019c891113208540028893112e052444a88890c8200ca0a5c89111320ff42eb814b00b108560bc80051126225c0a48bab15ee288c23f84cf062214cc5558ca9112a111c644888901da30dc5fd8c77051a2c843e18443042a21c43cb8a0d01f62404180864d0ff60e3442f86a30c9e115c30e887b0c8609a4179823d081e3284359834f181e1c7210ac8931122226417e82f70f960852146c005112e052444c88951112224444982fd07fa1fe4213828d11010bde142879e851b0a342da414995ee288c23f84cf062205e42998aab195222540028893088e322444480ed186e31dc25e8a0d082a24043268301061210a41c6832707220524438830f15ee11fc2678311071a0c9c1c88bbf0b3e215c607831482f3225c44c8889112205e42e682f7055a258c3878773000a224c44a83b905fa0aac1b08135083a031434d8199002e05a20ccc895077204d4062824106fa01240cc819e85ef0014449817905ee22520bcc7730846007c00e8017112e22644488179055a0abc4b1870f112a001444988890d3605a61d482c7107900ce15682af12c6225417e83af0fc210dc29c83d1006605a2211c0051132225c4448895112216a43118422829332a40a4889486132c8442f41798b52225c44a8889000a224c3118891087e005c00e801f02f20154184825d0616068c12285b30fc2261c4b1853903ee1b2a184c88900aa03942d48897000a224c448889907fa188c01e83090616068c122897f10e905e60028893087e2eac3e18ca915ee288c23f84cf062222542238c89111203b461b8bfb18ee2efc187841502f219343fd88710c1a1e5c1858613141a2aac22b89010602303c18a43f78636305c43d832b07ed10fe00288910c46226444b8889112a16a4211c3b911260bf41fe81510ff2220418588230345105607d84bd141905e644c8c0f02f103ee3a680fa880f185c20a40459112224403d80e5059601142038874882b21ec38e83f78c860d3c48540d99112015444a889109021cd4253841501b2138414d835302560fda18acbab17f60e341a3831b10f6190c13482f3047a103c65086b3069e0c5460b8c030b262ecc590885e87f7224439f8723053205b420083fa882b05b4203c24503451006448807b05be0b2a1fdc0570db20f0411883f783fa0fd616c81ce86df192c1b743c984d20c8460783c887db0bcc207823c87c30c341da43c98e3a16bc11e43b598ee224c1b2876f081e08f41908247848e05163258369088e321a09dc14502750e8663d836487232efc1878612870719dc3c0436b8636305c43d83150c860d3c13f86b305e632841b5436f84fe3284190836b881e) (ReplayFast.packedGroup 6 0x1540198005112622441fe806304ba00f4054887480cb10042404063904a018c41d82250152261c0fb85390d95018e42c88890152261c14c867b0c6208944bc405f91120394002889311220ff40ad81590c220ebc054824510ea0f3c01ac159003e007400b8889113a258a012c5a9111200b444b83bf113200144498891006a0abc15689631242009412285470fb6226444982fd1122017c47c897306620ea2012c889006a1c3c44b8033005a226444882af055a258c42c8055077e06a400280a90b520c2c0c6854d00be000c0b680250cea129c312405f9132224c17e889107fa07f412f80a0806b00cc2d48889005a225c0028623006a09140d1853500be132431884930002224c44c82fd11220ff402183dd0a861aec481826100ea028201ac0351112039c001802d015221d425380330b5221640618899000a224c44883fd0cfe1a6c28d835f0e7218c43af84910b561fcc28b8596806b225c44c8035061610bc2188889005a01541df8005112622441fe8063112e0542031c18d0a9a07f40e782d080bf226444982fd077e224443883c512d20e7a02cc3650ede103c11e824705e500d60168891112e00d444b8150806b001444983c5111201541df889905fa0e5414b80db061600c413c8065068900b644b889911122244031802d055a1dcc3878033000a224c17e869b006a005c00e801f009e20f444888710fae139c16f8866806b2224019867f00c600b43878241015200d442c816c806b1a6c4908033000a224c44c889700c6222444885cd048200b41568963195219fc3b9870f144603b425e8a0d01f60c3c607805f190e2efc61b8bfb18ee247401a8b21040a184c22b861710f6190c134805905e5013e444824103961a243f0804f0875016611e840f19421acc1a7871d068e24b400888590e46005201ac67f027a183c09486e5010d00b6444802d01ca0014449889111320ff444b80630d3609042e68773006619fc01a825d099602a421d804f03ee1a2411283eb1076217417283fa806b2244016822f1132018c002889307fa222434d84c904821dcc019867f0c461fcc02c82df05ca1c2426580a90c621ac426c80df0876049c02b83e309d61efc2ef8736805b225c002889307520014448889700c62224449889907fa0bf4016825d0fe60cd445380d103fa0ec402480f0805b0014448889700be018c444889311320ff417e86f307e210c46548c0f17f62efc18784bd141a08143098457144603b407d8b21085e321c61b8c770152027c44480051126224444c83fd112e0bf403186f307e200cc2e6824100be10c403684cb015212f433f814304be0aec15f802d0b7216b41f5885d006a1a6c3b9867f046202342428809012500d609d81fc805b1a6c12087730cfe00140a480a9011a07f41d8802d017a065401a87dc82872264002889305fa222419a88a701a207f41d8804901e1027e61181cf0c2e06e443d8011125a0d1c38e834f0d66192c13482f3047a103c6508c9906f224741bd8049013e116a049c83b0f750236094819501260232008c47f0c9a0d442d48010827720ec0b640f18152116c04fc1fb041e0faa036c8891122224c0ad83930716258c12e86850fe6229c059826d03fa0ec4139804905da066c17082eb01520372031c03310b21dcc33f889100da1c3c39a84a709ce303c2678a2308fe2bdc18885a900be321c5df888901da30dc5fd800518ee224c18784bd141a03ec326842917561834309845700c61f0c03d80e505be185c051887b0bf61474555890106020c241c681dd17661c742c9834f18061acc60b864b0faa31ec3b78249195208541da4063977e0c3c511847f111203b407d864d0852133c57b8311175618343098457186e001463b889300c621c459080f103e1018e00288930cfe1dcc42c870f0e46018c5df830f144611fc44480ed01f6193421484cf15ee0c445d5860d0c26115c6078c3718ee1f341a3831b10f6190c0f887730d3612b43b4876510b2139c607867f0e4616a461b886d195209a4190823d081e3284359834f0e3a308c3ab809f037e06b42a083e3028604ea078c92d068d01b6036887106160d04555805f190e2efc511847f111203b461b800511262fec63b830f097a184c5068ca908ae03ec480864d06020c24214838d03ba03c43e1861d10f62eac5d98593180623ac1a786b30c9609a4179823d081e1dbc63d87d5181e305a078cbfb144611fc44480ed00da21c425e8a0d01f61934214830b15562404180838d061207745df8341061e184c22b803300be321c61b800518ee224c5d581f080db225c44c800511260bf40a58ca9006601b400b889107fa19fc3b9869b00f603c41c087c3061e0f1402f8c87144630dc5fd8c77181e2eac267847f15ee0c445df889916420c2c2218aab0c26115c30b887b0c8609a4190823d081e3284359834f0e3a0d1c21681aa81fb1d344c940f188ca1b943bb8937120501b60a580051126226444b8891078a133c511847f15ee0c4402f8c87006622240768c3707fa2fec63b8bab00da09743f980f1000a224c44c889705fa1a6c019805f0ee622441fe886b10da03f41d440f1897a283407d864d035610941938391068e115c0f8406d800a226444b80330ee6224c44883c517560c3c2678a2308fe2bdc188805f190e19fc5df888901da30dc5fd8c771642)) (q (ReplayFast.packedGroup 6 0x31dc0188c37002221642d48015152e1fb451180d30c9a10a444b888902a2001444987e50cfe1dcc3a68bfb18ee0ee40c78b21053e13a4496891b0722217c22b81dd0c3a21ec25e8035000a31dc2d48889002a225c0a888930fca004442c83b9031e2fec54b87ed1446034c59084e90c9a10a4496839108ae1d3414f891b10be077430e887b008618e419f4035888a0cfa018cc87006212f45fd8015152e1fb451180d30c9a10a416b888901da28340c8838d064e0e4422b830903ba30dc2d48af700221d340028c771126010c37386e50c7216d45558381075a2ed42c98c03181e0fda018cbd5088a233c25e8aab031e28340ea8191061222c459081dd11fe187443d833e805b176443d81088023131444a80051126004417a8896804f2224072801f11260ea402a8203007e21f417182e1047e090c042822b0d41004600880051126225444b87db111221bc3858773000a02a444882e5097a224c1d483e903cd009600e801f107900464448895002a2244002889311320ff400883c3112e05441d481c100a2009400b85b50072067c0a782a7055206041d787fd05ee117c1f587e112f210c4018835b00d20d5a012c891112a0014449801511122264008889707520ff446b8151097a107c49287f9004a2254444815107520b1c1e182890ee620f438782f70e12070417080a90c6208944bc8987010a01bc11f824310fa0d6c14b829b06ae0f4c12940258152080a008c899112a005444b8151000a224c1d482c711221fe41dc8773177e107c54b8a2301a62224076844719121d345fd8c77061e1a6c654839b186e12f45068b2103220814008892d0c26115c0128135083a009c056837d02d2013c40e402590be05040ee85931806162200ac4c5004a0054412870b10de13240164015912e001444980250b62081c00a83bf006a099c44a8135111201543a780a9114225ea01ac025000a224c44a84471912225c511847f111203b44378bfb18ee2c841858aab068200f43e1803500ba30dc3cb8a0d01f624041808ca90c9a0d441c6885f0916115c5d5864f0c3a21ec321827f05e609dc2078ca10d660d3c607871c806b00f43e18035004a0c2c1a08aab164200144498895088e322444b80150b62081c511847f111203b45fd889118ee00ec44b815080772eac2298ca90f96126c6078a0d186e03ec48083010c9a0d441c6885f0d46193c22b861d0e3a21ec1a786b300760dba01ec02510de0c2c3858891000a224c1f488951112005402a8897077e16c410381510dee1f6c352403b87ca0ebc1eb8318806b0c2c0128853112a225c00a8005112616c4103824b11121c2c437862311220bdc01d805d118200f400b801d003e039401a8045048a02a426d84c90a6a1ac424981b1035e017c3bf87750eb621f439084a700c5011644480550b661f844c3853903ee1b2a01ec0250b62225c1858005002a188c01e889702a100f602287731126081c122886f0152132426d86b1007a125a022c0250b62225c00288931122081c00a830b10de1c2c1f48889077e0114026406384fa17aa02fc84300c900d630882450069011602a83bf031a225444886a480771dcc3118889004a00ec0028893112a005444b85b1048a184422786a7040e126c1d38367048608fc385886f1122210c02f807b05960b6c022405f8c46009401d80051126225400a88970b620914308844f10de0c2c10384c909b61ac4054803c808b0b4c451403d8e16224443783e910a60efc4448297052a19dc22e803d0e8221f42538734807b22440fe83f5090100ee3b980250e16225c44480151122001444985b1040e225417b8055061616cc3f08797077e188c17287cb03ee00ec27a861907ce0e7a01dc04511221c2c172886f07d201d41628261111210f4442869b040e225417b87e110a60efc01e874102da19bc47b86c100760a5c4ba86ba807b22544c384e102560d4c34080d880671324016c00d02490056012870b10de209400a800d0992049200ac025097a22243b9870b015222441728015002e007400f8202802b00944298891004a222444b802d000a224c2d8820710de00cc01e8895195230dc3b9870b0772303c2238c8917f62efc18784bd141a08143098457164203b451180fb18ee017c27086bf0d021c8c00a8011125a0d1c18d887b0c8609fc1798277081e3284359834f0e3a04f43fc403d912a04d41dc877311121c2c34d88910b9a22bc1eb82ab12c603141b08199002e05a2019c02510de20943858033007a1324092405f9112009a01ec889004a225c44a80051126224401687730e160b94185895f033500ce012802d1122225c00687a1112900b6012886f005a16c442988c1000a224c511847f111203b425e8a0d01f61934214830f177e2fec63b8b2106160814412892d1556184c654890108ae0c0442f81dd186e13241e388951912111c607836b1806164c5d58bb2805b225c01280051126003444a805d0421009626288991112224401285cd112e00b4002889305fa020a012c773006621642d488891122188c012807b01ca00f412280a90346140c41285350992124c41d8631095a19ec15183f90902129c16f81d9014500f63118899112e00b42d4802500be2224072801f003a005c02a8033112200f41568062807b00943118899112e00b42d4805f1112039400f801d002e) (q (ReplayFast.packedGroup 6 0x2b63d0889480b7223c2658895060e1dcc34d8005111a16c43858329034618dc17280250172016c1fe83a909c2235c34c865b0fe204ec41a405b911e16c431b83290e16132c3b9869b11261a6441c865b0fe220d4056884d09e610e402d844506e21a040634145880a215209dc4f3015a031c42684390e7903ee093888f000a2234187869b10121dcc33f816f01f624fc43d85410e3a0d3c3598145024a065c11e813b049e1f5460b8bab0299036e3da80da841f003c40f41fb841e0ab41d7815505f506de5d581b68397224c1d483fd05fa1a6c1f888db103e1c3c15c82b704be072c0a9810f0e2a20f20e6c1cd055a0f9410a41cd883a12d40e681fa842b195c1d74213897a223a108c3b7060e1aac0e6839e841f175c3aa81fb85f21a2209ac12f049e04d20dac88f000a18e44464135826a06d20e9c16d01a624b460788d1129e05220dbc64f0eba1c74489834f182e074a0a4c71d069e1acc0a4803d0eba04940db826e83a71f540e941f18ae223ac1a78375029200ec0c641ed8e3a0d3c57b81490d66196401e83bb024a06de2c881b683b3305c1a7801082b321b40ac41d386ea18b419c81d283af21ec1a781d58c861acc0e9c125036d06e64698688836f04a40dac23d032f0c842d382f282d70e840a28125064208f4094813b19320a94127414b911e0014554888901da288c590826f0ef605ac0dc41498e3a0d3c0418c17061e244a096c0a9097a15e2041c14b0d66326401e814880bf22541b0812c809b2234444804d00be14c4260404d8e16214c4468889063e017c323804d032e074c04184c0836719c40d941b1898a22220d7c23d025204ec2578c89049d06b64a9815a819f224c1d4811d019e12da0d5c725107906a607380e511ad068622583b30b1901ae0168aa9111a1fa4035419d8ee61a6c3b387010ec5066e511871b15522234480806b80d61ebc2ac41998e1e204a0cbc88d0c8e16020cac02d0e36283425d8a2283271dcc41e4191861e244a0c7c129027600ec127418d982e0cac1a783750faa0ce43168148831719a4408815a83031acc094403b807631da0bcc66d051d05b607e866c82d30504336415b913620fc35c867882871c74031847b028505663ba854a82af1acc33487c6829f1dcc25c414d8cb215c20a5c6b30c960494179823d025204ec64d875306e6093a088c1110ea10526094812f02f1050e5fd8912826b327409a40f1981e03c2018cae3006103f623680fd0059050638d847f085904ee651896c826b328c1c3412f99420922094cca112d9049e5da86ac824b32a41344109995209fa07dc857063503c627f831a81c3115c18d40df90ae185a06dc4ff0c2d034e0c883508063034c0184025802e0092003c2dd000d0226069808881b3075c44740d381420c0205ec0a115561fa418080bd1119034619383908187134c1c840bd927a1d32056c82f108e20b202cc0591119028607d802c813f0b9c36a4087911a2aac04340938d361042046c1b703690226418874c810f1d343c24085910e12f444740838316142c0a64075853a0e6a036c30f129d01ae0c88afe80d3115421b4065894217dc430403b807631d2031c82b0655017e3be8711070501660cf8196809f07e4439850b0bdd013638588530c91011644b805d0a5100464328c771952004461b830c808725843d5868e807f196c38240358ffa0fca018c031006a17243d781a0807b0da432584af191100ee22388788053097c0144035907e00c657b8aff0cd21ba43d8402d88da18ca013c889144603b40d040158e161c3c2eb401198ee01644494005930a00144498011112e081c17e88be802313140138015000a224c01680111112225c0a883a900a200cc0188889048201aa018c0350062226424487910f2618c201ac02d002a225c0a8800511261f94013808911120efc120805512f604bc29c8496804f131400885a9000a224c0168027112e0544363805d10361e4c3c88630804f0054016888900aa004400288931132225c0a883a90fca01440198031076232a424b86c7086200d405480271212129c14b80e0804f224400a8889002e22640028893097a05443f2820305c230dc63b801110b216a41df818f17f62a5c3f68a2301a6193421480ed141a06441c68af7099e0c4419383090916115c5d5864f0c3a21ec5d981c100aa1d3455583ad1292300c475834f0076224400b80051126005425e81510fca0a5c013403b990e1acc325826905e608f42078ca106fe08fc0ce8448806b225c01680051126005444c83a9111201440188497050a05443f283b1077e22441fe8055002221640fe867d029e16d43f0828b01c2129c48481928063224c44883fd003e00c40a783ae806721c436340319122224c12f8156805b1314008802d10de1c2c4558032805b005444480051126224434d889702a2226401683050b9a241a016c031186e004442c85a9002a2a5c3f68a2301a619342148af7000a224c16b888901da225c0a883a9195219fc3b98bbf0e9a2fec435886d10e21a6c1b6839d097a233c3bb8a0d0a5606443e683090a3a0c9c1c881dd1556115c1d68bb5178e07b460188710b522bdc63b80430dc618d459083bd08261874475802c806330dc00888590b52005454b87ed1446034c3268429112e0014449888901da05443f28ca90cfe1dcc5df874d17f6) (ReplayFast.packedGroup 6 0x1ac334869f152e01b402b800b08861a8c6448c3700d2308c61287c30eb20f6c055805e80d3026443d8c0f03d90096506806b0cd21a7c554806d0016110c3518c89112a03840c6814d07761dcc3bd834d004a0cda030c55305ba250408c808d0305017e22583bb0095015e447853d0a7620ec2d484c9081100b64478921000e223c002888d0b5218e40d18545099200b438485c7009d00b64478057005a22544478005111a16a4183858f0a46222405486fd0e4a107c3fc88130405015e4c28890805b223c02b8007111e16a4002888d0a8a18e4264840906162a5c590858f0a4622240768a230152068c313861f0dfa1c945d58a0d191230dc44686390b521a6c3b98985004a1d8c5fd8765181e04e43f6802d09d22aa40b68429125a133c57b806b0cd2122c32780e1111a06841dd865903e20ef4307880302f9015e4c288908097049c4a78659029a00a6078806303ad00264478005111a001c0044015817e1112004c7730d36223c31c85a912421324265801501b2068c3138009101a200c01487650dc21d8c222883b0e661cc419940298aee18e42d485f9114a013c425867700ca238200ac7730d3618e42d486b50cee111428b85ef0ac2157c13d40098996132449087730d3615dc2d486d50012019425085f7109622f421c88ba800f225c4478007098a2222008c71b041a288a003c0071122261444740078ee6223c002888d002a14ec29f80070b9a014426f8011112600cc29984c9092608d40144011911e001444680150a76004427686308023001c4478005111a005429d853d107614fc44a80110422169c2628773112a0edc20e85cd00a2137c4478005111a14ec29f80a9097a13243188493037200044668133021611543d680c5107a06ac02581710526255a008c0510b9a225404f84df111e017441c890500d2047c26484c2800f223c002888d002a14cc54b853b0a7a20ec29f8c37181e07040768aa916422efc187869b0ee626141728195095a2fec33681790ed21dac5068075090e0564266867f1446015c2aa8473088a034c55f86e30dce1aa4496826f00c22eac1a380d10eba03844898143182e0d3c1ba805f015a10c400880070c1e06ec4ae40ad91260ea41fe82fd18ee1bec1ce82ad02d61f54611860f056a0acc01c89550cdd01d64478005111a0054299853f0b9a225403a8c89111e001444680150a662a5c554853b0a7a20ec34d8773095a1dac50681950cda26145fd82e5061e2efc61b8c0f0b9a03b4590805b015a169c26280a9040a18c451186130cee034c222892d0dca0d1c5d580e10162183c01c84b081631c741a783750292031c63a40ad911e001444680150a76016c44a81c30d5501d644982fb120d017e33f853b0a7a20ec473405b8d3218c200ac0151242223a00ac5cd002a014426f888f000a2234109852301521324265805b001a051444983fd017210c4056877f0096017c2dc84d9000223340aa866512aa043c12f820303fa0adc450820107d5017e44781b50152001444685230096224c1d483fd0b9a014426f81a30a8e08dc02f82ad050a096412e84e30d0a229c1d8865501ba059403a405f91260ea41fe85cd00a2137c0e088cd02aa1a244aa8113021e097c198818502fe080c0fe80d70162017a014c89307520ff426585cd00a2137c41d8631004a0004466815512aa044c01440b9841e224a056c88f000a22340da84c90996016c0a2889307fa003405485230426173400a805109be1a6c404867f039624fc05685b90b5a136441d85bf000223340aa866512aa043c09b825f054212741d881ab0406037445b81bd0522155a056c01500a2223c002888d036a1324265805b028a26145d58bfb0b9a224c04f8c8718ee00342918213141a0814554816d144602a426f8c37181e03b459081a30a8e08dc54b872501a60e04307892d0d46260443d8643015a193c38e834f0d6604bc0cb8129047902b6449814b04be082a04fc1fb00ba073202fc2e10576085a02dc01500a2044444a4015911e24844478005111a016c0a781b5042613240a2889305fa0ea402f888f000a223402d814f0d3613240a2889307520ff417e800d0152084c3b9867f088a1b9c2668057090e107c3fc81a901ba027c2dc80150bae20f40d5848d0072155c15c81670659027e4478005111a016c109869b0ee6053c2648145083e224c17e87f9036a02a40d1823703561c3c3d0405f8b52223c054869b111a1dcc33f84450dc220240a78159034618dc11b8627037e1c94424805f107614342bd8595034e1ecc117869680bf202401281610f66141a02dc88f112a016c437871e80b7225402d870f0f41016e44785a90ee6084c44782e5112a02b40da841d0992016c5df830f000a22342918a0d040a184c554816d14460c1c4c28bfb186e303c2e680ed1642068c2a380b9152e034c49680c70c62089402f8981013e175c156863e813f22542238c8917f60c3c5df81f5036d017e6118c25027a1d64118809f00bd031e44a800102aa0bec31f40ad912a02b438787a0815b223c002888d036a1a6c2648895083a084c02d8bbf061e148c50682050c2602a4644898517f61dcc61b80ed05ca02b463a8893111a0c3c5df8aa9111e1b945d585a90a46288c6078b21111e068c2a380b9152e183c33081d2815b111433b8631044a02b41d780370961)))) (q (q (ReplayFast.packedGroup 6 0x1c92043c00515c62a5c3f6813f05062eac2218893095e31d461b827512b21b4c49686a3130221ec04b8c870c86024400e8a0d0252021c35986790f8d025e1dc834b083222e2048c69b175630dc231801d1066055c094408d839201bc05280770806008c060408b990e017a044cbfb0021020e321805f8302007202dc129003b017c02d8108800f0174003801c80d301a4443407f8d5e221a016c02d010900c6044803080f7224c1d481a90af100c6554888d0fd200c202fc05f032d01e6555888d000a0d8a036caab111a001457182b080cf11b409f405f84ee001c11e4025800e009202ec8531131003e003800e8017001c0054011800e0042025c0070095016e0038124809b001c041403f800e0faa01dc00703b500d600384f68067001c4414029800e0fba004c43d1131001e44b80070012223a011c06d0591003602887e112f2248c1384007810a003403e8006801b223c3b9870b11662242003c0070806223c01984bd01521db4006889507720c1c042805d006a22bc1f283d7055e087c014803b112a0ec40628131075e008c258403b8f72008c1d782250c82016c4494035800e00142018033001a22541838085007600d411c8885076204ac02f8095098d00ee447876d025900a644a8005025600a42634035810a003444a8033000e100c40780eb01d20ee4183805d0076041420c8243006a0bbc0e480cd007e22541dc812b0866131c04d808a807f22141d8403b911e021400688950066132400380050806039c072880f0eda0ee41838227007600fc38382c901920ec409584c700be08d201fc8930746046a01dc895044e03ac07484030d161ff41aa835702560ec405782ce806700ec21e400d801a223a003c007111d00262628888800f21bc0038745112a00fc02e8081010a224c0098008800f001c01f889300f616dc446863900fe136c11b80a910c61d1444a82fd0d3616040428893111a214c3858773009a0d740d9876300f208243b6813700061614239803305ce13841e08280800f00fc0428007111a18e42db807f09b608dc449801300ce00b40ce889080cf224c1ff82fd022a019a03fc03f11260bf4042888d00ba05742998007072e004c1ff823504161e9c046809d022a07da033c153011900fe44785b710de1514429803f00f6223c042806700b500fe44884bf02be00fa033c0810806223c2db888d0c7221bc3f3888900fe08d4429853b0a1617042f6821d03be02a41f28435045a2214033408d810a08d4067407b80f62254006888e8103001c042407b911e1a6c03d808510de214405487730e1612b43b6898500b6224411287510d5d01ee04280070386224c4c288910e8501e637f888c807f20dc01f401d90ba094400e4041846a05442728232803b216443f8416802f005c00e801f008101d64448a2301da0282036c0c9005d01ae3c685e680d30b8407980f70169019e437843c80cb025c07f810311450186040806703bd001600280848033008400e8019046a045c0a881df04521474131405f879a0f640474057941a0c0a022c6d7108602da01dc86f111d00ae01585b4806701e407280ba805b224c206863e80270ffc0094029812212aa002c005111d009635981348023253c4898028801f224c63a875303a9002e63a8893177e077438e834f0eba244c60b87d5074200f409281af032d00261d4800f0a721c4a003c88f000a223400386390b5215dc00585111212106c2f7803b112e223c004898517f500264478005111a001c005893311120c2c0048051083600b435a80010022224c2818a0d006600946438a970fda2c84511871b09d22aa40b48429125a133c0768af7033619a424585770a7e011463b8c37181e03ea01dc88d111e22443b38701007614ec35a84930cba12b4396857e8077224438087670be6223c44681590c7216a40d186270b8617140ba857504d6051a019c88f000a001c005801111260ff44468933111203b431c85a90a2217bc2fd8a2310b201941858a9715ee2aa459083bb089601ec11a811d124607aa012c88f000a2234003830b152e1fb4590800b1266288c38d84e9155205a4214892d099e22240768af70012004444982fd005a038c2818a0d033619a424585770a7e07041d4843100c2106c29d84930a7a20ec019804507fa31dc2d4885900ca1bac31c85110bde17ec48484a7186e107c3fc81a917561a7c60780df10f600ec5fd891f0152071c012403b986e253c01d8bab15ee05341dd877b032500ee38e81d8805b223c002888d000e002c2d486390a2217bc2e381a2804b06a40f388d711860af40514011911a101427686308017225c447803b111e00145548007099e2bdc590888d061600240168895076e0c1c29f8bab0a7a14ec41d8c370aee2a5c2d48011111e248400540119126107c3fc83a90066011407a89410512140c00884c5141a19b44448a23033610a44b08025130a2fea012caf7112a111c607802480772614448400b911e002c4c28bfa8017223c002888d000e00b402b8b2115520c2c2d480110cda10a4496853d0a76131444480ed1446140c0e08009112a0edc183853f175620ec61b8577152e133c57b800b18ea00ec1d480e3051210c40308c0f0049002e4478005111a00b42628a231642001c554830b0b5200443368429125a00245d584cf0a06283444480ed15ee) (q (ReplayFast.packedGroup 6 0x8c4478081181e222410d80ed15c600040368aab144605044ac892d09a6008400d813d0052007c4958bfb002631d461b8bab0d46260443d8643003a04a4359834f0e3a193c33480bd097a2832013c02311220abc44b8001111a01aa011c985111d00560bb8088802700540138013010222441ff8023055a0ebc49182cd0109009e01b80848047004c44b83a90102047417e889107fe0004446808500fa08d4090802d0fe601bc0ef40158026225c1d48081023a0004446815105fa22441ff808500fa08d40ef81210312223c0118085046a223c00a84c51111008e33e825f079623b40e781990585005605484bd0e31004e3b0888e801b0c944434001911e248425e800d130a22440218af716422fec042808117562b8c506846d027e13240158985112202140408377112e008c0098051075e0054189828504b2000402182350152132c392802680572c2c4c4892d0b4a193c03a885a804f08b40154015930a2244042808106ee225c011801300a20034076804316422fec11a87e1004e1db425e84c5141a1c94511807500fd004e00689851122010c57b8b2117f602045718347002a12f44968b0b141a019c4c4400d80462614448804315ee2c84042808106ee01f411a8bab112e00a45718c37001a2c2c0f2805305fe16e40e4811f023a110c2a28c75002602040428985112201f411a800d00a6047463a8bab1642010c57b8ae316160bfc221811700462fec61b8033130a2244156889706260004040808500fa08d40068053022e047c0f285b9004600a44b48259076200fc08681070bfe02a444a865502c60edc0b988c6807f00043184033977e0c3c25e8613141a00bc2d2846d00ea21ec054813f12b21b4c48887250cd204f4607800a802725e43f081f7177e00dc187869b0ee612f430980450e322834392883b125613142368075020e04fc4ac86d31222322433488d1006500362648985112202140408377112e00540118051075e03b40218b21046a2eac57180a9097a13142658725141a288c23680a1027e2564269892d0d4600bc0068891010a02041bb889700a20ebc11a8029186e00042768979124601c4644801300b224ac63a8c0f027a21ec38e8643069e017a006c02b03f221cc116850b001a0c4c1428258801b02041bb889700a20ebc201800d1246129c01f885d0bc9008e2628888802b26144488043010a12f426480230d3613243b9808510261c24265863110e600ac28586090c0a0f0400a402383620204448837700fa100c11a82f1133600dc1d780270046000411685450055010e042808106ee01f42018235112e070c02181e5098a07cc444803f055a0ebc3f080370d361dcc022405b99120e84257803d00b50226014839910a9021e316864b031e007203fc08115c611b409f8959125a2bdc3698bab0052193c03f8669064620cc34d86e5152e1fdc065407f95c61b4c00c815b16162c343bd87470f19010633e80408053223c0148985112100a644780850102224c3a184bd098a22240548897010207140e4889305fa021403e807f07fe0cf410587d3012a00a2041cbab029a1d845fd407f810a08d2039caab02822a5c039407780621d740c84073911a2aac3a681ac80cb01cc4bc40598806222a029c1df11de07a200bc1c3002d013e3278098808f039c4a5404383861c040f78927112100ee6438895112631d4257808280671d74044402f97f6303c070402d86ee004c395402b8c72013a014c23504ba097c0fb844103f9009e4488377075e02340fb40258eda1dac03f4019964219a2003cc170faa0092002c0850382001411a807d00d607dc03b888f17f60544201802f0fe60b840138007004e0e94042802f05c2100c3f981c100d607dc03b802d09be2fec0a881170032074401d80530066217403283850712181c34080b3069207f41ef84dc803305cc0028117010a01f45718a970fda04fc141840316422eac221802d095e2c2c0f181c303ea2bdc4c4892d0d462eac042807d046a0c3c0fb84df111e30dc405802a800f08740f081df0b720404029804300520084110822309aa00642188006805305440428043000a100c03e823503be04040f08af7043a07d41d2880f03822b8c54b87ed027e0a0c26f8b211756110c187869b005a12bc0fb8c37005208d40a884310712011c3038187016603e2014c029000e019402c8969177e184c0158c0f125a19fc3b9813d1312021c462883280b3137c30387cf0d0202cc1a488b503fa0f7c09b8058808708d40cf892e8057193c63a8c0f027a260438e887b069e002c1b485390f36022a013c005010a01f420180ed046a2b8c54b87ed027e0a0c03584df16422eac221830f03ee01dc63a888f17f605443a68c37005611f4607813d012e04f43f9830f18ea2c845fd8ae30fda04fc61b805303fa12f40598a0d0c0e131418b8539144621a40138959177e030c018804311a2036c04740979616078c0e181f515ee262449686a3130221ec00585390499023e43d800a80ef054400284030752047412e8519010a01f411a802b043101ae002806b00260212035c06b010901be47683ca80d7001420181c9007e217403b81e301fe223c5fd8235038202942a8806f0b46023c5908c0f094e2bdc33f8773011a0b843b6869b012e006c09e80871012144449f806a812f08d444781fd097a) (ReplayFast.packedGroup 5 0x223c1c78085001a005c00c8c87005212bc0118081000201e4571806d04ea25640018961064e2eac351830f17f6225c0098c75186e009c59086690c9e1a7c017801110f61d7401d8bbf069e014426f800680330014000888d0cfa020411a8023112201f4447889702a2100c1dc801900c207f401c880a8033223c0008123071d005e000807901022b8c036827512b2000c4b0832717561a8c0118bfb112e004c63a8c37112a0c1c5908669000e193c1a7802f10f6223c6448085001a08d4011889100fa004c63a80290d6600f400e8129125600e44054007810a223c44b8005000222340068041004622440408377061e2eac0018ae300da09d44ac896117f619a43278063122605343ae85bd177e001c3f785a7097a010c5068af70a490036040800100f22b8c036827512b2000c4b0832717561a8c54b802317f6004c63a8c370f860034027887b002e223c2628a22802f2c8461b802317f62eac32780811122100c0428235002e2bdc5718001111a1d345558953122a16f40a68063069e03bc447801318ea00a400c8921111d006625e8a0d05821764317805b009900360018018800f008c448889712d20a1c1c48034800700143398007010a08d401c888f000a19cc04280470046224403e8003034a05ec01482550d3602d43b6878a800f021444b83ab000200143e4888d00521fdc020400596420014262888e800b02140408ae3000201b45558a230282256449684d31112008400d813d0052007c495802311222fec0098c75186e03b40158af7000a00b45df839106ee0d1c017887b0c8600340538025181e2eac0008aab144605040408ae30da601b44ac892d0052007c00d892b00462fec0098c75186e001a006cbab00022aac511814101022b8c369888901da008c448807d00da25644968029003e006c495840317f6004c63a8c37075e2214607800781221c74506800d069e01dc003402d80022224010801b027a00ac0028aab144605040408ae315ee1b4c44b80ed0046224403e806d12b224b42698029003e24ac2018bfb002631d461b805106ee0ebc5d588850d46303c4c0887b0c8600740488129141a003435980310f8d00166448889005a001444b8050800b008c448808100fa100c44b8001111a00140bb888f09960222002c377075e009c002825b00c900b60408ae3000201b45558a230282134c4ac892d072200ac57b86d30046008400d813d061e2fec0098c75005230dc607898110f62eac005866900e6062c0bd81a50fee024c006402b8046224403e88890806223c44b8001005200ac6438c890f42257c42c870f0ea2089440984e705b218c433182c28057))) (q (ReplayFast.packedGroup 3 0x1a8c027887b045e001c01487f71912225400780870dd61f540058c1700aa020c00680930b7a2bdc02b4011898a223a002c88f000a13144444005912a225c00081ff000202144468005000e07f400885b500521fdc34d86e708cd004600281fd002e225c000888d112a0ee4042815109ba03540084017800201e45d58085112e2234590844300060204571806d1556283407e895912c21a8c44a800503fa01240068af7061e19a4011889100fa0ee46448bfb002631d461b83030b7a05440e08235007213740348243047e144c025400d912e000444683b900462244296800c8023008c44882350e4900364af8750800f) (q (ReplayFast.packedGroup 2 0x172a004c0010ca5001e0008008800b00042104003847600060428003111e00040408ae3097a13145068889144603b405e40038006223c00384cb0029000e6078c37000a1f0c0118bfb1756000c042888f000222340088889164219a40408ae300da2aac511814112b22584327871d069e004c63a80790886) (ReplayFast.packedGroup 1 0x111e021426284bd112e261444888890006001c33584cb000a132400588950012224c10380a90002095c3b6807a8003000402e400b8002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000008000000800000000000000044010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000008000000800000000000000044010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000008000000800000000000000044010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 86, 90, 155, 183, 205, 207, 215, 219, 234] 0x4000880a000008000000800000000000000044010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
