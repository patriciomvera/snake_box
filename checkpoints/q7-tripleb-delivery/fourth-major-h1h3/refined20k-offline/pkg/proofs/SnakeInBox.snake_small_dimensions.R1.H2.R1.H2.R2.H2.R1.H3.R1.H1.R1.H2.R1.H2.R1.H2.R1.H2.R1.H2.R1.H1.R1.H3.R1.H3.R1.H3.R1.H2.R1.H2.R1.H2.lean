import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13783e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3cc728e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x122814)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19a2b44688b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x102dfe3fa)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x72064)) (.fork (leaf 0x10317b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12d8aa)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1e61d439863) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdd5b3364)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10e615266)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6785f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb7d68236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x10a177) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba14426845) (leaf 0xeedd63aa)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x124818)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x720dc1a833)) (.fork (leaf 0x12223c46889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x10960b414)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61bc3582b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xc7d8830e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x15222414809)) (.fork (leaf 0x14622c41803) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148689288))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x17e2ec4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x113e2026a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 6 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1a433847) (leaf 0x1388c0))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11a804)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf21dc33837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d239c64869)) (.fork (leaf 0x1da1b42682d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x123816)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xde19c17827)) (.fork (leaf 0x19e27c4788b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea394628a5)) (.fork (leaf 0x102169) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc4581300)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14c868))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xfadee25c)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61dc39833) (leaf 0x145683286))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x13225c4a889) (leaf 0x2b5))) (.fork (.fork (leaf 0xce19431823) (leaf 0x110e1a432)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d21a433865) (leaf 0x125643274))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbcd722e2)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x87)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x12c828)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021c434831) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xba15426845)) (.fork (leaf 0x16625c49883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee39c71867)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xcbd9031e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xba1540e815)) (.fork (leaf 0x15226444809) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xffdf83ee)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf21d439855) (leaf 0x14585a))) (.fork (.fork (leaf 0x109147) (leaf 0x1288a0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13683c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720d412815) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe95cb252)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21b43282d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd1d9c244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x103e003fe)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239462865)) (.fork (leaf 0x1d21e434865) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2102202402803004)) (.fork (leaf 0x1021fc3d86f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xf8dea25a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x143856))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdf5b724c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xee1cc33863)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21a433865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023e470881)) (.fork (leaf 0x1021e43a869) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf0dda256)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x108a0f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xd8daa248)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf61cc1d833)) (.fork (leaf 0x16224446889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10a60d418)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc9d8c240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x18628c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfedf63ea)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14968b288))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xe3dc037e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x114e2226a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb5d64234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x10ea1b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xed5d3254)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x11018f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x107607262)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61b43582b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc658523e)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x14620c11803)) (.fork (leaf 0x2022043c841) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfbdf03de)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1e61ec39833) (leaf 0x146685286))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12781e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x111e1c436)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21a433849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11d88a)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5702e)) (.fork (leaf 0xfe1ec3583b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf4de2258)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1181ef)) (.fork (leaf 0xee1d439853) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x10d613266)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0xfa1b435865) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xcdd94242)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x13e25c0f817)) (.fork (leaf 0x13623445883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x101153) (leaf 0x101dfc260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0xea1cc32855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe6dc6250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11762744c)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1d432855) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x129822)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1da1b43584d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd0d9a244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x14227c1081f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1035ff3fc)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21a432849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x11e80c)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7506a)) (.fork (leaf 0x1021f43d83d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf7de825a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf61dc39853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12689c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1ac32863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x134838)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb8d6a236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023fc78881)) (.fork (leaf 0x1021e43b869) (leaf 0x1498e2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd7da8248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x16224447889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x109e0c416)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3a473867)) (.fork (leaf 0xf61ac2582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x120810)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14624c41803) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xfe5f525e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xe35bf37c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11462126a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1bc33863) (leaf 0x11e635270))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xb4d62234)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x112a23)) (.fork (leaf 0xfe1dc39837) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12a8a4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e23a4728a9)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x620bc1682b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf61b435863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x11f80e)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11620c05803)) (.fork (leaf 0x2022043e861) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xfb5ef3dc)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61cc29833) (leaf 0x145e84286))) (.fork (.fork (leaf 0x103145) (leaf 0xe0dba24c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1da3345688d)) (.fork (leaf 0x1722644a889) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619431843) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbdd742e6)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x4f01e)) (.fork (leaf 0xfa1ec3583b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf3de0258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xe21b435865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x121892)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xea1541a815)) (.fork (leaf 0x1922a444809) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x130830)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfa1d439865) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x116e2626c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1a433827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xb2d5e2ba)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21dc39867) (leaf 0x1478de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1942682d) (leaf 0x140850))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd259d338)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xea1941a825)) (.fork (leaf 0x19e2444788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc357f2fc)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2402803004003004)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12e82c)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61dc39863) (leaf 0x144e82286))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdfdb824c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c440871)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce394718a3)) (.fork (leaf 0xd219c32849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x85)) (.fork (leaf 0x1021e434839) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf1ddc256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1021c437851) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd9dac248)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a228448889) (leaf 0x1548f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c53867)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcad8e240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15224444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xff5f73ec)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x104147) (leaf 0xe45c1380)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11562326a)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb6d66234)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd5da4346)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x11518f) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xde1ac3182b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc758723e)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12222408809)) (.fork (leaf 0x20220430841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x13e2744d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1358ba)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 1 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 6 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da39471865)) (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xbfd782ee)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x5d03a)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf5de4258)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61d439833) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15687c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10de14266)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xda1ac3282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xced96242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15623c45883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1025fd3f8)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe75c7250)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1be36c678cb)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ee3cc738e3)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21d42a835) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe7dc838e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x122894)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1422741081d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1035ff260)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3a472865)) (.fork (leaf 0x1d21c434865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xc157b2f4)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x73066)) (.fork (leaf 0x104a07) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf75e725a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1e61d439853) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12681c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd219c32863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10e615428)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 50 (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x116a2b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb8569236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021e43b875) (leaf 0x149862))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124898)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x14224447889) (leaf 0x153876))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xde1ac2582b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc8589310)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x19222424809)) (.fork (leaf 0x18622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12f8ae)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148689510))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe35bf24e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x113e2043e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1a433827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xb4561234)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfe1dc39867) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12a824)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d239c54869)) (.fork (leaf 0xe21bc35867) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xee19c1b827)) (.fork (leaf 0x19e27c4780f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105e04406)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xf61bc3686b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc4d82302)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2022043f871) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xfb5ef25c)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1e61ec39863) (leaf 0x145683504))) (.fork (.fork (leaf 0x102145) (leaf 0xe05b9370)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22644b889) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11161b268)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbd5732e4)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x4e01c)) (.fork (leaf 0xfa1ec3986b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x12c8a8)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021c428831) (leaf 0x142854))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdbdb024a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16626c49883) (leaf 0x15587a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10c611266)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x121812)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13a2540e815)) (.fork (leaf 0x19226444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf21d439835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10c147) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1368bc)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee1bc34867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb255d2b8)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ea1d432835) (leaf 0x14785e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1b43282d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd1d9c336)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x15a29416825)) (.fork (leaf 0x10f18d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x131832)) (leaf 0x19e31c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d21a432849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc357f23c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x610a212422843084)) (.fork (leaf 0x1021fc3d85f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xf95eb25a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xee1cc31853) (leaf 0x144681286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdf5b736c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf61cc35863)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x110619268)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21a433865) (leaf 0x13a844))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x5)) (.fork (leaf 0x1021e434859) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf15db256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021c437869) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1722d41c835)) (.fork (leaf 0x1a224446889) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c63867)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xca58d240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13224444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xff5f725e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14968b514))) (.fork (.fork (leaf 0x101147) (leaf 0xe45c124e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x114e22442)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb6565234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x110a1f)) (.fork (leaf 0xfe1dc33837) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xeddd4254)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23a472869)) (.fork (leaf 0xde1ac3382f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd5da4246)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac1782b)) (.fork (leaf 0x11218f) (leaf 0x152874))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf61bc35863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xc6d8623e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18620c21803)) (.fork (leaf 0x20220438841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfc5f13e0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1e61cc31853) (leaf 0x146685508))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12789e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13583a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 1 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(inc h 6 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239471865)) (.fork (leaf 0xf21a433829) (leaf 0x13b846))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbf57723a)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x5b036)) (.fork (leaf 0xf61cc3583b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf55e3258)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1aa2744a815) (leaf 0x185703604))) (.fork (.fork (leaf 0x10815f) (leaf 0x10d613424)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xda1ac3284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xce595242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x13623c45883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x108153) (leaf 0x1025fd260)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xea1cc32835) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc638a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c6b8c7)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x117e2826c)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 4 3 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xb155b2b4)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xea1942a835) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1298a2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21b43284d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd159b244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7a0d416825)) (.fork (leaf 0x15a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x103e00260)) (leaf 0x1de33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0xf21a432829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11e88c)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x79072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf61dc39833) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdedb624c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x1348b8)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb956b236)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc60881)) (.fork (leaf 0x1021e43b859) (leaf 0x159eac292))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd85a9248)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a224447889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10a60d264)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x120890)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x18624c41803) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfedf625e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe3dc024e)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea3945a8a5)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114621440)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb5563234)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xee1cc33837) (leaf 0x148860))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xecdd2254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23a472869)) (.fork (leaf 0xe21bc3382f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xda1ac1682b)) (.fork (leaf 0x10d18f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61b43584b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x11f88e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12620c09803)) (.fork (leaf 0x2022043c861) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfbdf025c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1e61ec39853) (leaf 0x145e84506))) (.fork (.fork (leaf 0x107145) (leaf 0xe0dba372)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bb))) (.fork (.fork (leaf 0xd619431823) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1d21c434867) (leaf 0x126645274))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11d80a)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x5602c)) (.fork (leaf 0xfe1ec3986b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xf45e1258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xf61dc3a873) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c27847)) (.fork (leaf 0x1aa2d44c895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0xe21b43584d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcd593242)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x11e23445883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1308b0)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfa1d439835) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be35c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11762726c)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x138840))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb355f2bc)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf21dc39837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c72869)) (.fork (leaf 0xfa1b42682d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e33a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7e0dc17827)) (.fork (leaf 0x19e27c4888f) (leaf 0x151872))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da39462865)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc3d802fe)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x12e8ac)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1e61dc39853) (leaf 0x144e82502))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdfdb836e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x10d197) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110e1a268)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ce39471863)) (.fork (leaf 0xd219c32829) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x7)) (.fork (leaf 0x1021e42c839) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xf25dd256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10e1ed)) (.fork (leaf 0x1021c434851) (leaf 0x13f677282))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x12581a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x20230440841)) (.fork (leaf 0x13625c49883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133836)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcb58f240)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x19224444809) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xffdf825e)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23d4728b5)) (.fork (leaf 0xf21d439865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x107147) (leaf 0x128820)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xd219431825) (leaf 0x115623444)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c6789f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11b806)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xee5d53a8)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xd65a5348)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1622b41882d)) (.fork (leaf 0x11718f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10960b264)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61bc3584b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xc758730c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1322240c809)) (.fork (leaf 0x12622c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61cc29833) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11361f26a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 10 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1d21a433849) (leaf 0x128649276))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc05792f0)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x6a054)) (.fork (leaf 0x102a03) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12d82a)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c4768b1)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10de14426)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1da1b435865) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xcf597242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15626c45883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe260)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x14685c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1d239c728e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x118e2a26c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdcc25745d586b20d7c25945d39b9a37722aec55d185117462ae8c268b9b157461245bf8aba308a2ddc55d184114fe29f8b3c8b6b14fc59d45b38a7e2ce22d8c53f166d16be29f8b348297052c59745ad82962cb22d5c14b165516a60a58b288b4f052c593454b8a962c422d2c54b161d168e2a58b0c8b43152c58545958a962c222c4c00b160115fe2b08aaa8afb1584554457b8ac22a9a2bcc561154915de2a98a888ab3156453c45758ab229da2adc55b14d515962ad8a688a9b296c2b2854d149915ce2b28a488ae324c431d456f926217322b6c9310b2915ae496858885d324bc17442e7925e0b9a172c92f05c9024e49780928ad3250c480874f10f5158e07889348abb30740008c1e8aaf068c49c455580f601c20c2c1850cc9016e19d805b0685153e5408a83011316ec044893e8a972c142918b0682972c8c5928149927205240a5893b0c72250a2a4cb1313162c522a2cb3f168205e60bc89388a7f2cc42938b32817b179405e893c81cf2bc45778ac313062b1206ecad901ba2b6a005c00b15d62b6456d83050016157c2b08aeb01ce2a6c5558abb001615842a98aeb01ce2bb45688ad315862b1455b8aa90ad22a62182c981155d039e56d8ad9152225e4549400b8ad6039c2b08aad0abe2a7c2ae8a8f0ab229fc18285450a92152c2a7853f0016376c6ec8a0e8017002c50e453f8a7e28aa2a7c5551469152e2a78a428a93152c52945458a8a298a182c55714e1039e2b0855f0aa615642ad8abf15822abc5558a9b153a2a445498a8b14f229ac073854d0a92292c5268a4714760c1451c40e794b6295452b80e70ac515ae2b0855f0aa62b5456b8ac3158a159c55d8aab153a15a65448a8112e62a0a2b3cac5158625fc55745658aca28dc2658a388acb152451d45638c0224d22b0caa10a4a2a8a2afc5530aba2a322a9c55f0ac2154c2a6854914ba297c52b8a4b149a291c51d8303147115862ad8a6c8abf156453d455d8aba156c2ab8a6e8abb156453e455b94ca000c533455994e6140453a45578a8a154c53045458a961514528454b8a9e152c520454f8aaa153c51945558aaa155c6ec8dd71419155e0058a1a8aab14fc51445538a8a153452745458a96151451f454b8a9e152c518454f8a9e154c6eb8dd51415154e0058a188a9f14fc513454d8a8a152451e45458a961514517454b8a9615346ea8dd3141115360058a168a9714fc51245498a8a28b42a4854b1ba2373c502454b8016284a2a4c53f144115162a285491ba637445034549801628522a2ca230a7f24bc50f400b92562842004c00913a6002a297c00913a2002a296c009139e002a295c009139a002a294c0091382002a003c009135e002a002c00512c6001a293c00512c2001a292c00512be001a001c00512ba001a000c00112b6000a291c00112b2000a280c00112ae000a265c00112aa000a25cc931125a253a259c92f12562532258c92d1262252a257c92b125e2522256c00b12520022255c00b124e0022248c00b124a002222ec8bf0015115645e800a88a322ec005444f8eb6001a21ec759000d10de3ab800688331c8c00144138e42000a206c71b00150f963268006878f192c00343c58c92001a1e1c647000d0f063228006877f190c00343ab8c82001a1d2c63f000d0e8630c80028737185c00143998c2a000a1cac61300050e1630880028707183c001437f8bae001a1bdc5d5000d0de62e9800686ef16cc00143538b62000a1a6c5af00050cd62d48006865f169c003432b8b4a001a193c5a3000d0c8e2d08006861f15fc00143098afa000a183c57b00050c162bc8002860715dc0014301800e15d400242ff800e15cc00242fd800e15c400242fb800e15bc00242f9800e15b400242f7800e15ac00242f5800615a400042eb8006159c00042e38006159400042e18006158c00042d78006158400042d58006157c00042d38012157400542d18012156c00542cb8012156400542b98012155c00542b58012155400542b38a9e0022158c54d00110abe2a58008855b151400442ab8a5a0022154c52b00110a9e2938008854b149400442a18a46002214fc4b100110a5e257800884530f1c0044227878a0022105c3c30011081e1e08008840b0efc00441f1860e00120f7c30500090736181800483970c0400241a185fe00120ccc2fd0009060e17d800482bf0be4002415d85ee00120adc2f50009056615a800082af0acc0004155856200020a9c2af000105461568000829f0a94000414d8542002209ac15f000904960ae8004823f056c002411d82b2001208dc1570009045e0aa800481d7054c00240e9829e0012071c14d0009029e08d8000814b029c00240a3814a0012050c0a30009027e0508004813b027c002409b813a001204cc09b0009025e04c800480df025c002406d80de0002035c06d000101a6035800080cf01a4000406380ce0002030c0630009017e030800480bb017c002405b80ba001202cc05b0009015e02c800480ab015c002405380aa001201ac053000900ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x164e49d82330456108c04b891c80a301442c989348b1325141f185778936119a0d5c1ab1271159e0a189388ac3239c475893f05920ffa233c46f1372119a2afc2c90a0e0ffa2a9c7dd0fb2254a2a7c2c5085a100a2a5c5b90b7a152649980d712ce034a14dc93d02da09cc1354293894605a4239428f851e0a4c14d893885271c3c49a428f927a0a3c149893b0e2624d229fc16d04c9107e1ce87e1127d052e1e9847b07fd037620f894281b7250c211841b03061d4417440bf927618d436186b8801715244b0853f02961564590854b0aee153c00585530abe15845808aef16062abc2b380db155e2bc45778a81150602fc2fd893281b72a2454e80dd155e2bc45778a911526036c2ff893481bb2aac54c8aa9157a2b4406e8ae68a9f153c55b858901ce2b322bbc58901ce15dc5688ae900162c0a4b0c171169515265af8b5d12c22d342a48b4e92c3156458e85ad0b6a16960b88b488ab316944b0857b15d215642bb8ad292c32bfc2bd8ae315b22b6c57e8af1130a2bba2bdc559159e2b342b3855b8a9a2aca2acc54d0a9e2ae22a6c57b12c2258c2ac855b12be15324b1c545150d25863068a9692bf257c49a8a550b26295a4afca5500a2295a4aecc0f000e30424adcc49000a312a40ccc570ede31623b8cd0d1032342a32acd7108fe35ca27ec6551b3a13f46cd46558ee2251a2bfcdbd0a5e36fa2becdc50012371a2bbc54f157a15fc306855f1535153e2be854f0a8a15da2a7c60d15311516540854f1266021c5414171967e05c459f8545127a19545a04171926e2d040b8894492b330ec3a88c3c845708ac49d495787961b7212bcbc504ae2f1a306ca9101222a4a0d3caef15e2183430584b88347321c64d8c9d191a323c64089bd18f103a649c81a301d2069a4aac4b90f8f149425944439aa2110c6a946b382920244359822a8db31f1c49f46d38daa1b4c39946d58daa1b6431c494f86e20d9c259494d927604fc472494b9192251a11ac23512752526037809704352506052809f0435139e27389468cbf197c49b417982f2195449e493183a2074c257492b8686016c20383ff03de24aa497c03901a124b6470882911a124ae08e84b282bb0574259492988ee12044a849278e9e1f52492c5fd096600e406c45038a0608fc10e405180a224e2490c47d07aa0ffa48ec42d085e12ca47ec0b3016a12ba476c3ed07d612ba39bc93f0e6e200c47087c091d3175419e47c18f8224fa472c23b0465231611e84b28dfb1be437e8933075a22fe04280ce8feb35444478d528fe71fcc3fa84b8917b086c4b7821e90a714241678853080111fe23f89449177251423789bb08d122ae217812f0809225e2128991083d2226408881b12a5221e07b84b9000a17f2123cbc5048e2f1a440ccb30f6232d2436c66f0cea254a435c901120a250c368893a90d31d9c25847719b3636743b888e9127d1fae3f887eb0971219e5bd8b9090cb2f141208bc690af250c31b885681eb03d449a47c98f9224fa42fc3d30e3d21764a283df093620e23e9c7d513b21f4a132c2651279216e224895090b324e40d689910c95215e4a189030c76215643f89f91105214649a829101ed0f0e49d8937074a0f0c35e484d8ca2212e311861a9083251423389c508d520e62338944905f250c480863b10fd209e6c2852b1b0d20966a88d531122224c25c47298df224f41458728902b24d4407c29501ed172607b893481e324d44bb80f0812302442e489348fef32bc66247e99a2e14a468c479d9b4e1e723f1c935052203c235fc9bf09d112a635f893a85df12a417747b58bc624f23acc7591b611e763ac8dae8f1b1e3449f479b879a1e4a3ccc8811285099e49e82671346098a1e0c9370cbe0f0432e43c78f3224da1e1c3c70786196a1d2c3a5126d1d76480875c8f330f941e2865a8f27251c28b871e8f1b0e344da838e8f1724e4251864a8ee714ac3b9477b9aa210c46a9477388ea10a424984b48ee3366c2848d9c8ebb1d3c3e6475b8fda254a3accdab0a5a36b23a9c75312690e961d283ab0cb51d5e34c869709611d5631d88c88ea7276c301473f86fe12e239ec6950d2612c239dc7630e151ce640987d2835b06b449c47338f361e744a942e785ce1d4c4a14729927a1c0c338472591ee23fc4a94723880626d4202471f928e075438f4243978a090c5e34721828e126c0d7443d887a24fa38fc4fb09d11c6e4a1863b0ad1098e131893c8e17204c3fe45cb8d1e251a298c52d0a61024604885cb127509b649e829104d91c1e136893c8dff0f4c1ec8569128d139627289468df7178c49940939276172c04946f1879611b236fc4b90c721d043ca46dd87fe101c08e842d09651b4649c81470936155a308c3130c2110de3e684370fa11a260a3841a8d0f24ec09d82348ce3073c136466d8e961f3232cc7d313f61f42326c9010f99192e0d389388c93237c455891e8c8f002445988fd1245191636886388c871e4c4fc87948c83239c47583888c7f24cc042827501a518ee41a8837096118e63cf8799097118be48089468c33203c40a89528c2f1464489893a8c271f6c3094615900a1ffc4a9443d887a1f14309c7df0971184618884ae8c1f24ec28b8601811e08aa2fec0f901f612ca2f5c9ab0d3d179e49d8235132608c22f2c08f120a24ea21ec93f0f8210f43e245d786ea) (ReplayFast.packedGroup 6 0x28866968d3c943f33ec2e84a1d99b633ba50dccd919dd286666d8cec942f33646764a15995e331a509cc89193d28466458c9e941f322c6504a0d8b6631d22aecbed0ab9282e5f7855c94132f0c5eb4a0797822f5a502cbc317b127f65cc8baa8017002c5c449f980162e1a4facadf0b2915364fa854d156927d65588aca8afb36d42be45b59b6615f22d6cdb51b7116966d98db8860b0c145b84573860a2dba005c30500162dca2acc57316ad0c164fa85a50b6a16b41828559163d27d62b98b5a93cf15cc5ac457d9b6e15f23accda90eb113f66cc84fc93c7365c27e497f9b2a25fa4edcd9312fd19566b7865493af35b432a495f9ad6257a4e9cd6912bd18366b3860c8fd3359430645d19a1217422e6cd070b991dc668287e90ee234423f4c7e91a39274666589cf996e273665289c79922257663d895b9032319a2d9cc390b6516c661b85b08b5730d42d54959986216a240cc5bb1032256c6178959187d256e4ad8c4c9033206462d455d97fe15722d0cbfd0b4115e65fd85788fb32fdc2ba45bb938216ec4ae8bf50fb230124aec95d182527065ef89bf979226ee5d989b5973a26665c7898796f216be5b285a782e22d422cacaf50ac905c641381710b5e169c58b8af30b2905c60b88b42904f2b742e9cab1158d151652385448aff29142a2457d8ba615f42bf8dc28afb15f46e545d38ba6209c2bf8dc0904f15f46e44655904e360c32a8d78904f209c6c6495f92be360432a8d7692bf209c6c5460d8c1a35fc32a8d748c1b209c6c445d18ba21dc468a45d18fd234822e6c5cd0ee2344a2e6c7e91a3d16fe2df87711a1d16fe3f48d1a8b6716cc2df8959188d16fe4ad8c548b67206463145b18b6216cc4ac8c448b67256c62945b1903231822d5c5ab0b62256462145b192b631422d5c81918bd16a62d485ab12b231022d5c95b189d16a640c8c5c8abb15742d487d9181916a64ae8c1a8b4317442d087d9181516864ae8c188af317342bc87d9181115e64ae8c168aeb16fc2ba87d9180d15d64ae8c148ae715cc2d98305163616aa2b9c171168d15962b285b10b52168458c456582e22d122a2c5790c1a15142ba85650ae6257a2c3c587007e24ca496cd7b093a35f215bcd0119fe0adc67f83af1a010ade404893e82bb00041a1805b02ba0ada443c5c7126a02442e08886919f13ec28588ce8a33145c28c892712850486291817502820482393c0010ed61d2439340718a0201e403848eb91c623ac47385bd080d245e28080ab011e01c22b0c8e30ac1212e291884a920f24b44a348e5927604ec47248cb80020afc1e782b682e7148c0b9814302411c764808943120a241c344893a8dff0f2c37f4715851e1c52338c93d04ea19c2233c94711c620c446540f788ce2512029c93500ba014c07b426993c61ff20c6c93d04ca2664134418b926e062c4c3818c81e303c407a40a98a4a02a2274c4e9128d1386270894689d713ac4a3441b8836250a35ec6bd12751ae635c893a8d771aec49d46b78d6e24ea003c0070e391996332893687130e2449f488580021c9a43ec87d1285220e442894290ff21fc4a1452d8a5a245a3afc0050ebd21ee43d89429037220c4a145478a5e151a069c0d312651f0e3e1893e8c8f206c323456f812215ba2b8c1490ae126be00082b68f8b1f1449f49ab8a4604821c3c387127d0e2e1c5893e871b0e3449f4391872224fa1e4c52907910e3e1c7893e8c9f149c327452b8a0201c2066c0cd1265035e06b8932819f033c49940d181a224ca06ac0d5126500b6265802c835306a449c441d883a250a212c4251285108e2118942884310844a141618a4e058225ac52b096906960d289389247062c49b4065800601920c3c187126d063e0c7893688df11bc4a2446988d22512236c46d128911ae23589448c37148c30d422f845e24ea118c231127508b6116893a8547001c1514233846624ea238c4711289198633089368cb7196c49b46638cc624da32ec65d126d247e297891e919b23344a340098012248a4bcc8c9128d1bb6376893c92d323444a34603919e251a2d1c8cb128d03be077893481db03b449a44e389c6251a2adc269127909ae135893c8aa3180c49a443980121542219c43308722542182c5a3060a2be457d8af115de039c4b4830515f2039c5778af115f6181449a8adb15be2b242ad80bd155d25a64998101126a2b6456f8ac90ab615ee2f98aae860b25e42bd8adb15b20c142bd8ad9135e25e44d5855b15962ac42bc860d0a8a15d42b2895f0ae629144b48a46935f15ec56c897912662b1456489ab0ab50c165618ac9060a156a4d5c0b1155d26a60e7828d04dd268e66e87eb19bd06260c4893693230c5418b84ae9317251c481868f1295261633986128c9b1d3c3264983927205d40a0855693030f5c2574721801214e42a8405580c2015439040f381e624d24afc95f14b115ee2bd8ae289fb13f46d0497f89fa367a4bcc57b15c915162a28a848c1b183454a4221843a26341104975826204d410f4361991a0d846474973978a1b245e3496799ba1f8466f49638676066419e4961800a12ca3eccc03051e30023d0cbd317aa2f145e38bb9135a2ec2389cc8d0f42323a35ac6b512751c3e49980cf12f603322ffc80910060c3419d449d916a12744a145fb828e108a19fc34312ce0cfa2dec2c9127d))) (q (q (ReplayFast.packedGroup 6 0x174615b8cfd0ba12c5e56e8d28962b2b746954145828a26aa589c93d051a19c2588c2c708012c3e4a18181828e08ca0bfc17f030212ba586c46d133a11c236dc86517a51b5e36d86d7097122d645a883892cb03544b280d2953b1d2454e4b0b8936050c2ab49e5926e19944f2865e961306944cd81ac830f24dc01e827d030d0dc66468371191d2c1e4a284a302f620e2582c033019d2c0e5e28255178d2c061af803906812bfe49f80850a0e0e1a57ec9470d1e24144bc4afb8b821f3a0c6c93d04ea0632302caf10c0a2bba57cc93d02ee0a2c1354af7927a0a34057855a95eb15144968b630b5d2bce49e827702da1c1a576cae906792bae13e80ce95d30d6c1ae895095cf24cc068896f01a92b964a2848302d211b245fc933007a0eb445f4ae3828e06aa3f9c5070fe52b8614587068cdf2dd44db866f126d2b5e2bf8d4b156a28ac4f189d315ab1d644ed879d15ad27b635b89ed0d691d963b08765096111064478441128527e637c80851265002e49689f915c22d8456f8ad500152b862b9800a95bf26dc5a64add928a348c1ec8d24925b2c4c09b8b148aff24b44a2454595ba15142c3857e95bb24dc2bf80410a892b5e6dd857c95ab1564182489f8932106a44ec89f113a12e21d3c3a707622542569caf102022bba568c5e90bda12c2536ca6d1275012e0258031806200b2567c49b08e52b3649e81770522099a565c2df135d2b260f883a309651d4e49a85c70ea52b1e4a2816d158311f42344abf852224d2540c47512a1113e49e828b15010de63e6844f0faa0de425c4abd840e29da55dc9051573171c3e64ab79a9628ac53c8ab59ab635743bd8d411a8d1fce04287f29567351c6ab4ab196ea071c5bb4aad978a1b345e3456596c621322a6c5050a8d039e2a680e70ac92aae6368c8095532dd43358b76954f354444f8d5280af034c02b80ce936f2dd40dc8b7681bb250c06e89b708452a9649b86270cd6198a551cd351a8d2a865cd8ba28fe704cc10c47c581f624d2367cbc50d9e2f1a1bfccdd0fe6337a1bdc37f06f61f1254fc13308090efe35d83bf0d692a76395888483cb07940f384ae953707640ed84ae953302340544a978086069254ac9431a861dec5128d491ab629e2549c9010a3a250a53bc42b14ed2a463ea83790f99295e318861d8c3a186a363c6c10d8d045649d86c314ad043e5788aef021e04542594a8d8c3612c225aca8d126907160e284b4951f05e449b4a8d852203b2363c6c712a52a2e66a8ce8951301cc2954a8799d233da542c5c509612a0e61582cd18592a060bb8262889f1d043ea844f0f2d29fe53f86130fa129fe4ec85c114d50cd632e83350cc529f669c8d491ab529ee20f84b294f328b44e9875913b616943ce85b494ef10a44a84a758d8a12e2539cba3177129c6339865a930326044a24a6f928a126c53047cb8b6e1f2a536c6c50b821aea535c61309721d043ea4a69928a05b44a2847d1175299e4a381dd14cb13fc2714a6388fa0a4a52fca5f128929864a281771071297e0bb84a310711e9e0a4887a8f4b1e9c3d2895294bb12742354a5b893a128c3c747318e621c9a52cc483007a0cea4c7c22f131e08c252bc6350d79295649b8483026629540b7818894ab24dc2418133057e29440c44a53930224e2528c16b095d215642a8942949f0a2c13746538ca6194425843cf87a20f3c2574a4d824e292e0a189aa9493049c0b189aa909719444254a47905620b42584a458e5a2212520c82b1481142628484f90c05017602c805d01a9290e25789310241222e445888d097102260448932831724dc0da803b031529063978726930311a44cd847087ab0f544c048bf926609f445f4a3f857a26ba51ec93f09fe01f41c44a3b83da07ac2574a39926609f403c80ce946f0b044d74a35857e12bc09483dd03d628ce0a089aa932b0fa41f384ae830f24dc2468133030e26540c44a31836206d42594a2f810a0e2244bc897128527d649b827d024e06224e8c03302f600b24e7c831106612c2380c8310c931d1c44243af90120ebc49f452f901614bc3808648939b24cc06b897101a1271e23d830d08d9270604080d28c1b355430649bf9a6635122dfcd271a0616fa4ddcce119e526d665c8cd2933332e466649879926329a2bac57518f925766348c7c92b331a464147d98fb225624adcbcb17c125565e58be6923719545da4919973e2ed248acb9f177516be2d78b9082e305c45b648af96a62db242bc17116cd21365a98b66904f209c4e88ce2904f20644e78cce903320644e68cba903316ec4e38ca88b7716a44ae8c948b5315d44ad8c7e8aeb20642ba85a90b7630ca40cc81918d515d6411857513822fe2411c719137e2f8a38cc67913762f3233cc655136a2eda32ac65513322e8232ac5af130e2e4a2d7c5a70b5e2df22d3c1710b4e2da22aac5010026175c2aa41718b2a05c45aa43b990420ee21b8c3710f461ea41b389548c7b0b8c16b88568ba7148c41986971099167e38c859e8b3b208c2ce4599922a18f22a1c91b0b310ef648c8678853b24644574095853a0252178c3bd05e10bb62a182ec8a9b15344fa45658a9a2b7c2b2882715ed16562a685950ba62b8227ec65509f9275e4eb84fc93c719544f14a2d93ae278a515cd4f1ac128a66a68d60944f353c6af4a259a9a357a511cd2d1a7d) (ReplayFast.packedGroup 6 0xf7c4a14bc3928a18445e0c47b08d12eee67b85cc882712c420987d4891f123c2a34bb7926600cc06a4acb932a2b2a244c4890852101a48fc9050fa11896312861a91e723cc48f4bb58802101c09b847f0cb90f6e473867f1685033606a897d019902f61ed83dd095d02c605880bd12652ece49a80f312d603d20b3c2b7144100c6056816700612eae3fa894297430dac1b7895097272e4c4b3893e92db24d4079896d0b9101be0378097043922e6499807f0a911a363b5876d0d19167e2cf88b8962f33943b8cb1719ea1dc24c7c021003224ec462808d131d21b65ba886d16ed07265ba81c916ed1f8e49a804f0fc52e7e4c7893a8143027c052821c8137026c050821c930b2dd45bb8aa913091a36346868b09610f961f284b8973b008400f8019118a2a625c9ccdd0746337a081c021003e2bc4577810f020624cc3028934950f335454385cc86df32341b78c8e85630ac415780f286d7323c1b58c8c937b32344de8c8e937726ec2df4b9195520dc2434c90d12851da63b4886893bb2b9449c48a3927205dc451460b927a277437641018202182c4994b8f928610bc09f80dc92cb25944994b8994ee0434089891c839b07342594b878432027410f4b7d99ba2b2466f4b7b92762ebc4b98b7997722f3a4dcc933158a26e253ec9d3162a29f255bcd49156d277e4ef870a96e700dc0da819096e3277c3fe4247920a24ea121c2470486254254cc5fd1531231611d88c487932ba41e44b6f926602bc31f4b6d8836060c211430b86e60af41858aca96d300cc19d4b678a0e0b1c4ab443381fa03fc21985fc950311e454047a197aa1e845d78bb884d709ac4be8262920f24044834aad955a1b3c25c485b824e0642130cbdd04c22f6a39fcd511aa6110c42d46d7978a1b5c5e343bf877e1aec39f87ce966718ec59948918fc214c2230c47b08c110c605580ad095d082e218844b128612cc448820a96cb0ea44a8408991ce02225afcb151a71228e25185568def1bdc451891e879311dc4948b2107520ed41e449b193620e325aec4a3138d2d6e4a1849b0835223e4a1849b084510fe21f888f128525ee2fb85f5096125c649f82c712e103be076897b01dd2d6604887cc949705d45254567875e200c1c644d38bee24f20a2c12b0a7624f42fb814502ea24e20a2c1450a76134c26c85670bea24f22b3c63b0ace250a596c8130f99051626b81450a7624f429185f70bea12c425f8b2d16752d2e3478b43920a234a59dc76b0e8e2212596c5f70a4617d425885e312660b344b8872f02562cb24b8c93f072225c41c54089927e0eb4042838c808b01140784087810e0222474c937090623a2598cb3b127125de347890311a5159e2b389aa91d300f40c44461861a23a20a2c145127e148c29d893d097e17dc2fa84b108c218ec4bb4b2d859a052a54ec123047622f24bbca410e4e0b34095814a88c3134c26c894308c2050c49c4461825626ac0ba893888bf00e4573420b800612e20a2c5230a7624f42998537097e134c26b8b3108f60514230845f0bc617dc2fa8933096225dc49e85f70bea17bc105893492ef0eb45a588450ed61c02422c2c912551d963a588848417148c25887671272125424d89430e9218ec4228a9d0eca101c1c483ff03e20aa410580a7023a254425981c11272010c14481ac8bf3238c469414588f614ec25f84d309b22d0c2328144859f178c2fc87c5168905165a1812b127a26ac0a282cf0d1e24ec0908938859f1dbc0a48523127a17dc2fa84b11272050c4a1863b0e962cb444282cf10fd21164188b46845f24ec1198977045d0b3e42282cf07fd2d5e49c81a912d606aa5aac12716a709f410c4b5182560ffa5a5c2cd12562d26166872f07112d1e3b38a44968b24cc01c83ad01a92c961d68b24968724e40ba846c968305e423649279026249a3a6c74b0e9a109259fc039096501762f185f900b92cf62f185f90f8a035a59dc04316730a542ab4b378bde24d20a2c9051202051259ac8291667240446947c58bc617bc3e28932828b250c0a2893a966314ec598808512652cc62f1893c965f048c09c89aa816302c42f98934965b24044694b2b98f2325c64c871318ca2572594c9471526180a593c90312f1190632082c8964b0b2423d833a9647062408b89228237086408d821c964303f407f8950963f07c42594b1d88f6157a3aac94712061d52107c20f04120ffa4dcc0e70b2a2b4c56c4341867226e41a04b1b89fe0e2256ec3af10421ff255bcd5b13a6276a54ac52709711d961668765110915fe2bf8ab694f315fc54a4a1f8afe29e24ebc57f13ad0ade15b8a1e8b7f2b7415b85be8c1b15fc30647e98afe1fa23b8c2b70ee1279e49689e68fb32a0c3ec45ab950616aa38cc92d0a8a1c645f345b1950616c2506ca83141915ce49685728ab324b42ac41718a8a24b40b84305925a0c1240cc545150624b440c8ccc8b5324b454185450b5115d62a2892d150615d248dc92d0a8a246a33cc92d0a8a19e22ddc545125a2a0c2dd8ca690af15144968856904724b42a2882296331514496871917c116be49685450b5d169e49685450b4d165649685450b29039e496854501cd195649685450caa2eea4fec00b13f928b62bf8a2c89fb15fc27e49e38afe278a4afc57f12bd274e2bf89d294472b745114a2195ba28822e6c2b70b99)) (q (ReplayFast.packedGroup 6 0x209e3a7881f0b8e24343e646db93b61e7224fc49f15d113be4a384ef0a1e13a2304c4ef09ea25422dfc50b11c20ffa2bfca330afd151651985b314f102c665180b10db618242df8a830a8a24b44138cf295af28cc56b4af58db602c457a4b99946629e24c3cca3130d1c6605886db0e3128566518a148fef328c3fb4171816205c240ccca301621b6c30488188aeb02c436d8574923702c436d891a8cf302c436d867890af02c442b482381621b6c4114b1981621b6c58c45af81621b6c2d745a78162169a073c0b101cd219e36d88668cab1b6c058865493fb1b6c4fe400b8db6002c5cc8bac8eb328cc3ac479d94661e725cbcca319552e5636d8b96934f1b6c5ca48cb994632b2369c8cb095d164640f85910f1d191636986450e6513ae4a384eb134e138a53ac6c314e9314609489aa8b7704cc27d83fe8b531b6c65180b10b52261c5c585ba95ab28cc4f18ad4913b21945d7443f887e149444e4c4f97a22e6c48c4c4d91c2021449f4c4b8db602c442b886715be16ba624c24d12a125564aa8578988f04f42134c45825630525c6c1f1026a12ca02fc0a300be07325c5c9bd18f128ce51989431b46243c6d24a339b4614746d24255977e1e82128c25504a212ca4c6c12914651b6e5c581d717191a464a284831301077e49d8bb1177a1b6a0ebc1df127a1a440eb893a8807101c4c68402984733946114a7d99d229f2621cb5f1a9131063b5876d09610106020833a96d30eb45b44c39875a30e2528c2c9029505be0b78a50987f256c3ec4461896600e42304c3d859230f2020c587008224da61ec4f9080d30ee1648342987300e41a24c37933226ea1fec2c907f909165e28245178d087e27d821e986b24cc04083ad12c930ce146816d04ee02bc29d826e953f0f4c27d8a9e986302c449a8adb15a6169a617c48508d52abe44284b0937304ac0904595918a08d22bdc0b10b2a26e2058caaf0af602c449a49ff974a2ee44ff4c2d8be6321253ecbbb14f92a7e23e8a9e8c0b1a0434184b0849717541258ae88b2b1654073860515b530ae1ea8b0c93f7120c235481b82ee293a3ccc79913f6206a614ca8108e114fe49e8273127a077429f454f858a153c4c68406984f12cc16386dc929f32344a78c8e984b15e45e78be4949732345258c8e8d971b2c3274c238ee234d21c8c389013e0e422bcc6090af11f6630487d88b4318242d04a0b8c12282a2aec6090ab916a630485a88aeb18242ba45bb8c1216ea610c9050cfe25e250fc47b128915fe6a089430b6635242bf8a2b1a6a287c69887f51ab5307e49e853b089d30764a283df08d9306e4a283cb08fa11b260cc63702922d6c49c48418946210260bc131085e1012550cbd30f4225cc55042a1854a0a842024c158a0e086221fc43f088212ca1ecc3d9128925f64a2848302da11a2227c93d15f225f42274c1396ea19cc5bb4c118e821f6c3e94c0f991a1ea464749ff90ca2f3a1f2c33507ca198a27bc4f70a8d21ee4a1887b13fe21f2606c8030ec61ff2207cd41081e350a105cd511aa6224c10549d591c22cd2332c66513aa198a0abc1571271302e1d7880314b1302600284b8980f026c45c4c05818e032419d443d8b6e10f2601c14b08f62ffe08e8406973b1d5c59a489f80fe2e720acc89f1285055e26b815902ae2ffa600c943028e2d6a5ffc981128a11ea5fec23f047225425fdc08d12d9181e0a4860697f309fc376413f927608ec09f822e97ef24cc13a8bf297eb0edc5744bf3926603e445c4b6587662d925f8c6370c352a365468942970b052431b89391286129c20d4a8d894e1a22304cbf304fe2fc2182c30516c62daa105cd510416354a303c9cf15190e6e303860909710dde1bb839b0961159e40183af0ace06841c446899286145c3444a65928e175c532404b82de012a42fc933075a00f438743e788620f9a0dbc85f128d06ce0db81b312a101be04d80a100de02a25c1cb4f115e24dc5bf8b81136e2d844264b159a8221e46a1472b8e562212527c1cf149d2bb649e827511fa09923adc7e50eb52b864a183ca9413021410c4a058c2612e43a287d491df23bc29649ad941228145e28bc7177a2ec44d68bae944709d40ee826e93e7251c2d189f312d1288649e817715c105ce0958172922724a457645938b26250a15bc2b7122517462e889128b57174451045798af216aa2b9c57317050c161828b8492272c5451145b3962a34ea2d8c5b1150616cc63b47038b6231ca2f9c5b118e1173667c85cc830b161c0c245dd8162177449a451d9226147449d4283816217cc49a427f84fe24dc1418703126517c605885f112692b2e00a8aca9533008454c4bef926603ec21880d496bb251c0ef8b2696532d744a24b0f927e141c51740898a160222585c51716512a56482893b12022a4c587404b815a012a529c17516151cc64158730949b294c4a249d182c629324e3c9c7128917ee18989d08aab250c28b85fa87cf00342aa4031809200c2185c3e70615292e3d1894f0f522a52105c44d041509ae135893c87c70f8c5254b09961224e2586cb0d12892fb634086210ca2186a337c66f16ed22be4f388ae9383270449940f3926a023407949ed93da24ea5f3c90112d12f8e473860297c324143014bdf87c20f8c2574bd98d0a168a5ebc9470a76138a5e6c8ed135d2f2e47089469793) (ReplayFast.packedGroup 6 0x1cf40c785e1033624cc05b8af28a8b33442a2429b987e25cc56a418995aa246c0c442678e2631920c4c973187d00964a2893708fa24e449e816504e6063c099819b03120a6c13381db03b200941ea8611158d063e49b847d126e09cc0c74d1f926e09f4474418f8266063a1bfc2f706fd34762e387d09a37251c34789031316180c1ec8a3295db2a6c5764aad939e27ca2d6caad000609422bec5ad0af927de3e889f70f9d34660288a5a9a2f18ec4bb4d158bea2cca689c1d70d0a1382688c257187d342e27584fa820f041c5784cc18b4216c265bc83d1105302e0578cb6973b1c0c64249d983da245a3e5c7df0f9512a64ec84a88c9317dc5ce45b58bee17d44e78649096114fe2fb85f512f6291c397876488c724dc2da8945090600f429f8d0b1982302c23189f50c2200f440987fd075e17c451c4c0b926e16d468589451816204c3fe4d0f850617bc5f989349983178c29f497d8cf629d434f461f8c3e186a2dac9330bc614fe49b8945127a05b42418cc10a7e16d401e89f511fa02cc30883eb12f916d649b8cc1128a14fc2ee89328b4b16942da4d0d8ed625ea685c94507a6330449b876f0d2224e2684c8e1168515166748ce517761512683cb7b18ed34164fb8afa9393272427142298452254265bc27702ca32da665c0e71099330e64d8b80981f33244cc4031806212ba36bcc971932303c4ae86d7187d17362e685d08a8b1dc42a24cc1998224e40c34cc1928a14ec49e85e3126532be4098c0c9957250c486874f10f531265cd8ba3122a32ba5f5ccd719d12ed63a88896963323ec2964ad5973619e461f889d163128ae0f68a0a942b03e407e80fb19950da604680ee84972ff41b48caa8493092c1248ae8941724ec14a860e84af2f145e3825718911cae2d98d490ef6356c5158ad487cf004c00a83e687a31d9c395417387a207640b945b1941616c22aec55d0b6128365058a0c8eb3157450645ad8eb216b22d2c7590b49232e4658a14972b232c6614b81919633022b9c57317290c161828b948b432fac2d049a79702269a1e4c481079126264c48bb499db33b44a34d038bde24f2630cc61128d30ce0f48c32959700445654a99803e2a625b3c021003a2d9a680c5d91279058e1ee81628cfb20b433e440f881e35020c2c1370309294e5298938971b1a2c416863710950b963a882e485d31d4417447c78f8e313a1bbc0a517190c3e187837692b731bc3ecc95b0fb129f666a8a7c99ff111422385fc8aff32f466b8ce9136a15fa36ac93516421b544a84045926a03ec022421983c601e410c4cfd80f2245a322caf115de1914087479992862234319879899f713ec2714cf999d2332466a42d985b226ba62ac5fd0ac52e5e62a8b9680eb022c03a4cef99de1dc258ccb190fb133de2238445096531a66348d5099eb2f6c63b40978456025c1194cf3904203c24ffcbcf12a91f1e3e389fe995732ac4624cef99ca1d7e6648cd08e33184c445875f097115e638c857899db13e42eb84ea99c7222c4414ce18bbe17842584cdb861212c266cc5c10fad334e4338914999f3344674857e92b7246c432895a8ebf1d1439a875e956f0a24151479d8f3a350c55b4b839706269a64ccc99172d333614786ec97332d7c5cc4ccb81fe0f3430486dc8f8f1f1c5e74cc795b6039a662c369096532ee578810515dd32e62ea833e9313101c4c4840090231ffc40887fc996f0a441374109810212ca083caef020e04223e3c9731761112e6a88d53104a113422587c68c8b00141cd416382c61912654c29501d9090e3ec824312b531ce5dd87710ba216cc5128c7298e3352456b8a2b1a6a34c43fa8c7098c716cc6a4456d80a215b233ec67d18c524b66468c8f181e24b2595cb4f126e24e45b189b7195126f65cb89bd165532c66408c9682332bc408c8aee995f313c4328bce822304445c44be996422b9a5bfcbe90b41103e6a1840f082e100a10fc133043d073603081cc882b2dfc4d3440b882a102c2014c97992e2e5a656c07f0ba932ae1b18bfc995321344334ca783c2078c2574287850e0a8a652c8210ff92c4e49e80af1625328e4d0822c98d331a46a9457f977633942bf4ca18c6a2234315864f8d86193a64fc1dd17b532564338ba48aff1dc42bf4c9390ce2462648c7e912ff25fc3ce498792ba292c4c34c8b98de3202644cc97172e32f2641c251000a2ab2627cba5189d31fe00281a698fb2d7c6c88c7297cb15e45d28be5189f2ebc5bd8bb9189d31ee6688b1698ef2f942bc407580ea14aa63ac8c5044531ce6a48c719ab62b564e98ad4821304244a840bd89f604cc24680bd07fd208e41187d898d712342dd4c69889611342594c679aa210fc6a941ff83f607fc1ff4c638c6e18924c6c049015a17ea36ac2890ac519160f5898c8b171b5432245438a86162a27bc281076613da4d4c0af04ea26a25a8c4fb16a115d62ba8361130d318628784f309d1317e4ae898698bb24cc19f854903de17f2077c0ef12692f664a388e717b1316e04684b296bb07740e78b5d1275316609589aa8f4b32343d28c8e98af0a2c49d47a98f520cfa57dc7df15f531561b88c968c931cbc3244c53927a073c57c4bad8e5e1c02128cbc504a22f1a3a1c9431116220c42a87430c6a12e2541c127135529e629284b8946704cc2df49db8aea261a496c7a30971)))) (q (q (q (ReplayFast.packedGroup 6 0x263465383d3059232cc162836115a62b1429d8bdb19e214cc29b8967199213ec0278adb01be364407a80e1057e17bc49a8933131a329c25183d313660b146ba85330a6e013c26286170126004c67e807500e202440b08d5f0baa025409882a11276185c16285ef126a34fc59787fb0cd905861ab88131a7903d6272832100d235bc07680f5052a0a2407f80fb0bfa1cfc12885271a52243414d82c50bde24d4499804f01ea17f409880ff01da14cc29b83d30946067c09e89c7032a05841278d73012a1dca14dcd41102629fc6098b2901ce279c182800b02e235a45d489ad0eb22ebc5de8aa116fe17cc50887f7142e05a45a68d6316c62bd448d8c4f12aa0a6c63689590346325c5c082e686430afc49a8933131a329c1e984af012626e45da886912750bce0a4855685cf32f466a8cd119d23394639409586422fa2049c2bf126a24cc4c68ca7058a0f4c02784a3095e05d44dc8c5902561e740a784fb07a624d402784a3176a3164173814902720bcc69785fd012a0a3c5d98091012627b44a4479d82720d5c2fe832481c30afc2f7893512660f4c070843102ea2ca2070c3d301c22ca2346c61b109604dc202419f885210ac6b940e19aea14ec5ed85ef15b6039c4f3830500162b1449a893315a605c46b48ba9135a0f4c27d85370a660afc4c68ca7094626cc5a080e1195e31943ac80df09ca0b2465982c506c233c44b38cc9009e36440b48175169a12bc6b18af50a0201a45d28d6f177e1e845bf85f314221fdc50b8ad7126a0ed42138bdb15b6039c4f3830517522e945df87a116fe17cc41089671992013c1aa878318821e1c346819f170a250c6a08cab121a34c43e68167144a28b42be86db13a6356c6a48b5f177633a466a8b81034631b463b8c4f0f3a312256bc5ef1aea14dc2998933126a0ed41e980df094626cc5a080e109f60afc4c68ca709ca05d42578069084e259c66482c9196614ec5ed8adb01ce279c182800b158a2b4c0b88d69175226b46578c650eb20d840b48b4d15ea2e945df87a116fe17cc50887f7142e013c1628d6f1ac620846788d9106aa067c4a18d41121a1d3c69c87cd1a62059c5128a2d0afa1b6c4e98d5b1a922d7c5dd8ce919aa2e040d18c6d18ee313c62486a50f3b1abc263c6f30dd9109e6a88d53088611246b943338b662b5c5138d35145a34c42be8d390f39038615f89330a6614dc1e984c7098a185c070843102ea2ca2070c3d301c205d459440e187a60afc49982c5131a038419683b51042128c2578d3d00f201d40388549012209ec3e6874f0f06250c56e8a771aaa1182192c321064a2b9a196c32d06662b9a129c253049e12ca0cfc935188e0a240cf8426988f172407e85fd1712311a213ca77084d35d61e984a3136611c26b9c93516422544144896c9ae304ec11b4d6f926a24ec5cf881501f623126b6c93b052a348a6b5c1e113a135a61518d6795be1052597c28312f62e346af4369926a0d1c1b485d481c303842fe8d3b095e05d40f08b2e9acb1c143764d619ac6274a6afc943126614cc4e5853706420c945f48ae70a1a17f409e843b111d355609e84209a9f04f44474d4d827a35160df8b089a230dbc68849f1971a12c235bc6b70d7227c449d4d3f8a1e143449d8d39128534f63a8814f0f9a12bc0488d3b83c601c25f4c933064a0d745f44d39971a14fa699c5130a1a24a2037c07f00dd06ee13d81ba8b87170c3e64c31986212ca4fdc16913f5348e49d851716f3051c11541819276145c0c04565974613de5bc8c768527120c1494481890213da151c8af0aca269a0ddc1bb0545037e1e9830d1a46037c2518b411365315649a80e918a934be49a88a918a9348e29d84a3061a2982579c53b015e2bca06fc4a301be0c344d9847097f704c445e813508092ed60ba81e1028631621dfc9350bfa12cc5d9800301220efc3ed87ce92271d443e648a982b606641ab43db926a03e45fd4205915211c206fc5ef126a135c26c85e3050624cc6918caf131a0afc4d982c501be01d425781751651037e14185e3126624d44c6868f09b212fc26484d70a6614dc0a284af00f201c4102828f01be34ba102c2830bc624cc49a898d095e01c40488079120a013c10282830bc624cc49a898d095e01c404885f70bea349c027863b07b6018c489856310421932102c9431a5217f423085630a92204c102827b176a1f32697c6ed1a5b09fc2a44bb594ee2ed2489c27b061a03fc2fe80c9018e04c44898447080934a669489429a5717f460b89429a5304f421780dc9a4f1a3c4e78d089a4b08ec6184d238bc624cc26c84c909ae17bc49a893b131e33f40a2898d095e0afa690c6130c3b18cc30e4063926610c4257807100c6046c2fe85489a3705e441c4d0189462c1c41c8cf782ea12ba618c13111792bce0bb829114452b1e1e9847094071a14379825693c3180c50185a281e724d407c80f284af27843764107979e1682082caf115de0414083421586d6095a0fec21503fa1392315c0e70af62b6c6808ac4820f040c67b81068a87150c2b6449d85f218ac4be4463814212ca012c463128a24ec49c849b1286009449b847d1a35116e24e8944804b24e4012849b1289063e4998ac5186100962318024816f326c46540259276250c4a38903126e24e449e8165128a0094229845b146625a4301883503ae) (ReplayFast.packedGroup 6 0x344a0ddc935009e11ec19f817502f6075c1e984fb090206ec24084fb06b20d7c0eb83d30d1e1a2c271897b0a6e000412484b5186106ee49d81bb052a34941a58369135d02b605685e31265111e49a85fd0966022c4b6444597fe0ffa21ec0fd01fe17f409883ff0802111c54040ad815a0f4c25189c6869710f425742ab888e0aac15484450bfa180425940ad89f617bc49a80ad07a6011c0bc85e3069632bc23d8c0308060cfc0f785d50bfa17c41a3434b808e32bc23d834b067d14c631d8bf0868f24d45f9827f068d12d60ba817b01be10f6653843100e903b625a80ec8827189c4be4347926a013c3f18ccd0ac502b605683d302f22ca2056c0ad07a62ca2056c5310a7602b42f189330de617d437684d304ae17c4299853711ea18b41e9804702f605a422c8347107a20fc41d89cf148e0cd432e86630b0e17fc4798caf06ba0cfc19d835b075a1f2430984fb159619a421e43ab8d7210dc53a4347995e011c29884590a7602b42f18933067e0d6c1ae816902f61bcc12b89350dda0a3c26985f10a6614dc47a83d309f60d1c56583ab114a2284421884f087a185c2fa870d0e0a2e3469c8891121a154c209461792760f6c0dd443d82ea05ec49a894313061c3438285530d3624d402785d712921394153843d0c2d1a6e3e487c30c2a1a6c58c443d90421b521d5c8f50c5a1bcc19a865d0cc6161c2ff833b075a1be4397873512f62fb41d5843d09711be647a88610f961f243ed83e48a630f4c251847b08e102b61e984a3015a271a1a3c8e111a6132449a804f07a6128c22c85e312662d2c4ea871d195e24ec694833f052a0da2179c28f05e502b605685330a7614dc2f78935009e13ec1e9804702f6116437c85f10dda0a3c2f18933159632bc1ae833f17c209241ad827b180a22f44a885630b920fe409883470baa02640458531155a037a565c1d509aa329c49d8001159625ec5c689428df302b422c85330a6e13ec023827f0df224cc5c28caf17c30cfc12488bd044204c46564b8582f6011c0ea84d5194e24ec0008acb12862e344bd40ad87a6128c23d8470805b02b40164b3d9a4a11ec19f835f06b201ba597c13b1a892bee49a893b052a17c42f1897b126600041ae833f07b6037c1ad85d5011e04ec115850f1ae52b864a385a312d2075c54a4add80b206ba56bc5e504552ace13d895088ef1fdc50b435d88ee0d7419f44818a6612020ddc93b052a07540dd4aad898a26ba0ddc35d06be0d642ea88c511ca143c28a8ae9164206ea448c7fb1a7113ce1ae835b049235cc279889084930d641af8248940b329c532498392860f7c4c684a3127607543448295028e282c16e82df0302290c4628203041200e459e494989fe02141d685d70725185e30b850d0fa202446b9490782d228c40d748a99552304c25c4719921a184c66c871884a716dc34f424984a60922435c295130521a66538cfa9097243457d479d8c6e2fb2023c30d008d1e0e4a386850ee7239c4f0406f918a01bc25946e79202252a368c1d11371180603f80a888c312bc49889b887e7251c4708aac849f241443582951275024e4a3868f17c1011e04986e7008d024e02381790126251c59483d9049e252a1f8c943028e223a023c0470bc624ca190c1bf0965056e0e5815a82c30a54300404782c2024c4a3846112020d5c16282bf06420f641eb83f107e6252c0eb8d25117a231402385ef126a263421885fd0da212ba190c09308c2058415f89b3058a251c480835709460c844dc85ef126a013c14a898d086212bc047881501f617f44628d250d0e1a3c46746d1811e2052190c1d30641182e5548c13140911864a183cb02c217bc49a8093128e250c251819508c21a14473835716161c740a78d290bfa24d402784a30506205404780df138d11862518161032a17bc49a898d052a013c04989471286051c15f8931137210c4257808f102a17f411d8d25152a08d4285868f0c050efe2fb89ce8227043408984b282b7056c20e4357928e1a145f1432181be11b2173c7510e390a860b48c1a8537241c4a341958396056c0ca424f92022b8210bc95117fa09ec10e419f823a085a0cac943028e10820b0c29b0126251c49d89050d1e0afc2f7893512f20f6425181610156037c4e3416182c2024c4a3893b120a1a3c30188e1057e26cc16285ef126a142c4bc83d9094606544d982c5128e1a3c2f182830bee17d419687551a5506565948b0d02ea10c44108947120a1a3c30188e10a1625e41ec8195100e0ebc3d687d5123e02440cf8c170e9e250a0cfc9350bfa11844b6819f17e5065649a8821128e2414347860311c2142c4bc83d9194a178c2fb85f50eaa2ca44a180df182e01e42fe85490f0609fc3e6824f0dd90586049894712762414347860311c226cc0ca85ef126a013c285897907b2128c0b08835106e25ea0b0c943182e05841488d2e82c326cc1628935009e128c0b08c170c161bb42fe827f064a22e41ab8751077d0a6e2f18932849f0244147896c833f0a3c5fc41958126251c49d89050d1e25e41ec84a3136611c2076cccd01d90586454828f1a5e315422c8c1681eb05dc37640eb852a1b42070c9431a861dec55940df82f633da049c30d01250256075812516ad024e2f183d30bde24d449982bf012610c40ba8b28812717bc49a8d7501c232bc63282bf1266)) (q (ReplayFast.packedGroup 6 0xb6c2fe854882a3046c00087570ca6186c0a482bd1272054431b893b052a1acc3a7890108a505461a18b5b07ea05446578c5c88a7234c3dc87ce8687101c22984228377272c29b85330a7624f426c84c9097e135c0b781bb0bc624cc14782bd002e000400a85ef12f61b8437189350c36234c0a486ab127608ac0468caf120224e444783ad0c2211ec1fc892a8377178c15e88e1050617bc09883111266005c00889af0376057c4a441bb926a24cc04285fd195e0eb423d8549129230f4422834304f60aa41cb829712a105be15e84d7097e14ec0b783ad145d05be49e85e3126500c601884bf09b214ec49e81bb0062213c54f89cb08fa16ec0e58649097e136429d816f0bc624f20b7c93317f601fc259807902de14ec49e88ab026611f413e8b73127122ae2f18932837706ec2f18932909f14ec49e85e3109d0d9611d823d04960d941b684b2909f24cc4278031097e13640a2807f16a9213e26c8933109e109c49f864909ae14ec49e88ab1266213c4c68938915712bc2808cfd127617dc693484f8a7624f42f789348e5709f450446f9927228c4259813d16ad0c662fb85f50c761c9c2584031806214ec49e864909ae12fc26484d9139617dc2f789350bc60a0c2fa83188b7b02044b24319926624e40b4893d0d0a120c01e898d06322ccc47385bc8633250c213893f063224e44a1849b02d21a1442789cf1a12093c49d896b028e348c04686f8863323cc45582c50e5612bc44884b31462010c03283190ff523ce45582c50bf92336046822a913b128c1868ae49123022c544484f91c6273c469460f927617962fb8d26891317941f344578a7624f42fa852318821c2a094c5e50a5500c629d893d006204a449c85f711ce1a144e58d150ff6250a094c53b127a00c42f188e712721a1425f84d90a6e272c3b784570bde24d42fb870b0bea0a0c4048b33128604a469385b51276148c14a81470c1e1842094c93302d2122450a872b12ca01e4308403180621dbc4ef8933097e135c49f83ad010a0e22018c93f127214ec49e86850c92135c25f89cb0062272c4274031928620fc23e83ff0252178c49983ad0bde0e2449a807b006121860a284ae909f24e424d8ae4907f238c59a46498a7624f4324893f107e02142f18932907f192449f84d7097e14ec41f82bd127d20fe1c4893d075a178c49946498c920afa41ec5e305062bac499483b912e24e2324c9cb0a7624f441d8001090628cc32489cb18d520ee4a18017002a18444e589390ff7126c57247e384fa2314037812d11791f2e09989208f9324e4251804f10d5122e1d8848a871724fc4d8838a8e9b24fc05289b10e991f1e4f3893916c62dac6b447a19746077c5df8aa08e9b029404e838a8e9306fc49c473585920e4a397c53b0c051cae0a18c508cab250c09e8b57024a1082056c57b13ce2dac20a8ba50caa1f1c05646f9927206ac5b68a308dcf24d40478ca88d370f641e988cc8d1701e40dd4679809212ba334c93515b62b4c42b446187aa1182331c9450796126c23746178e92291203ec00d0bae01f42954601902e3472190cb7516ee24e455883208bff251c3478b268b0f1a3c4bc4579928e24044bc454d83ae0632245c48b0a9913d646088c310a913ce4a3853b14cd12d649e8275039e2bda213c933010a09f442f43d18ffa0da63b5897a86bb2b14499893515b62b4c56a43339a861cac4a140ad8af6279c5b58415109a219c6248b9b0cf215e444e8954808f0c34056804706660f645ec4333815a011c3c1833286b724741a3c2dd08490cce19985e312650cce2f88943008e02b44a384a3066624ec0a3835715261c746948b6d05be17bc49a804f0bfa205404780df049d0cce0568947008e239c04942ab826210bc20040478bde24d40568947008e17c42f185f50bee24cc15583d9079627144a1898b12760a541ed80c31202075c3ab89690e96142c1e88d2519710aae2f189330bee17d42f885ef126a02b44a3804708f60ccc14a83db195e0cfc1af83590baa231409885bf15c218ec4e782ab12850cce251847b1682178c49985f70bea17c42f78935015a251c023893b0d1e0fcc3aa8403128610b4215842f0bfa32bc19f85d517e60d1c13d828117e9068e4a388e103450aae48e840281af01e406b42499a4a01ba0ddc13316a5068e4e785a28187251c31d86e6815b02b42f18932815b02b41e984a3138d030609584ae815b17bc49a80ad018219ec49d82950d0206ec657804708f60cfc1ac835f03ae17c44bd83db000212cc06f813b00d208ec11a40c18bde24d40238caf08f60cfc05681d709f6068c14a8b3d1a4a17541ed80c101860cea0d1c17502f606ec4b38cc90bae32cc6578c6502ee2f6c0b48b4d0ab20c1400585ef15b6039c1518ba9135a1d641b08b9b17462efc3d08b7f0be628443fb8a17008e11ec19f835906be0944240893515a633c41ad835d015a0f4c251893b175e1a3c3458bb91b222f3c63b8c6d03462e0466a8ce9177617442f885e312f62b140008af501be24640348c3f12b2325c65e8cd119ca1dc41248537098a35cc2138d6305560ccc279874d0ff61f4a124c47b07a6128c23841bb995e011c23d80ad03ae0f4c2f781bb0cf61a041b484f504922bea1b4c1bb0cf624ec340868508f6075c1e984e509c614542998afa849319ec49d85370a2a) (ReplayFast.packedGroup 6 0xafc20389af030612cc499833f052e05741d480610296101c499896f04f602244a884490c79052e2a4820f156e29da094c93b131e0a54259804301e220846068489067e0eac14b824a818b24cc03f8d0f040602a40488813120a1f32051c69712f501c64708311000217dc2fa897b139e174c469814912022d6c0a78d0912760eac1b2833f08f5018e017893f00c614ec49e85e31266263426b84d900e212bc29184570ff216d2038c50119fa183a031c53b127a272c2f18933131a135c25f84d90a6614dc23d80710a7624f44e585e31266263426b8063014614ec49e85e31266018c166898d09ae0d2c29183188147250c5da834a80e3300c0a5812b095e10c4448807900e2024440980890c9a250a044c40712661b74219842b085200e4573854907522aca031c2cd08f614ec49e802f127e272c01889370bc624cc4c6824d013e135c25f84c909b214cc29b8145095e018c05180c50a020b1416685e31266230c044872717f6194c259897b00063482062c50119fa24ec2fb8d1681471f0c460892680c724f42f1893308620b1416685f9007203ec051893d127e178c49982c50bf203ec01c800312862634257850108620b3423d80c51186022459d80630ca633f4573827b12f624ec1d48a770c2618c434640c5926603ec21887c1075e2b9a051c6d9075e2b9a04fc53b127a178c499898d0252027c0a282e7057e272c26b83110252027c29d893d005e24fc01889370bc624cc25f84c909b214cc29b896f07ea0ea406280a3053e300c23d8209080e0aa4657833f052e073455b895087eb04a429d893d005e24fc4e58031126e178c499896f09ae0c444d7815f013e12fc26484d90a6e0a0c0518c03087a24bc25942e780f212ba051c00112f600544c680a30ba624ec0a482950456204c17340a3802e204c051429f857e052a126c53b127a272c2f1893309ae136434783f5127633f452141298a7624f4017893f0bc624cc4c684d7099213642fb8283025209343478757131e0004430424d89b2135c017893f139600c449b853b127a0a0c09485e31266263425f84c90a6e093446188e111ce0a7c14181290bea24cc4c68001002e0c4415f865312f626bc0a5815f026e10f430d85490292080c1178bf11286204c36a429f895e05140958940849b136426b802f127e272c29d893d050604a42fa85f70bc624cc4c684c90a6614dc370893d0bea17bc14185f71266263407c8891014a02642a48bb3173e20841038d17049a0a7c25746e1828a2ccc4a188130dab12bc173829f1ad90b9e048864d0fc2250c3e8873909360b9a0d0c2bf135d04a6295812901221f840d0429f81460afa126c943093605d40a1888f16ae0aa414f814d12a1028e2578611135e1d443f087d2805f135c25f853b127a14cc29b89cb005e17dc2f182830bea18ec49989cf12860eb40428151059e0b2423d8735080e309c0518397138209ec53b421d84f6093410e466d81021bea303c8130eb917e64a184b3123a353a244cb590b910b4e6738770805f0b4c29d893d097e00c449b802f026e294431184d70bc617d44bd893318820eb45a4870085a714ec49e80850bc624ca017c53b127a00bc2f78934814f17bc49e402f85a624cc26c802f010a029c4828939075724ec14a8a94814f00bc46384bf014e294426b83ab047a1d34684893a875713641698933005e122426b853b127a14cc29b89cb028a1844482893b047208ec11f83650756004415e89af1292057c16788c488a724cc15e82c3086212cc2fe8b448757184449983ad086212bc5db803301fe17f449482c3068900be1698933075a12fc0538a51006224dc26b84c909b214ec49e89cb071622f4042802f11a623841c4874d057a051449c898d095e17dc409850107ce02443e687510e9e1d1c5ad86530c0d00be499808509ae12fc29d893d0d321a5c3478c41127608ec11e81450b6a00ba1c5c6850bf100be49983ad07120af401742d38a76178c49e42d1847635c2165c93b12720b4416982cb05121b54584882102920eaa0d0c8130fa100be4ec838d071212bc0d084b3005e2fba0ddc29507b505461648c02814f04c422981bb02a200c449b84d7097e136429d893d0cda24cc042838b102617dc1d683890342029c34789050f7210c4370850107ce224404884b30fa21f3400187470fd612c43298a56814f24cc2fe83ad010a135c26484d91276029c67e8431095e035401784b3131e24e23dcc9050a7624f42fb88130a4605141d187d30fa21d1c54246e1926617f41d68431176e12ba053c4c909b2051405380a5045d0e2e3368933010a06ec26b84bf071519b629d85e31279192607181171611114e29d893d0bde24d21a1c8170cd906ee1a181ba87eb14ec49e868f1276135c26484d919fa12bc0a280a7047a08ba1a1c53b127a0d0c2fb8756837706ec1a1c7470ed622143dd870a837700c449b853b127a178c14185ef0bea25ec329861b0292148c49a893302a2135c26484d90a76272c0dd808519fa0f9c094893b012230643a88452837712bc0dd827f04061bb4117893917e2037c024894309360bca0ddc933010a24d40b7c933075a00cc3874151837600c449b816f000212fc26484d90a7624f44e585f70bc60a0c2f785f512f61d5c49989350ca61bb413f86f313f2046c0a883f911c2234c48089431076))) (q (q (ReplayFast.packedGroup 6 0x2336241803d12c50b1e163841f883e0e1a464c56106e108ae651822a9183075c46048c78eda132c17082d70bc217dc5688307126a232449e89450a76267449982831026240446688c712f2233c18888d0919f251423d83d90e9e233c1ec8b291271233e4678b0c91932514464893891e7240439389ef12f11b5e64b86d70f463232468c93d04ea2a6c38348cf88b61e3a466c2911271232616b82e115a224d42fb82831599231e0eb8275117d230e3b88c0f19cd230626e8978917f0a0c3748706896b24f425a899d162522de2e087df120a341448f48ad928e272427348ab8292051c35a489d8c22087244bc9370ca61972448c51d121a06dc49d486b928a0c5c5834869928a126c1ef846e90cf25143a68861808e24da0d7c295009e06ba318c5170c6116f649985fd0b7a12ca427c93909362b8a3f9c27d0fe520ee0b48ace8437141c10d4819926610c45f942ab982e26cc15547fb99f6251a28ec51d121e250a367c8650d9e24ea3f7c4fb119e251a020c30d0081181e04886068ae715cc5ba83050ab22d3c5a6899f16ed147e4a1893b1222147a23fc47f115915ae499803f0ad5195668589468c6318c44a3453185ae14c22d7c6551271018e2d780628fcf21a44a3424f849e24e23e5cd0112891276180849c8f871fec4a240eb81d624e20ddc1bb126901f60f1807c8c2f20ac30b40c590560312150c49b05411f06501893c8f7721ac49c47b9965e24e21ebc3d713711ede2f1893c8ecb0fa45da474d93f62512149c30d05251d262f18d0e8d7f116c45b44e1928e1afc270473791a2251a104c3750411122e142848a8d7b22744a244a9927612a435e46d187ae1b4212bc25712791cce0e98cfc80970c5c02544bf897e3372393cbe7128d1bee4a3890111911b8600e801906411586011801f06410ff628588e70ac224fc4e183fc8db334c45cc46d5852a2cda039c93301f201cc4b246438e662224321448d826612342af46d3928a20e44cb84708d1b1a344a3405b88f6016a346c73d0ea90446088893e8cbf20a45f345878b0e251a322c90d157118f629389a28c632a4c585860f940225e20d0cca712620682306c9e1128d17fe48087d48b6b1dbc50f89808b2b1dbc34844d98a0e0b043e54425928610944c98420870b0e1466d44d78ce6197a264c0a5013208b225fccdf172629ea22bcac512662b6449a886715ea2dd45bb8aa90e921912224c169126d10f649f82c9161d0fd6040891d0805044615e838882172e24088810b12390d6e07c89c08437020c10d4237814a026411b43478292155a165c2cb128d0b9e14185e3117d0b6e2ca893a8597024c5008afc849b23842d1424b928a05d41f680f6843b251423d83d31301083e5e684ae841301ec4ec41a18bfe24ea0a5c81312021d3c548414588f630ea094c5c90ac6024441089050f99038e3f387ef12a503163968764816317f42198346805f14ec49e802f0bde24d2056c819137602c44b38cb48147250c1ad84b2813f24ec46284b3117a038c117402f805e24e2044c4b3058a1b72043c9bf0c1901c6499803901f60342031c0ad18ed00c640987d2805f14ec49e89cb0bc624cc4c684d70992136414180311122018c3a8802e80c700bc3a7894316b6050c051402f80c614ec49e802f127e178c1418933006203e426c84d7112201c42fa85f7013e263425f88131a4e1f4c3d783d10a4612bc062829e806314ec49e80710d1e17d414185f700c6021c017893f139600c449b85e31266263426b84bf099213642998537028a02240a5828f02521d4440989050fa61f343db87af0122345c1e8852b1286194425782db0dda17e413f81a08253272c29d85370a66136426484bf09ae00bc49f806300e20514044814b05120a3c49e868f0bea0a0c2fb80870bc624cc4c68129126600c449b84c90a7624f4299853713961d3c3a38943112e194c5c48d2d0dd9068607d8548829724f434785ef0506021c2f1893302961d443a7890512862d6c44b842d029204f448e85fd000600e402180d50b920ea40488a770d720704165821c829717d414185f70bc624cc4c681290bea17bc14185f7010e263440989050faa1f343db80911a2e14ac4a184af05b617e407d80430b9104a64828813010e1f543e687b70f5e024468b870b0a56250c3b786d2814712bc30881a0811314ec49e85f500c6021c4e58031126e178c499898d09ae2764257861100020afc32989af0ea214ec49e80710d1e17d414185f700c6021c017893f1396178c25f8caf1026241469387cd18061abc23d86ed080e09fc62e40718a7624f40318087005e24fc4e58031126e178c499898d09ae12fc26484d90a6614dc49d89d9011212bc00080a3025224ec49e89370bc624cc4ec898d12f6148c257814b195e01c20a5c93312762764308898d095e24f42f7828308f60afc20389af18061d440c185fd0a9224ec14a898f040612cc1d5804319e61222094c29f195e01c2044c93b052a132426c814502822332031c09f0a7624f4017893f139600c449b85e31266135c25f84c909b214cc29b806300020c440518089005e24fc39b853b006224dc031893d1396178c49984c909b214cc29b807081130a7c23d82bf0262101c4d78751030610f414185ef0bea194c094800112f617d414185f7057e26bc3a88131026e03142988943195e) (ReplayFast.packedGroup 6 0x59c54386d8878b199449b438b88b6126c38d4319813e178c499407d802601f2076c1d51a49027e48080ed1026249c18c83d1075e136c2f885e31202249c2f780ed0632204c1e883af0f5624fc4a2809f071602141e244db8f560b3458743c58f5624fc27c82cd07a60b1c1c383a302a224d425985fd1689027e26f84cf1202249c076831910260f443d5893f09f20ebc16685ef126a17d42fb863b0bc625141e985f1010a2bfc16383a3078a006c098809f117a25dc09a8852878b12cc2fe8b4486ab17f424440ed928a136c48085f10bde24e41e9802f0b6a1c2c2918813124e28f404883d3005e16d41d7869705ae0b8c59987ad0c221a5c16b82e3166620dc46983d30e9e00bc1e280ed127e0f4c01788b502ae0b0458740ed86f2298c49b86510f9624d4027893f02ae0b0451b838906aa27e407644f594c621821bcca5f06f10f1641b869707a600bc31983c502fa271442e8568878b18cc41b83d3005e187430d8937078a11f441d84f4916b22d406f89388ac7282425744898ac6208424443dd87ba2d42469c50b11a5136e4098b55127e240428085f709b61ff44938b690f562ccc34b83188dcf24d402786e689b717bc5ad8b53127224d400a800d194e01e448b84db0b692d6e4098b5b0a0217dc31d8b55127e24ec4bb890116d3249c3d687fc96b72d4c3b7821d12712d56409874f001a004c2eb89010be21f340488d3a8d1700540068ca70d152d4e01789449697185430c87fc92c3040c65d8961034d2d2609a88bc810f021c4bf4b3d8c2a1ff259dc02f0f052ce6023893e966b0e8c1c342218042006413a88c500fe073c1104a979272071c4d5c939052a2a5a09cc12302720fb44d54b2f807e00f432e42318462251a596c5c7102e1f32595c93d015e2b3252fca5f0f1d2c9e0bc846a937b26dc49c495d937a325a276c0851829098e14185e304c5129627f848f89ce00bc1ef84ec8767325c64c8b8b12b90a161d98285091d10e61db84a508712bde57b893e963330fc3708c13190510f649f83ad08792c1e49f8af7194d2c1649c804f094e2ada546c94305be2a3257ec04712712bee0f18ca7057e02f2564ccc70545263e08b8722915b1fac0018ac88cc3263c330486991c622b20d6c94502d221a20d5c939035a34640d54af1926602141d6827516091be60b48023003e006c24d86f895070fb45414a338bc624f2451c9050e431cf44bc4247848e252a2c0c20911d90b5649b82e105aa229c2c088968d9b147448084e082032bc457781030202292a2eac2c908f60f2c22286dd0baa30e2120c6cd048224ea32ac939009e228a1c8c28d09320edc28d8720871f25144a383d30ca908c61ef8a32814b0b14259409d8722027425b8230813b029404e838e95ef0eb45044ad78a3a241456b4aeb82ca09b2571c7a116fd2a4e14a82911525139e27389cb09c92b2e4a2841713961af239cc0910e712b1e34b873d18ae24f2266c3d90a3a133439b403b807624da55ccc2f12892ace3a58aae8c7b18f425f4a3d8e9e2cb21c5c82907150b764a182dd085a1092508c93f06ea28f21f4c3e91ad50f3627d83cd09d1283e5078a1117163212547cab315b6039c5c18b2b151d2ace5598ac50af62e0c5958a8e95671764559484d928a128c4aa46f58af6213224ec6f50b7223d424e4ab79272051c59c4ab383ba24f2558cb6b08292ab65bf81dd17b52a4e5bd8cf4951f07740ea8bdb17c92a26073857b15b6176c56249af862226ba4e2c45b13892a16414857894f70c4c5b4492f8e1a1b1a0ccc5f50bee0da4497405f80be17f40cc838691a724044694a7981ce15ec56d85db158922665de8bd2912b225444c895294cf31e43898cb09283251c0f48a329107304c4a0474d857a296222bc84d08ad105e4a284a3061a1d320dac3d908b6105c441403b807606d44914a45948a24e22c2c585126d297e197879694af171c40b8436949324e402789390286291625385568b23116c24d84a3128620b4409874f0b86291c62085909467251c28b84e0945f050452442bb85760b6230fc6330c3d28560dc866b126d1da625887690189282649f808509fe0442501c9470d2e15e24fdc05108b6155a4cbc3d90af2265a1a3c3470c491a1e11d868693df116c23749eb82062aa463f832093c311ec567447388f6128c23949d98c7623ca2c2c5850cb927565e0894485270c3449c84a30526346c49b43339992259c6688ce919ca2eec3b885d1066510ce219843508762c824e4c2d505ae3104409878e938b1b4c5478838937305dc2f1893c936300bc434499f8af2250a4cbc3cb1285264e3e189428daf325c36b8c8e90830c3442046f188f61bc24c7c9eb0cb511463c784510f29262e1d783d081d724e40bd804901d5124e4a18493085210924c1c53b0bde24f24b5c12b002e329c27d8b8692d3251423d8ac692cb25144c88a5e8c9f189c32747d78b821f7c3eb4955928a264441c487d8e9e21f21a1c5c7121a0d0a263c67b098d25065548a790641151e67f8b2084530a5c114427984f2151a497c4b10e8e2aba494c9a3000612fa490c93702d2347a3a0c6130e8200c2045c08b128d247e28e890509c114ae31d85788117273c47185a280ef01dc045852a9223142c27c8092921f1474284406588fa198a01bc1b5008603ec01b805500c9233e24a84a112a1)) (q (ReplayFast.packedGroup 6 0x67a2adc50b10d1032649e8707133a156a063c0c9018e0d12396c93f00f60e1a380c72d0e01276649d8c5b05b527260be8938937b2b4c0b8865516fe041c5568bdb1772302c5a68816831724dc0b484830315269e05b81a511950f3e25783cf0256157a481cccb1925214e4418c92901f330c48b81a59716320202cc83b187d00d602c803503491ef665987bd196902ae49a808f009e17f4055880e8d770d6442940d7926609d406b42f38d760bcc35b4585926e229c2c2488d82f22ada41cc3cb080515ee2bd89a716c61bd2220c441107121ce659893f197a335c50e833290e3204c1bc44d78b06135a294c52917f91c86481872090df334c61288bf10c3219444648398ee224a467246d39272013c14880e88cab105456f80e6889316cc63843e199262b7c41d415987c20b7c0ac430790de21cc4388449060d126649d8a3b1ad90d364a2849b04950c1e1a68a47060e2722224c449061a2512224c449127e21844a2849907b21b4c49b865510c20f6453789388cab24f40238938889320e422444cb92720a4432a4449905221844a383d910e2112449d85c5148e132c53289450932092c49c483990e2112449d8829128e171452384cb0616329a224c861128a20a44a3844903aa08c2224c3d910c224fc4a2849913b220e449c8945089226f24ecc30d12892186415882d1052251c4a2853b12f624f235ec9450d7a21824dec93d128a0c3453749b38bae264a4d8c8a303bd25064a3853b1281264e28b81d5094921c64388a3c911b2ebc64946cb8ede0c344098a5e8ccf223433386ca880b126c4834401880a26cc2004977987a111458f496b92762ec443284f79772041a122cc651986245c1b88c810ac209146368c9509ed039e07389a716c6332a48cc817192a26f45a646d993fa1b621a3c82d068d02c6058894282e328240b84917993a2e0248acc9d1729232e64e88ca91e7326c5ca47038e06283a478c703190d17ce2f98a0e918317cc64345a197a2168245fcbd118ed22be5de8bd48ae715cc5d3400b8ae6002a182c305174d228e1828ba8913b0c14005484195ea245241dcaf51231205e57a8ba48af715ec45747cb8af6279a073c0e7115d175618685d481eb05f407a47c79146251a3dbc9d9128d14ae295894688e70c34239477d87962782163c2c7127d131e263893c8ecf22744a240a7814e24f209cc175027105560aa814f0822101a0b5c16b15051d86575893c8cbf197c4a347418bc624f237cca85128d0f361e68946849b09344a346878d0e24ea37bc9b1128918ae420894486b70d6c499461f91e21bda30bc3010e81170e0eb88be819b0334499455d8df224e2273c4e7128d115e416861e83a3074451743d7902e170a18ec3d911810a86007896a851b1d8430b427785422512130c091147905962f7828d04c2178c562857b13ce0c1404f8947126a1f1c5d48165116a30cc4a24165813e251c49c8261051a24d42f18ac50af6279c18287c70f960a44057816504ee16c4556826f0a762512151c77f0efa1972146c5e3158a15ec5a68b6313ce0c1415187cb126e098449c809f128e0a341308939013e251c5798944851b115c4bb8ba519822dec4a282750a7617c440d42618bc62b142f781e597b615ec4f383050f8e1f2c2ae8b7f04c225da062c7670189029e5ed8b630ae615ec3e387cb0aba2dfc4bb85ef04c1027e4a28939013e029c49e8177051a0f2c4a181e51206171c51e41e5814e2f745b18573107615745bf862b14f21f1a053c09f128a0f4c04f8685132e251204fc94516c615cc49c80a7133629e43e387cb1752079449c8945014e126c4a185f70bea027c31d88f283cb24f45ee855d16fe22d414582830ce1029e0f2831d0f8e039c0538ada863b079449e8bdb16c615cc3e5855d16fe25dc3db8ac50bde09865b18939126a2b6c5698c4a83cb251423d8b630ae624e42ec8c6502ee2c3407b831306220c7418f8a790f8e1f2c1308b630ae629e43e38ba9127205dc45a828b03ca0f5c13a846111fa1c1c03c85e3019d09862d88cc116fe2f74130891704ba24e418f831d06220c4c23080790bc6033a48bcc4f0bde24d456d8ad31896178c5624457958a15ec22b428d97ba24f45b18573126a2b6c14680e70aba1f1c5bf8ba9162622d2469c5c10fa11b664d686d88f570f6431d89928db32b8c2ae462b9752077a2ecc5d916c615ca2ecc00b146e176448b8a0d0db22e6c31589170eb22f744a289390bde24d446989c5012602bc4a382750a16238c473893f08f60b241d680850f5623ac1c3844503e21d2449246d9975e27e436c45d990761d645068bdd113217645d44a37974e26b43ac8a0d0f422f7451b85ef15b528de07387c69413039c4f345d98f8e039c56d857b0bb22b124fcca890f8d27160bb82750a7617c4527497797522e9412a49178f96234e54487c68c572f6c3ac87cb0c561f1a44cc93b1762219444c48b592762ebc4b988988a6319ec17186510c4214c2429c2c5067d20ee5d8893b0016219450347cb80162ea44d647ab80162ea44d68a0d03be1a3c4cb46d997522ef45504665926a2b6c5698170817b28d405e46618bfa0362146c0af0cc20a343384661975e24ec0058a07135a25cc5cd8ba68c3b198449b45ff8e9e17fa224c047089106ce0d989228ad3325c1d983710ac21f6226dcd311432) (ReplayFast.packedGroup 6 0x33a45dd85d1163e1b344218cb686f325141e981b5102624ec4a286910b2a1ff41d78127062224cc01e89350c2210c451c41b5871a02fc52081b5126e2e344bd4303928a0c343c241b5817e0e341818945082e120c0b4890d0e9e204c3eb888b036a1dbc1f583d913de32ac31a837887d71d3c48687d711161d0c42a87810c6a1c621e3c67b0de618b437686a10d3d0e364a289430aee126c1ef89c902d205dc49b83031276145c2aa838d128a0f7c49d8147069a282c30886d6871b24d43e084e907ed0c0e4a2802b0aee05a449b862d0de602fc0bb89c907be126c47a867b0bde1bb402e870d0e0a197445088a5040a1dbc30b88130aa62d2c53a897d11f616dc535852d095a2252118cc9516c6215a05fc0bf06560c8c181893f126608c44a2858f126a16041c689450b0205a4241869113de04521c6c9370de618b443d89e5090a272452689ef02290cbe4a283230656105c251830d126e1bcc316887b13ca272455c4231928a24ec05f832b06460c0c49f8933046202fc49f858f084e24d2118c9370de618b443d89e5090a27242c78935131a08c447683e7121a204c3a78b58846311a44f781158e9e1b2a05fc303128a24fc499852110261d3c05f82310bde24d44c6829504121604366811506e6175c06f8523028227ec587882b12f504564998935127e25142c084ff09d502fe181874f128a24cc49f83ad127619ec48685ef126a263408a83ed11da175c03d83e7012202fc3e787eb09fe0e3208ac93300560cbc181893712762e342f78935128a263449f83c71276243433d874f102614844a283eb06ea0dcc2eb80df147a162412585c508b631041bc86ad02290fae27f84e2878f251449b862d0de6128c1868293040a017432e432f927e17bc2138934836b06d44c04303926625144a18577127e05ec1a685d7075a02142e4428d86560c8c4f2405d8606150c2b5402b928a32bc01589330bde24d4146893f04120174028832f131a23b2197c933126a0a5410489370de6250c290874f10261d8c45386cd065e0fac1b980df0ffa0f1c07b43eb89fe13aa1e3c45b10ce0de43ba83c6865f1f2429084a3065e05ec532432f8f9208244aa402b851a24fc02e8943126601443b188130e9e00ac197858f10ce24d410487bb09160fac47684310bf5122e0b480f6805724cc146893f00a200ac1f583ed0bde24d410484310bf623b2015c05d12861d3c2908169051a24fc49980510d9a138428785150056250c3a788130b2205a407b402b926a0a542e084950916196c5608b21005612222e0c16901ed0a362e0845b127601744a1828d195618dc4bd45c1927601744a185c1126e1bcc3168b8d05aa24ec409874f051a243425885c50f9917061e9816901ed0bce49d867b0b821b1417946c1964212222c8c45b0b222c3a202c90d0b8a28f202ec9450d8224cc3ce893b04621d8c34283df093624ec0a3851700a21c2c2f7883f0e0225ec1d7893507e22db46b6822f052a023409a84b3080a24dc04285d300ba21f23cec93f10263032360ccaf0f39001e37787050d82001a3cecb55128a24fc3ce857696ab1d8c3808b5b16a91e761ef817516d11d2e3ce874a96d305ec5324b5b906625ea5aac67b11c62d0a589cac50af624cc56988171a0e2bcc5ed441385f20c042094903926e2d34554890295070ecc65e496b96d6195208ac93b121a045243ec05102922c22433c45b09461e5a359cbb1150624ea32cc6590a321aca28fc81715be3252093c127024111ae50489b10a3e26dc5a6881712d506d60da846a8f0b219c4a243858f0a1dac1c28caa8b0326342c04859851617c4137465b87a62c4a290c685107d147e64a896a85e32ee453c42e585ca147c178852089b70d5c65a87f71b1e0d5c26d864b996a330a313cc9712290f1e49b8627074a0f1c32d8a1510b2192c4a1845b10f92d4e2188446814734a40514b4794f2205c5dc4b33927e0eb403d85c8950b2e745424b279552069a58fc93b176221946598c651992203c6128cd518da2a246408366963731b43d1480f92763194616880f14f231b2541cc9515051aae64a8cd28d531aa435587cc9627058c6764b0f92862a44671487b86560c8c32d48678946219a3d1c8f1101d1b5e4a2847b130116162c2893686cf319456d8935169a24dc64b86d7191a323c080891b06ce1e8c44146ad8d5a1aa443d4577928a0f7c2bb45858c5a1612560c94507a62b0257ac49b183925fe30886908fd325fc6b187e894bb29744e5846c8c4b20b431245c9927e0b2427c838886f724d404680f90b91094e49f837b04a527d649b893313ea28e42574aeb875e1ff2571c237113d2a5649d88c51529232641d8c3f18ca317c46485a8959f141c39a4ab792760a545bc4aa1923a20e22e6ccc912ce33446748ce50b992a2649f8cb312ce32f466746138c261ce2543c17b1271092627d8248950b0d84661456590ca1592541cbb914f321946124a63973621ba52fc5130a1a25424cfc3d90796267a527cc17184d28de0428b1a82c3058449d499787a6265a517c1030641283e45a8b9b0f41230663688c08e9712c43a58b46941b09f4099847d13f305a45b949e7927224ec07584988cc7121433149e1812201f24cec177159d191640f864492b331bc4ac477d862605ec3be45bb88fa16ea434c9451682272c593419f826a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134c10685f5148e35045ed8d630c5a1bcc3a7881318f2364463285d919e223d44b38a4109c6178c2f787fd0962194c49d8bb1158a24d456d861b0c662d8c36a87cb0cca19a45698149036a11ac17885f3185a31b464089a7045a32cc1228a19199233546748bbb056e11243b88ce519a232f41b38c9702d20dc40d881aa845b24ec40987b10f7e1ce428c85eb04590836106876b0ede3504290894703da14ec4e588130a8624ec2f78935131a08d45a68169024e122c13086510ca6262c2808a3514b1098663285d917b6150c29085e3158a1f2c3b585ef15b6199432a88a303be2dfc2f98cb30fee31e4616893515a61bcc49d8bb112ce23d46b1862d1b2233c44bd87f9105a186c3198b6304a624b41788cc318da28646408c97197a335c6748bbb056e11243b88ce51992334211acc7918ca14844a381ed0a762f6c2a185e3158a1f2c2f78adb0cca195445181df16fe30b42ec85f3126a2b4c49d8bb112ce35046c88817177229e46368c81134e14b4659880f143215143288368841b05044868b8d1882171451e4141927e14844a38569127608240f686d5131a272c0ea856302820484106822f046a14741304563927e0eb42eb85628ad317bc49a41eb86e624ec0ea85d7148605041068232824f07ac09345459966178c562876b17b6358c3168c6519e225ec416861b0c662d8c2b48cbd19ae33a45dd82b708921dc46728cc919a114b629089470a8617bc49d8935131a18b41d68209010a14b432883688a5b14844a3893b0daa1dac3a7881312f6148c416861b0bae12bc0a482bd09f20e4c3f087390a3208aa28fcaa9119113ae2f7893483db147c3a788130a42251c296898d03da075c34086830cf6310449d8a5b049613ac0f686810d06310429f44eb927e160453241ed8bee14b428f874f102614844a381ed0a42251c3b7821c83db296c2b588130a4213ac49f8a410ffa07b45c6854483db290447a82950a42251c125862d0de6204c4cb876701ee14040f6808f02f2291c258861b0292196411a87af0bd515ae49d8b8d0ad624fc125898d0bae02fa2b5ca410a8b17d42584543971a3432275c98d128e092c2eb858109fe13aa296c5ef126913de49d8baf12e613da23cc2c914f50ec623a849508dd09e623c8505076209e228fc5e3000d0f8e65383e3095d07f64a384fb03f9143e562866889c729045c6897a83fb251c27281fd053e329a256c853187d090e1b5836f0485122e10483ad0c221d34257446991da03da233cb6300c5040656d893507d6040464b42f18f962dac0da88570a3e0bc2080c1010fb1105e31a8666804b2aa46098024834b23cc0d2891487f72ebc49d8c7907d6325c0808188870b13ec1c2808887ef31e45ce830287d731bc640895c871b13ec155438589f6305a1bcc26713b50cbe3778d6485f30bdc62f4241978e09045e24023804600844a742f785ee0be4496430185fe0c04496432b8032006c4a7432782a61c72191c94711c61a142d18467106625ea184c9430c060f2c28e8b6c8607330c1338b1a800f001c4a388e30d0a168c233883312f506e61888204836b359c2bd40078bde001a012cc090641001e00381d5004900ee4a2898d007500964a280251266001c49a898d060606b2012c0251266001c49a8945131a06b649f81e10bae2c1a05fcb330ecd009649d85f51026009449a8945000e24cc4c680bf000e0d340f18766817f250c5c68a410962163423d83eb07b226041888ca6807723b44bf4025804a24fc49b8427126900960038caf03f231e456d8ac512661f2c3328655114622d45568a8f173a22744d685b10e06251449b8169136e2d3c49d8973175e24d45698c65007a120c4748577007631b44918b23128632044d381b919420dc464b8915097e14845b18a191b2202fc62f8cf1197e335c6748d63128a2eec2e8857f07a60fec65a802501ed0456405861e817f246c64f8c3e80bb33243d18cbd19aa17342a2402b85fa0bdc4d1400780ba163c02e832b064602fc4998935036a0c240da8ac50f9624cc3328adb0caa228c49a805d06562ddc17b82f9125a02fc015816518ca302c5ed89451ac60cbc4c6848318f206b45098b630cd2325412a8b7f185a02dc08a805d0b1a02fc0da8a41128a120c0d6832b064e001c2fa84b10cfa18dc486881319560e1445988b1124e1f7459e411592761acc6368c81192e245408a8209196632f466b8cf1143a33242e685211b222a2208ac94502d2120c476869113de0452184c9370de618b443d89e5128a121418481790ca2263452084b10a0223b44c089ef022906d602e83230656250c0da89370de627940bc8576836b251424181ac80bb17bc4a283d30056319405f830318f206d456d8933126a2b4c56287cb0cca19541bc8b4d031e11ac61681650be62ec440b8bb9126e18b4379838d0a4236444b38cc91276358c4a283f702ea27244cd817717b629e463689a71902285c5b1805d06ce197448a820519aa18446748cf10412023c5dd8d6d0ba22c7a1fbc9330056059463281b515b624d45698ac50f96199432a8379169a063c23585f31762205c5dc89370c5a1bcc1c685211b2202fc181896712760a545208c791ac615dc07b845b0bea194c5b1805d0cba33c41fb8bdb0be2288a1fbcc65185a1d3c6648bb1127629e463689a71902285c1b3891519aa) (ReplayFast.packedGroup 6 0x2b1440b8d0718da320449b8b63175e0d9c48a85d90be6269c0178d911ac617c44098175131a01044a18cf101be053c4b38a19194e332466a81010666175c03e8077197e1294048851d0fa226143ef8152832733c46648cd50202175c51f82bd0ea225243f0803082a706244c3414f931a24fc1d685d700f6172202ec17717b6025c5a68559127617bc56d80e7114622d45bf8c6518f230b42ec85f3126e2d8c379867b02ea05e4316804112860f7c04e898d093633c40a9819303722cbc19a81a111ea259c2fa814f03f208046c88cc90c2e25f42dc85b7158a2c4c38784b918da0eb455489a7190232cc50b83fb1ac601720d0c0150ac5064e0a9809d131a329a0a9c937012e05d4020894307be02744c6849b18ca17640a980150372158c49b86f302f218b419a881302ee2f6c5a68559127617bc56d80e7114622d45bf85f316c619ec0ba894307be23d44b385f5029e36445328cc90c2e32cc4be87f70b7216dc50b8b13097231b45548d630341054e0ba809d131a037c0d88c650bb205dc5ed8097169a156449d85ef15b6039c45188b516fe17cc63c8c2d16c6332c0a9819316ea32546838c6d134e01044a180df0a0205d404e88130cf60f7c4c688f512ce053c6c88cc9142e28146598d63034106c649f85d71665068663c8c8119e201741fd85b5158a201c3fe415381be14040ba809d086205dc5ed8097127617bc56d893716c61bcc33d80f502f201044a183df131a126c0ef8501169a156407388a3116a2dfc49d867b175e24dc4a183df036214044098c7918ca17642f9867b0c5a1bcc569894319e21d442088153127e32cc47a896703421fdc34f8cc900621aa42dc8a17130a1ebc56281890ffa018c1f58d631a1a31b402e85d31b2106c620d81b1127e175c2ad814f14c9077e21084230ea214740f58813127624dc47a87cd0faa0f1c3d781de83d724fc2eb855b029e29920efc7fd0b6906c6289851d10261c3438289370c5a1bcc03c8481086606c43b787fd100e0ebc3ff880515ce2cbc450892f0c2a154c44d88ee8363204c60888f50a3a24dc31686f307be0814597833514fe25f424e854b01aa09ec1d48d3308e1068635086a30f99054e33d85d709c2156c0a7c3bf1685025e020894309360f7c28b814716da155404e814f1026010449b86f302a619ec04b80f482a701044a1849b07be1a2404e81d50a2e051c505822f01be054c108848e829f05040ea82951286145c0a38237113d050659880950965025e35886af12860f7c24d86890ea21f32030c46508b2250c24d83df0a2e051c5b685550d12075414a8517028e126c505822f012e037c09a814f0966018419f4101927e32cc65e833280c301844d5409d8bde24d2020c1010a42251c5658101008214844a3809d13962ca204ec1010c5501060808041126e2e340a0898d008e24fc290894702ea175c1d6897b0e6228da020c141131a040449b8047127e14844a381750bae05e41d6862d0de60c3449d85810412037c15e8a3f034224dc023893f075a0c3429089471276082406f82bd160226340ba85d70b020b6414a8179009e1bcc22c804113ca1ee449d893f075a12cc0ea808d013906861868937094608145978349068105062f78934824f1dbc3e141018202050449b82e7127d0406520897b1026050449b8101093614844a383df007a148c4ee876f0c221ff403c83af107904060a08937090600f40b488130a42251c08085f50bc606c40d0898d0c6e32ac22d8a5d0ede0c443fe85f1075e27d2080c93b024e32cc63285d902822d3c2ac85e3158a15ec45181df126e14844a381b118662f6c5bf85f30fee2ec46a08967136e31e46c88cf116c61bd43598c6d1636320450c85ef020232f466b8ce917760adc0f587711ac611220f5cce5199233420d8c5ef1269049e0a089370a42251c09385ef1269049e4c68581024e122a0a0c5f70a42251c0f681410d021a0c0d0893f0cf624ec0d88209052a26341d686050e6208d20d8c5ef12690686620853e828306c4290894703da14ec0f589831026134c5c68141127e0eb410689350bea12c4183874f155e0b342f8890d0fa61f34048822d131a000425782cd127e0eb40d084fb010a04e41f1838704260e8c1ce8924845b24fc03d83e706ea12f41c4420d921a31042e28a3c83d706c40a08521128e07b40f589cb127e24ec36a898d041206d20f5c5ef126906d649d851703d6264a0d8c141060e14844a381ed0a76134c316874f148217d425886530c3618cc0d88c650bb214844a381ed139614ec0a0849b0bde24d45698bdb09c62b6c50485e3158a19940da88a303be2dfc3b787c3169a24ec5d88817177229e41068521128e05042f78935131a1bcc271893b0daa051c47a862d0e9e204c11683d10a4626ca106cc791966203c106898d0de623d4183862d0e9e204c328861b0c6621dc58a87f908f6094c3e68a6b01220a3424c8791057e1ea2106c96718ca17cc63c8c2d18da269c50c8c810bde1dbc271893b15b62ec42908d910a8a11ec5a041b190ee21e443841418a42251c0f6853b09a6272c3a7820d0bea291c0d8893f075a17bc49a898d028224345c684b1155e0004424887f010a05242e4837509aa175c06f8c58848b31e46408ac5126a109c1b341418362050211ac93f139628dc26281ea836314844a381ed0a76)) (q (ReplayFast.packedGroup 6 0x4cc03f80ea822b24d407d80430911042603c8924820313ec16480850abe30f42228735042607c45f9892481d7075427d8c748147250c25380a281c7010c079891c81ab05c420a40c58fee2862058c17d08b22cbc19d408b81c627da036c08f00da179a033c51d1226109201bc169052a00da020c947120a0d5a003c0070bde24d2003c041000e32bc49f405d8bde17c41ed4007800e178c213402d8a260a6421c4007864602c449b804100ba0314003865112f5001e49b8945000e011c49f8067127608243e489910de6010431682d500ba031430286d5114e0f1432e803f005a23b42eb84af0576022c4bd40b18bde24d2045c04f0f7217c42518625068e05240bb8a9704ae01de0dd84b280cf010449b805d171a03144bd405d926e25140038047127e017403b85ef1269017649b80410c5a019c32888a710260f440808041126e1bcc31682d500ce194440983d110022514045853b127619ec06a897b0e8e17c43a0817d000e13ac02789430946229c08a805d01d60a2408484a3128605f402e85330a6e194402783df008e24fc33981a9131a0c340a180b1066e21a2084c4a3128605f402e8047127e19441d685330a6e013c1ef898d061a21a41988337016200c40a181a9038e19ac3f583c909e214341c38b6d021104063bf861c81d724ec49b878b0aae040433a866b0292221c25489ed12161b1a06ac6e300cd022e0338945000e250c1ef829280cf01044a28007126e24ec27586f3114e18b432e803f005a17c42f783c50b0a013c4a18047127e128c03385370a6614ec263828f1a9a294c0754067800e25144a183df10d6010449d8b550ec6204c49b86f3114e18b432e803f0bde1614275804f008e24fc2518aeb011605dc1488a6f0dca019a058c5d70ec617d440984b115d60f4400084af00f603542fe80b1096e159a016c04f02f60c5c01640eb92860f7c1d6830d061612bc03d82cf01aa111c07f80fd01620d641618d330689019e1a88066811719ec023893f0de61bb40a7828f02ea2922003c041126e1bcc31682d50bea022c02085f50bc6251449b86f30c5a0b5445380eb018a18143298897000e14ec12b89370de618b402087630bea03ac0628653078a0b543028945114e178c5238897096218943a580070a761bb420688130e9e064c22b811502a622cc3bc879682a71d3c3b188130e2a1c5c2ce856d0f2a11443c786df0c86162c43188750eb623ba045c9470d0a022a003c74f0ec6204c00387950eea1ff2075c5ef008224dc379862d114e204c3b1894512860f7c24d81890d121d440c981470a2e2db42aa85f5126a0a54075817d0ca22234329884f02822cc402880010a4a023421f83d10f2a1b7c4f387750cd60e9432740eb8312250c4a2893501d60104657893f04120a541ef849b0d121d440da89370de6229c316865d078a204c3b18193128632bc49f894505aa19ec5aa89410dda1c340a987750ff906262f789370082204c31688a7031219441e881a1008224dc379862d114e204c3b185f50312194c3a38193128a32bc49d84eb05aa194437183d102fa19ec4a1849b127e195c02e81b1095612444858a6d07861b7c25c856d000a165c2cd85fd077a166433b8571038e12a435a84b30d92024433680a907461f4a0d8c76310261ddc0a941a18efe18720a9c7950f2e15b42cf815283271e7c43d87948313010449b876310261bcc31682a30ff9054e22a86be80ef250c0758076820324dc2c18a7081df2d3449b82f71826040462f40778f92082403b4067928a294c52280ef12aa05240488067123e27b20a7c0850e1e07e45324101926a2b4c56d818915e62f6a04ecaa911060bfc36f409783120faa020c041128901f649d8147145501de4a18995151a12ba02ec13d037e2d5a020c3230082250c02e83df024e204c5b880411286017404e849b07be2b94188898d00ee0174020894307be049c40987fd075e17c401e8a3880ef0fa4257405d8082250c1ef805d1652025c49d8baf169a1564020809d131a2b4c63285d918f2054c017853b13062f6c56d8b6301ce228c45a8b7f0be630b403b807d12ce178c56288171a0e31b44d38c8106ce245450c8311002e36444a183df1ac6064a03ec017002a158a03bcc7918ca054c29d8bdb012e2d342ac893b126e260c56d80e7114622d45bf8c2d0bb217cc5b1802f1b22204c02e8baf008202745698cf1029e259c2fa85e3158a205c6838c6d134e32041b38915143201dc328865307a2358c3a3807d10e501de2fa867b126e14ec269802f1b22204c4a1898d0936131c2f8832f051e1c3403b852314a634341e884b100a220143a384510aa600c203bcca70bc6204c67884af00f2332466a80771ac604020a7c04112861d9404e898d095e053a03ec7b1006101de4a183df09fe175c03e8077091e024428e87cd0fa21d443f085af08a625220a9c05d008215dc4a1405d926e01044a1809d131a05d402e8047127e0c2c2eb80df1665017663285d902ee2f6c04b8b4d0ab224ec2f78adb01ce228c45a8b7f0be62d8c0ba8baf0082250c1ef809d131a2b4c63c8c2d00ba00bc23289b91ac6364456288171a0e31b44d38c8106ce24540a981a112ce28640c941a1927e0eb42eb80850b91054e0bb8bdb012e2d342ac893b0bde2b6c07388a3116a2dfc6328c79185a0274569805d1372) (ReplayFast.packedGroup 6 0x17544a1403586a2251401484a30d0a06fc01f809d138e0d4449d89050d0a2514017860312f224d407c84d300521bcc07a80350be217d4147800112da12c404883990d3a1ada04ec351128a00a434281bf08e600fc1a889450052128c34281bf0de600d418a847b08e100fe49d893f000e24444a180290baa251201ac0f5051e0c22014c3510052231c0f24029928a02740bb86f300521b5440989350ec617c42f1893f075a250c01a8019003e0084292808101f227041bd85bd019a0974028803f0cc61bac32e83c10c4218e44bd87470f2900d601a80291286051c4a2849b000e24fc04e81b102ee0d4434286f30daa204c49a87630be2178c1d681bf0dd608dc29c825d0292250c24d891d084a0fc43a8851d0a221424092847516420344069803f06fa262211bc935128a02740148177135107962fa81b586321eda01ac0291286051c4a2893f013a06c41a886850daa24d42f885e3075a06fc01a808101f227043c6825904e20e5c11b851b161629dc1ad40358ec60d4440980070d0a25140df893f075a178c49a85f100521b5404e8943028e126c0bb80350a7209740a48943093624d449f891d084a0fc43a8851d0a22142419980ff01fa2a040924035928a02741a888130d0a06fc49f83ad0bc624d42f880290daa250c0a3849b036205dc01a894309361d8c49a893f123a10941f887510a3a144428d850907622c8419941498f8a010c56e80d0824b0494613409d86a2134c04e83190bea1eda04ec1b5196a31e438983510bc62b140f28a130fee2f6c34280290daa2b6c504893515a6035445188130ec617c449f83ad000e25140df8d311286350c3bd8cc9069233c46b181490032007c0108b9306f616f450b8051169a059c0b88a2504aa08d45bf857d045a274c6ad8c4317762a2c1fb809d027505261a88935128a00a434281bf0daa06d41a489431ac61cec4008cf11992350c5ed8ad315b6178c56280d50a5e282465a82c10a3a23fc48288f707e221b45d889b1123a2dfc0a442c186a225140148685037e1b540da83491286180c160891d06b50276609809c86b711ec47543499286051c24d8935127e0eb4261820902ae133c26f855501be0d6c164834886b7250c24d814716da05020dac4d3036a0d6c2fa87b686b706d45ed83510d0a00a436a893515a62b6c2f18ac501aa24fc1d68945037e14bc5048cb51286350c0a38cf10e7620046b183690a3a23fc48288f707e221b45d889b116fe33240a4835a86d324fc1a88945005206d44a186850daa0eb430182c106d2020432043698d0a001c49f85091286126c49a88130ec617c41d681bf123a10941f887510a22146c19980ff01fa2a04527435b923a0204264878c8293001c3bd8c790e262b140f28a130fee2f6c49a8ad315b634c401b8b4d029e0fdc12b8cbd16c60522160c49b126a00dc0a386f30daa24d42f88043022a22343a3897b0c422a5c1e241b586a200a449f89450632264c4a14029926a0d442f185f1127e0eb40038685128a06fc49d8905122200a44bc81b502ee17dc2fa863b12860da412e835b08f60b2416043699286126c07b41b592760d4401480930d0a24144bc893f000e244449a85e30be225140df84d30bea18ec4a1847b059206d44758445085a17f404282130a910b0603886dc8577332412b429994322fac2d582ba83570a642be4029927e06ac1a884cf02ae0b044a2893b0632250c49a85e3005e001c48885f1075a1a140df885d010a1d942eb802915ce2fbc06780f9123a17e41098b10835725141a883191286126c01781aa8583251449f83ad02f605d42eb8369058206ea1b4c94502f624fc0ba85d71666037a1a8c5ef06a10d663a78644861305d4010801f003224d45a980de849709e455a89d304220c242be41ab849602fa09dcbdb08cd049609d81ab024a263a1a8c935128e001c4a283d3127e10f423d82c9131a2d442eb434195be2ac202ac03900aa0d021a4c93f010208dc1c34347842215f219bc9351a0e2bcc5ed433584b633440b38261066903a648e84b301d2192422c872281ab039c56f80d4866b28945dd8c7c866724fc3ea8a9109120454199893f01020e8c3c6433380a21e5431c852709660e744b843318e661182197cd4106470a2463e431794fa08b2185cd3104f22ad44e982110b4a0c2627e830794520a243bd8d4085f72c5c4e98d3515690bc669a827885b331e450982670be506e60dc84b885ab1d1c55d425784b633440b38257057728945dd8235188615f46ad829993a608b2149c9bf1ab10a362d98a2685132d7c513427996be352a130ccd719d5096e66a8a1a84af3354675425393fa281a11dc89d1359002e00589ac846b363c516422d9b1e1b6a115cd911459088e6c889e28423364436d420d8c1a0c22102cab3096104be0e9812e840328144a341f988b629720f6c721128d03ae01080ea80db01b449d41eb8cf60cba032c16900c9077e3798412838f2bd44a241bf87a6267a0ddca37127d06e626b8936836b238c1fe41b18a6a09e20d4c22b12750686314841682b305644a1413983c204e20c9c171108105ae0f0816a83130bec30b417d950a0fda0b8c57b102d054e17a82d7158d019e0338422829f2b6c5a680e7158a2d1a0a4c95b14cd00d601a80fb1662096c4e6412f825e13ec13e80790476088a075c01904fa))) (q (q (ReplayFast.packedGroup 6 0x8b44e98d5b18862eec5458b6300f501b6236831105d2118417783bb05da150449a808f02c2079c5d982b10a7a0ad41dc4061828e0a5423d83cb093603dc23881750c22023c0d44041805225144a183cb195e11ec49a803700ba26340368943126a01f40208061128901b60e3831100d901061a68766806f01744a2802912860f2c24d8813126a01042aa86890ea2178c14187d300ce00dc01487e1085a19ec0a38945126a126c37980f5113e050201bc93702c609dc01b81270c2224743fe880900e5019e35786b10f99017649a89451286001c1e58029195e11ec49d828315b6282456985e3158a035445188b5008225cc5d786bd18f226340b28c6519e21dec6a18d6312ce34c402e802f0dee01941a685b5137a05dc5a6870b05b230b45ed817110122d8c6838c6d00f6269c6408a1906ce059c512808117d62eec6218d5b13a613f42be8c9101c234d458b8cc919a1017656d8a09126a2b4c01485e3158a035445188b5127601045d78945000e250c1e58caf0d7a31e40b28c6519e2358c4b38d3100ce14ec5ed8b7f16c60b6461688571232341c63689a700f628640b3805d17763324545406795b6282449a8ad30052178c56280d5114622d449d804112e62ebc4a2800712860f2c65786bd18f205946328cf11ac6259c69880650aee26f45a6817705b230b40b88bdb066e2d8c63689a719020d9c0d28cc900cd020649a8cbd1966175c080407b98ca31b463c8c2d07ee06941228cb280db01f451d84af02560482033ca171516059c5dd805d9a62250c6a1877b0645015627c873480a70a3c14886ec808b2d345ed813b16c6025a01fcc89066900d612d816719a209845dd8c4314520cd41158d530afa224c108892905f500a62f78029126e24fc49a85e3084d00a62f783510052231c01f4029805224fc1d682c9128624d401a8291128a05dc0228055028e126c1a88685037e11ec029850b12222c2c2c9825f08dd014e1a880350052250c4a2849b000e1a140df847b127e0b241d68935052205dc022805507ea17c42038445085a17f423785e304ba1522022c935000e250c49f82c906a21a144a281bf08f624ec4888407085a11142fe803502ee126c2f883ad08de178c12e89c100e2255a01ac943000e24fc01482c9075a0d443428945037e126c02286d5006a0c3416e805b00ba175448785f8806b250c022814706a21a1436a8945093611ec0df8935127e019c49f850706a21a144a285f1137205d402286d51286001c014847b037e24fc16483ad126a0ffc2038445085a17f40298007127e00a416483510d0a25140df847b07fe04dc6328c7917b62b6c5048169169a039c451893515a626e4562817104aa2dfc616809f0be61bcc4e4898d02ea00d407a804512860eb448286af03d61c3404988df11b21e94036846501622c9402d818507ea1174045838680db001c1648685037e11ec22284071ac6260467886111992136c03d82cf16f9014e0298611108a084c4e0406788de1bdc2368283062201b42858505161608341f8842f0bfa036c17685410a7a0abc033406d8506178c0a383510d0a1b5424d800708f606fc49f82c9075a24d4203842d088a17f449f8b31109e05041fa80f313820e1c15782ad029a2af2033c0e301e1014e49f83ad00f61cb4167838906ee01b2022c943128a126c003802908f60d4434281bf17b61dec6a1893f013e319456d8a09126a2b4c3798cb51a622ebc5b18045051e03d43da8d63138e1bdc5628cf101aa19a448c88a304aa13dc54985f3163631b43fb8245197a332412b4045926a001c4a1893f05920d443428945037e11ec49d8911080e10b422285fd075a01142ea80810be20e1c04c896c808b24d40038943127e00a41a8894508f62d8c5d78bdb0ef6350c04f8c6515b628245698cb51a62358c0298945126a001c49f802906a22d8c5d7898d17b6027c6328adb14122b4c65a8d3102d205d44dc8b4d158a039c0b888a304aa13dc68385f3163631b43fb8245197a00d402240538dee178c6788ac501aa19a44518919116a13dc68385f3163631b43fb8245197a332412b40459ac6250c3bd8d43199233c412b4035927e00bc2eb80be80530d44342893f128a00a401a804500a6019c49a8501041217dc3db406780ce14ec2bc8837106a25ea033c1bf126a013c25187bb12c9014e269803e808b0d443428035120224d4014804f128a128c49d853100ce05dc2f8829105e61b4c3758053008a14ec2bc883512f5011649a804f02ee0a443c58685037e1bcc53488bb090a0112033c351006a134c01f4053926a00143a28354808b2a940dc403f8bea06d201ac9350052251425183510d0a06fc49f8943006a1b540a385f1007e05dc0d88391035e028c02281c100a620841da809114ee019a01fc94506a21a140df8029094600d449f89c7000e1bcc49a8685037e128c0278943111a1b542f883db05ba051c48384d30bea027406f80ab007e006c07440a387b60b744a18935009e028c48e84b30a3a144421281bd0ea21b0204ec943028e000416f84b1084a188448e8a97078900fe34289351286128c2f881bf05ba1b5437380ab011e0edc1da8b8f085e25b4288842501fa0d3c6144035928624d4014804f128a0d44342893b120a00d42f8803f01f2214404886e51156132a01fc02912762514003893f1222) (ReplayFast.packedGroup 6 0x2ca20a0c1411279053e4828600829b11ec550414997362d342bd8ba3126e064c2d38c2516062e6c4378c2501b71b3c01240038006036a09dcb9b15b6039c5d18bb9126a2b0c09d8c25117e00141288cbb1075050613987608277039c5d18ac312662ee461288bf048202f2097c93d0a762b32093cd311432059c6a08943053201b417c844a814b02940988975080100fe6988d63007e33c46114125860a08ea04dc09b0965036e19580da80db34c45f589b517762c5c6218d3514522ad40364115883a270c20d410185c61a4c3aa40ff8bc2177c31d40fd8f36251a06dcc5f1736112c41286e101b503d663c8b7f185a0c0c6618c2504820dc2077c10710c21682075c3eb197903a66a8820b07de08f410d40e3963a04ac5e140e186e60dd40bf40db99261b3c61f40d194be1292066cc7906f216a205fc28914521fd46a140bd834e20ea058c77b175502766b18d3107961dec236840f013902ae64b895d042a30fa051cb1705a62e4c4c38998813f3104438409d996a01ca04bcc21128d022e4a389050c0502064a389050c0501ce63c8cc900e501ee49a8adb15a6064a039cc6d07ee320412d825702ce32f45128c97046a0cac17b857d0c7a0c5a036c235035501960cd80f6806f243401b406395ce22e459f4061815e09b202ec3410af50146384871112a501166498a2f07c100d601a8007128a014449d83590089014649e81e9183d0116003893d128a14ec0bb8577128501064a2853b128a00ee0bb8576806f1d3c40987d6806b001c49e894515e624d2014c6c31159001e2f78029006e1e0c0c38035128a001c1e98935131a00ec0b480eb0b76283405e812f014900ee4a28029008e31e40038caf18ca00ec29d8bdb00822b6c504893515a6178c56280d513622dfc616816505b214dc299803716762ec4678898d006a0a541e988131ac6259c698814f18da269c64086d11992285c0b3804519660b244a485d70fc214640fe404583aa34c41fb8a8b177600fc69a8b1719a232f464b8c8d06560bdc1b2844b03020cba01fcd31049500ee4a28935131a11ec0148047006a0f4c01b874f102616d410e8311147617c418c84ef007e2d340b4816313de03dc1d88051007500fe01480371026001c4a283d30b6a1ff449a803500820c6402e8cc9131a08741888a3b008a2b4c56d8807158a03545d88caf18ca33c40b2804718f21d3c6b18d31031e05c42358bb905b21fdc0db89c50f26147428c8bdb0276350454887e1101e31b444f8c811496082c01f405d930a0174484892680a31e3c250808f00a2205407e80ff16421824142405d900a1ffc4c2886d11f2249a022ccb3110214642704041928a24d44c68035006e1d3c40985f5008214ec2f184d3050601144c584b1000201745a68163007a28e4257405d806a251449a898d005217d4020853b09a6001c40980370e9e018402284b1000228ec1e8890d052a0a0c08a8b630bc62b145ed87d7195e31946788165008e31e46b18adb14122b4c4b38d3101ce228c0b8825516fe0b64368833108c213142eb80691992182c3e98cb305a2018c3f087f718da0fdc44f8a171902253c6348167192e0192022c53b0ca2019c2634041805200dc4a2847b07a6017201ac187008a26dc56d8a09126a2b4c01480070bc62b1406a88a3116a32bc6328cf1128a11ec0b2804718f201046a08037127601843a78813121a1f5c5d783d31ac6259c6988cc900ba14cc29d853717b60a0c1188b7f1a0e2d8c16c8c2d18da01ec4d38c8114322a2c0b38bbb188628a4115857d0422274c6ad8d511aa6110c10588250a8e113461a82f7006a32cc644404595b6282449a8ad30052001c2f18ac501aa228c45a8b4d02e213dc0b28945066e1c0c0238c79173a32bc6328c6d134e33c423d80411a8200dc49d80610e9e204c48687d7175e0f4c6b189671a6233243058a1702ce017429d804516c606945458bbb188628a4115857d0422274c6ad8d511aa6209422680ef197e00d202ec74f10261f4c02386f3121a19ec2da87fd100a1ebc3d681df10e222cc45889ef0aa61c1407a4041805200dc49d8061030e001c0148945006e33c4698896707a632bc35e816515b6282449a8ad30bc62b1406a88a3116a010429d8bdb16fe0b6463c8c65185a24ec5b1885712320cdc63689a7175e01ec50c8167190211ec141898d0ef61d3c4098d6319921f4c5458bbb051208ac2be821113a6356c13c8d35162e334402e81270aba1ff444087af0f5a32f40ef8b9680cb33243e98a8b11022eec65e828919a208ac58b857d1a6a084413c8ab513a501862fa88e7118e345a02ecc79158a2ebc1b38cbd19660eb416483dd0101010656d8a09126a2b4c0148007128a178c56280d5114622d41e9893b195e11ec14186bd18f226340b28c6519e225cc5d788131ac6259c69880650b6a0d342bb89bd169a1ff40bb82d9185a05c44048bdb066e2d8c63689a7190201ec1b38a190102059c5f58bbb061633bc69a40378052251449a894307961af402e80370082251c24d847b0d0a0a0c4738b0b028e08341ab871d07e210bc2fe8061131a01b40038029128a24d44a18caf07961af402e80370082178c6648adb14122b4c56280d513622ec463c816518ca33c43bd8d431ac6259c698817702d22f6c5bf814f05b230b463689a7142e059c51282350afa)) (q (ReplayFast.packedGroup 6 0x2fc5148cd1045632242be832b05ee084463382548533334413087f5007d0a262bc85f5010102fe14c8c431aa202fc14442e399160d8464442df8636100a16ec2dd128909b6019834484cb081c4a840a3873618fa014c029127100ae108825518c62c5c01580a2821b204c3b188030ff900d64a3853b04ea13cc0ee803481ef241452b40e1821a02a206bc4b5126900d60708264805300a449d828b128a05dc00382830ce100a601a82df006a251c014893f0cfe001c04b82e31285025e4a2847b04ea05dc24d80f702e60bec29c85350ede0c4c188861105062a6c03c826d126a176c1348549075e042c067831b1071022e4b38bea8103231c31d4029800e2514014828b02ee0a0c3384029806a24ec16f80d7075a00d44a3893b0cfe2514179894309360bb449a817707960b2423d82fb14f60c440a781a5120a171c045809701022b44284835b0a460e6422284af0d7200a439640d7927600d417c82f3128625141e581b105da24d424d81770bb605cc164847b01ee0bec20185390c220c7c08580b301ad0bee378894485f3251c33f812685e70bb449a8035128e24043a788c707ae1eda176c94505da001c25a42ed927600d40578291128a05dc003898d08f6025c1ec82f3127600d417642f39286126c586831111a10bb64a38405118e1eda171c773128d01b64a388c700d90b7e4a3867f024d0b761e989d4846331e45ce823085af008c18082bb09590b5664482bb187d0b4e6318a29046a0b4c2be42439912090c07542d3845a095412d82c115450ab665980eb19a20ab2149cd5705820a4a130ccd104c22eec2e88b17051a318c14442d198860952160c0b11a61002e2b9800a856b189c1b582b48577008c1958250856b189c688821284e72a2c071896704e502b605689990dc2304c31e89ba855b32cc156428595862d8c02e8933032627ac355423198f208c411b826784ce2aaa109cc7919160a120b8c7cb01aa228c1098adf02e10ac64ac8a82842b259c10a42ad855a0bf405140eb98f203aa156ccb3127e2c5c1bf80a398f2028a14ec77b1a822a8a14ccc43145208ac2be821104aa096c6a98aa708822a8a144c25504460d1a142c62704ce083213ccc8904ce2a0a139ccb5191109c60bb8d0284c72a8c12d42599aae0962080c94705ae040202ec7cb00ba24e212ec939141225aa12dcd5d1ac109666ae895e8447356c11142579ab613f212acd5b1ac1092e69b8d46848f31bc478422b9ac608aa11acd63046909166b189d6816f02dc12d42418fee096a11bc0b7142d08c64658a16843702dc50c4215919628620b8c17104a9084e64a8254841b0ecc48a41fd876632fa0f2cc97197d00160028938819b15d4066417582ea251a09dc1e5027506060c0894683d7240444841e98bde24f20f3c3e11271079606a8918832703545b188571232064c49c41df8b620b620e2cb7f0db20b620c9ccd315be064a0b2c49706da05920dec47b0c2226720dcc105127906a60d485e3126502ae5618b4d0dea2ec45cd80aa800b24ec0e7828b028e00120d7cc79035d001600282db152a024421b41b5928e20c439b41af8a3e0332040c94711ce19fc04041ab8ed62eb20d4c933127a250c4a283cb08f6277c3b78b0d093624e20d3cc4113bd035606a893882ff029462f40f7928a126c0bb83cb01ed058e406873a82832d842d4413b94c626dc0a44125928e04944bc4127928e2414307808a824b280430141058bb62afc13140e9936a230a071c75f04c1036e2f8881a81872c0c06d40bd8b5a16a2052cb9b169a2ebc41d893b126e2c6456a4073826613ec5c380a518d5000e00185db1265000e4998939000624d42f18072815730fc0228005017901ce4a389450bba04ba001c9330bb624cc2f18933127224d4001893d0bba17842ef814103b2076c03987ab0c22251204ec7b3110901ce0eb81cf03ba091a001c93d126a05fc49c8933128a11ec00185dd0bbe04bc4ef876f0ed6310408288130bbe17842ee894502ee24dc0a580ff00da1d3c061864d0bfe1c9c49d830f072a0e0c2b787db11ba1ca41c585cf161a0a741e586ff105e22c423f83e4800724e44a2847b169a24f449989df0ede041449a8939128a24cc49f80e313be1dac3b6876f102600bc49e85350a722b0c3e58b9b024a05fc6328bdd0eb20c142bd87a116fe17cc65a87f7059233c40bb847b02961d74036893b1762073c09d800302c60272001c86512021dbc3e58b9b024a1d64182857b0f422dfc2f987f71ac634c46a0800307b203a44bc807306a61e1c25883950e35000e6a087cb17360c142bd87a116fe2c6c63681250eb217cc3fb82c9128a11ec6b18d31165231e403980ab000504164a1849b07962c32055cb93041501b6202868c800734c43e58b9b024a1d64182857b0f422dfc2f987f71432059c6408d411ac6251456d893508da100c24a81050b4e20ec0558c3f197a0aec0368003024d038e4a2893d159a02e407141a5903e0b520c2c3cb1639060634c8978808b2e6c49d8bb110ca0112081cac3020505fe0bf893281c724f40bb8acd01760f54071417f901a1cea081c14902062e6c5618b4d0af62e8c49b886f02fe0bfc01240bd969a2b0c4998903017905fe5cd8ac3169a15ec5d1893712660524593886e808b011461f41758eae030a0b2c429090e07120b1c9450796) (ReplayFast.packedGroup 6 0x17f401282c711a5002649d81cf0a0604e45b8853916422dba002cb7716ea28544db893700ca24fc005805d128e0284575800504ea19d43378935050617bc159893b120a053c07b8abb11521fb43f287fd101601443ad804f0f12002202ec53b03ba2bcc0bc8934800b002c5ba800515e62cdc0c640058ac2002c4098065127e0eb40508007010a09d402e894700160014055828b0522054c49d8935034a2b42002c9b7126e002c07489430936251c3708127024a24ec002851d028e2db4441405d81de141c23d82c900ba100c57f831116e207c447e830281d3251c414890112f202ac145829102a624ec49a834315a102ae13a81770b85028600580650ede1d8c02ec93f075a001c13a8b7716ea070c2b08b250a0e06c423d82c9028a00cc57f81cd044e02841cf81db119e30aa005c9330bb62d8c00186e10ac212fc4db81a91266019465a8b7516ee24dc33a8a150cde24d456d8961022e14ec4a3865f11b6235430c8b71000606a44a38901024a20a40038b9b0ae62b0c02e87a100162d3437a8937050a030c2d8809719e224cc0bb874f118e058c3b581ed0eae319449d8bb117ba17cc43281030156230404a82b1018a2fac5dd85d1020203a40d784cb0f0e2c143d341179266204c5b8876d0ed6047c00181a9126605dc4a38901105204945ae8757037104060bb82d31a82126c17d409792661dbc4098b7080cb05dc03289330352000c14d853b03ba0412032c9b7126e2dd408b819b128e09d403288e111ba235c04b89430296251c4828101032a075c34a8c41033d06564bc883515a1052e49d81cf0516028a032c11700ca2dd40cd8947032a24144f9872f0742052a0cac11704ea24ec0e7828b0145052e4a38315061d045e5ba89b7126e066c4a38935022e12d449d814b004222dc012414b936e24dc0c48882822f02bc03285390a6a2dd44db8937033609d45bb8675182628540e4866f04be178c08b826b04de00841ec806504be2dd44db89370336251c0a5827511c2237446b8221064630344a1819f106e11ec162876f032909be5f9832084d7251c18a8316822f251c08b893b0dd20c5c4bc88dd0e4a14a41d54195931624aa032cb750336251c13a817704d62dd40cd827500ca0f641378947032a045c06d893a84df314c49d828f016a02cc1ea406596ea066c4a3827502ee09bc0ca806484df26dc49b8c1304ea314c49d8b7716ea28540cd8947120a207453f426b926a0a440578b2b032a09ba0cdc18d15e617bc49a418d83ba14ec0bb826b031a066c05a80b308d1067e141881110da067c3234323879605dc2b086e1012e24d405780610bc62fdc18dc47b0111025e2f78096861f2b444188835061d0c5e49d817700c21ba430185a30c1a14741ec8943156e30043a8861286172414185422196ea2ddc4db89370cea19bc46e88d7111106560e7893b120a0c740ed81d902ee097c5e1414b84ea05dc5ba814b0a761304032414b8a161b8418a893b0516052c37486030c1a093428e8a9507b20c5c600414b8a160c5449d8007136e24dc110819502960092032c5f100ca09ba18bc18307e10c5634789050c0506564a183cb0936001c37082210642247450f819510710c3e04b894280c309d4030430b8e7a180a147c947120a25e408b854c84cf277c499424b801a0054576419f851e1b94064409f880a18d431b809e827b251429d813d127207740bb8105126504f64a2813d15e624e20bcc2830bde063206dc27501b6113a09ec13d127207744a289350a7605e40cf844f104e24ea0cfc9350bb624ca0bcc5ef126904f649c8945128614ec01d413982ee216457c413590261ff2098cb1b19860aec4ff411f928a05dc0ee81051265047612581310801045e4a389050b0d03764a3869912f1028e14185ef0191025666189171716099a029c7a10389013e49a85c70aa21d4c051402d9272009e00380271289001e0038256804f128c2f78935023e128c2f78935009e1a3c042830f09fe00bc2f881390bc60c644a1813d07be00b406e827f050209ec01384d1022e014a013c94307be04f427f84a302b2223c08e8135087610d42198095117a0e9c5738027194d03760cf830b01b904e609c802f09fe24dc13e812d0e5605a410c84dd1099047e49989b90da61ed208bc117023e22f2029cb57161205e4029430f920a1a3c092897907b204c458e430b8976134408d430996fe31e461680f519862e44355430395e2015c54d8c0709650ace0e78a2081df076462240c39736041c06180ee854f01fc07c80d285272fcc0a642459452317c61b824484b713ec345424b823a2d22001c2570005072e54f81cb0b750916125825b05260912003c029000e24f2132c2a70566099217bc3d30ff5021e551808684af095c49c425985ee0dc4587851d11c903fe07f894684af24cc2f185db126a177c2f085dd128a06a409787b68447310c111408784b2355c12b80870af90bfe49b827d007a295214ec255053a096a176c029127a001c49c417d82fa2e2c661422384462a8c12c82ec85fb00a449e800712710a3658d8aab151632245dd8cd1162e0a32179ca83017d00ae6328a8301c633445dd85d1144a08ac015857c817f2fac5dd85d1017e0b04130428d8ba2318c146822b05e50be640987fc848b09143f4857c85e70954176c2110af902fe5458bbb1886)))) (q (q (q (ReplayFast.packedGroup 6 0x14543f080e103920dac1b78216848b250c07e40e18886082c10b823d01c108d60038b9b169a156418282350f41090e0038b9b169a1564182823500a508e61a6876703c6067a11acb4d0af6178c562422d9912090c011810f1075072e49b82ff0b75066600181a9053604160cc893d03ba24cc4a28191127205dc08241998bc624ca0c8c53b0bc624f203fc53b127a01fc1d485e3126501fe241853b127a272c116807f0a76178c49e407f926609f403c808500fe24fc086819106c6072c4b183390c2217d4166852303c227442fb8199148e250a0c8c48302d228c442d81910c2204b4662833c845b14ec41e893c845708e41434201944a0802107c9f11275080616881ba836724dc13e8169007a120c0d940958c4e02545558cb5008e31e20dec173079606f2024c011002e0122059c0b31265004e009824b1279002e0ee800a8377083c0dd8234817710c405d4027856e009c14c402f805e000a04fc9e9013d00d649e8027006901160038044834b1754001411d823a000a037c06f1265036e0e780da827704ec49c406180c224f2077c02901dd042e0858a0282eb04e437d416b83aa009c630412383ba009c5eb40a385c603aa032c74f0c5e066c040817501461dac0324121800e048c0908a9d0a160692080c93f05860402072cadb01ca2b620a1c3af040224fc657803d15ce28e42ae85fd119a18440b581431271080613e808510bd037e06f8200841f083c2be422381720802026c04d0bf508865b18939000e2e6c2b940298052095a108c2fd04ad083e1168027042103e601380f880a301444a3402d805a251a100c027044507b6185894683a324144a340bf804e02fa0e6c02705e50726013828c8057009c01541c58512251a040c081128d070e01382608377009c115403f804e00fa0a7c14f128d03f601380fc8373009c10041b78bfe251a0dacad7128d06c6013838e835f009c27341a5899a251a0cfc0270799067618e89468337231c4a341298252251a0cbc607128d065601387e6831b16fc4a34161989a251a0abc027036d054e0138a648297009c38f413f804e13a209cc835128d04ce34c8946825f20a44a34127804e1392085c837128d042634b894681f70fb40e840f985ee251a076c559060a22643d083591591037e64480b8819b1f2c44c8939060a001c5cd4027804e251205dc4af06960422059c27500f202cc06740b99992259c63d40ad8236118a043c4310cc1012e0b78c45095d00ee1508818805f03e407d8088804f009c0938027126a03b449d85c7120a28f449c893d005e00ec4a14027927200bc04384a3061a009c49e812f017202ec4768a60804f009c18c81a8804f24e40178b2b004e24fc043830d07a613d2013c027127200bc595831912861d92013c939000e009c49b825b010e009c49b804b127205a401788ed109901d613d80d0804f03b449d8939005e2cac5798087008e0214013898d075a06b402485d7037610c425780750f6a114a043c13d0266021c04280de810f04f40998ad3127a17bc56d85e3158a03545ed8939000e2e6c3e5830501da283c0e28baf14e604fc3fc85f50be20ebc678813912860f7c6a18813199224ec63c893f196617944b38c0d116e0624698847718ca061c27d877b02ce042c037838d01ea040c4548a2504fa2a2c5818b63169a05245dd8823019a02b462182ad010d037e49c8139128600bc0a5815706ea037c2bb414b827e04e44a1813d127224f407685f1075e24ec482802f0eca17243d889f713c21d9a09fc13912860f7c4098939005e1ff42da4139827a0c6449e4133946624ca093c5ef1269049600384fb03aa0f4c001827d08fa072c09989f90fc5047e15f833e81db03b44a1813d063224f208bc2ed04ad03b60768938822332cc63c82ad18c60912056c999137602b419584be81db0f7c01785b504ce0f7c01785b5000e145c0ea84fb1026051c24d844f01da17bc3fe89df126a0ebc1418319052a2db42fe8ae715c600e42fc410b8bc60be41d7805c82070f7c23d838480bb2fcc02e401b803e006c15f814c813b075c0ea89a103a6251c37c89430352049424d8103052a02742fb89cf03462b8449f850b189a0eb44c6893117be0c9c08841038bde24d2080c1b50faa142c20f40f787021f841078751006103a6655890d013d035e35286a70f9902ae3f085188147251c31d872681432f7c5b6409d8bea17a406b40718bc6176c06b4063885a042c031406f81f6117a032c09d0fa9017603882ab063501460eb868f027d006600c801f004201ba027c93515b62b4c06a4049927e175c57b4005800a24e2004c1dd128e075c0e780090249001600289448017251c0eb81cf12960026482893a800b002c5ba800507b2002449a8049009e075c0ee8978809f002c0028b75001224d4027893b07b217b40bc853b128e06943e3404f839e0092024c0491276073c0124049920a24345e48946804b09d414580a2801305dc5798291128e002428e89051202093c49d8943032e01240e7816117bd00261ec80ab12f100164098b75001601744a381770ac21b840028291001214744828901049e24ec0cb819d039e2db44ec4009800e002c13a800500ca24fc0508aeb010a07240d88009136e24dc032893f0016017413a8177000a0a442e186030a1602840578aeb010a15845b88b6f054e) (ReplayFast.packedGroup 6 0x2f6c08b8b9b04fa2d342ac830515b6039c3d08b7f0db205243818c65163603340b38c79155632240458bbb01720232075c00304ea17bc49e40a39736079c09d8aab05aa028a06fcaab1776037a074c47b0d75037603285f501010196317881301ba0192070cbbb0172023669882f1060e0a740dd407387a6023457d807281b702141d681e303c218440ea893b134a263465385d7057a03dc1c940d7822a250a00cc1d50031034e4b38cf8816f332405b40cd92ce0312060c2c9075a021427f83dd0bae0d2c4bb8054815702141d680d8811b000c506407d8bde04346328c79128a00fc09e8bdb04222e6c56d8a09060a01fc0828ad30bc62b1406a87a116fe30b4029874f1026259c52087f510ca33c4664808d01822ec41248aab046201f428e85171522182c6a08027149607243138cb30386109c10481e5169a02ac0a0407d928a00fc03f8a4101820334069807c819b033449c407d821a2514082848100fe11ec0ab853706ca24e44c6876500fa1184308811e81a7009c0ab40cd83aa08bc0828b9f028e023c01380aa81832e344bd408d8e9e204c0ea8105047a023444f87e10a321f4c5cf8938807f04140ea807f007e08f4046889f10261d3c3f087d30a322e7c49c403f80fe25142f1810d042213ec0ea83d3023a253c63c810518ca17645098967158a11ec6988adb15a633c466480c1075a0ebc65982f908ee1dbc0b380cd04222e6c504830501aa1e8463c853b17b62dfc6168cc315162eec01f8cd119122aac49c8125029103364c0893881830f4c141847b00de0e140138069127102ae4c688ed00d101fe2f7893480d3250c3a78967020a1b44664821103aa307c4098c0d090231940b58cf100b22f6c5cd84fb1a4a1d9c0a580f903d6096c03c85150a320dd403485e315222d3412182350fc232cc56280e116fe11dc2bd807f1a82250c664821118f20d64112893515b62a645698149129e072203fc2490361019e074894280b314ec06d403782d20912015c93d0bc62b145a6893317b608445cd8c2500f617bc49e4027804e250c29d802b00b224dc033807f1a6214ec5ed8211173600ac56287cb060a01645a6857b0f422dfc0298933004e35044a18cf118f232bc4b3803718ca30b40f4893515b62b4c0a48aab01561f8444f8a4b0416189c10d8167144a06ec12a8c431776332454540ab921a249a033c211127e1014499808509f60754692890d0e9e204c49e83ad06b21f543e6806701ae24d41638091041217f42f880d304fe1bb449c86530da22054000867880ff016449b802b1266250c013853b127a2e3449c807f148225ea03fc93f126e2e341ac893512f60824000898d08c1016602c853b127a250c03f8027127204945c68a4112f501fe0ea802b126602ac11f89390a6614dc01e807f036502ae108827d043d00ae29d85e31279009e01389330a76178c49e40278056009c29d893d139602ac40981d5127a17d410b865301821d8c2fa86530422012449f83ad0bc6021440987f3059228442f787fd12f624d4311804b04fe0a8a060c763127e13fc528848d087a04dc09585d70ffa17c401986fd054502ae024893f075a11ec1648479142212bc291897a80b324fc29d82e7127900ae1088027127e204c66484ff196a2ec44a181d510ca14ec5ed893d19e22e6c63c82f505d60b843b5898b0bde2dc42f8893515b624cc5628ad314120354066830500a609245bf8b9d07ee090401587130ed234c469287f302ce2d3441d8c3f01d6093c6688bbb00de12fc01f402b804e08445cd853b127a24fc2f78adb14120c145ed88130ed62dc45628933126a2b4c06a8053196a03345bf824907ee09040008cc9176235044a18865139633c463c8c6501820b9c55587f5169a01640154027928614ec49e89cb19e232bc0cc8c65015600042f78a41126a2b6c0608cb3004e2d340928938804f31e4108853b17b62e6c49e85e3158a066456980d504922aac27d81d51a4a03345bf8c2d10ca2ec412981df12ce35044a185330a6e20ec15a8215045a022c5dd8cc9004d02ae6578199102603ec65983ad09fe066404281d5139611ec23c89390da2175c09380ab00a903ee12f82570a7624f46578c6518f22f6c10885e3158a03345bf8c2d173621945d8825303be06644a1874f1026259c6a081d5139633c449c812502d203ec3fa824508b617bc2fa85f712f624d456d8a470f322b4c14a80d504b233241248cc30436072212bcb4d04222e6c4328bb104a614ec49e85e3158a03345ed8b7f03be15ec12483f7195e319463c8c2d155608544b38cc917b608440668b7f173615ec12483f718f22aac5d88d41128633c45458bbb004e095c54182d716c61bd2060c47b163a082423c80c0848b120c0cc803d08da1dbc30885f1026a202451c40bf817e3224011832b0489097e49c8199030d088e5dd8c89144a088a12bcaab1912334458b82b718c6072451482c104c606ea11bcbbb056e080205bc237016e259c325424b9a62084c12780b70495093e63c8213191609ca125c1671776080669889431a861dec1004241996a3324120424992762ec42b240ef84ea03ba122c1d50491021e0438934842f24fc1738936836324ec122800719e233244b381990bb217cc118893b036205ac0ea8481102631e43a784fb03d603f43b3814b124e2a446a0807900d2)) (q (ReplayFast.packedGroup 6 0x2aac0be81c9039a0c04441835c806b24e44a28047002217d403e820e806700ac49a893915e62512015c9390bde24f40ee81790a76251200ac2750a760f4c00a40198a1e24ca00bc3770811005608b8085188a054a009c2c5085a1022008c117002224dc4a283d30006096c0e54011802224fc0018013128a24e4015893d008e00541ac807d12750056008893f0006004c4a28939005624f46578c65008e31e45ed8967199232cc00b8d31022e2e6c678893515b62b4c4c68a0900e60c145a680ed01ce2dfc0298c2d08ee059c00a8011127e24e44a28003002600ac49e8047007d00565d78a73002a0644562818f1076028c0988018802b004449f8967199232cc0018013128a24e40158bdb022e2e6c49e804715b628241828017126a26340398b4d01ce014c23b80ed16fe2b4c409874f00622a446578c6518f20f4c27d8cf1043a005418885e31a82329c562803b023a05244a7820b039100c6486807d127500ae5798059126a0d6449d4013802224fc49c8943128a004c023849b0eca0f7c4098c0d18ca010400a8191158a00dc08b8b9b0f960c145ed8c79127e259c6648cb31a6233c45a6857b0f42014c5bf8477185a059c1008bbb15162c6c66182bb005500560098813128a1d9423d800309020f7c1c68011127e005c3be8767043a16d411c801500f21ff42f18513032a2024035806305be033a009c945000624f429d8177002606f200cc0d301c1004601a894507a62c7409582c908f6100c27d815100060eb40428017003200441898033068a17bc0f78086803300d44a283d3163a04ac164847b080613ec0a88003075a021400b85d700aa07c400c8015017601fa00cc003075a02144a283d3163a04ac2eb805500960b2427d815108f612bc30889af0ea225141e98017022e13ec00187e1195e00c40ae8019127500d64a28003010a24f407784fb07a6048c01a837311f9012e0018085128a0f4c025893d006a14ec0ee80ef016a054a025c003087a178c00185ef022e022c0428017126a0dcc1ba804a8117178c00185ef126a021400b81e1011605bc2eb408b800610f2024cb9b110602f200bc00304ea005c0f48935127207d44a284fb053e263465340459736189c16b820c802f000c13a80170be224f200bc94508f60f4c27d804506220afc045813f002e102c4b44017800609d44a2804506220afc23d83d3022e022c02480b7195e30145778c6518f2259c00b801102a632cc27d813f0a3a332414f8203023a09f45a6855917360c1411d893717b625bc6988cf112863504066808d01da249c51e8ac515b6063c5bf81df0fbe1f84048857b02920c2423b80a91556034c0b3894f0416088a05bc003128a0f4c27d80450092022c23d82bf080604fc152831104f60a04657833f093e25a2045c003128a11ec1e98045057e100c27d8049062209ec1408537011606bc4d782a50822060c05b8ae9195e0cfa05bc537004e0b92045c003022e0114024896706e632cc6648275128a14dc27d829f04062f1423d83d3057e100c5cd827d169a15641828bdb04f60a046988cf101160ae4215873f1a820334562857b0f421b645bf8caf18ca17cc23b8167144a06ec12a8c431776034c0158b1a8117000c4a2847b008a0c4415f804907a6100c0458297016d022e29b827b05022d940458229018d022e57780450006251423d82bf00920c4405b8caf0676000c13a893d128a14dc140827b15d22e841b98cb30092032c56283290bde022a05bccaf067d0116001894507a613ec23d896f04f60a04060800304ea24f42f78003022e02e40668d41128a0f4c27d811d126a02dc2fe8044818324fc21e83ad163a0b2461e837502560e1c257861105522a1c0198345044e0a5c4a8853705b902364a1894507a6209c49d8069127101165628003126a2b4c08b827d04ea2f6c56d8149169a063c6a0894507a62e6c06f8939131a023402281890b5a30fc41d8baf004e01a2046c00304ea32bc6328d3119e233244b38bdb022e2e6c13e8b4d0ab20c14562857b0f422dfc36c87030462059c63c8b9d128a11ec1e9896f0426034c5dd80e901820ab404640e999e20cac5a2811081bf000c13a827d127a251449b8047127102de001827517b6045c5cd827d169a15641828ac50af61e845bf86d9126a2b4c56d81490e06251405b830d195e03a205bc94508f60f4c162840303de000c05b8caf067d02de63c8b9d128a11ec010801d18d2008c1e980031a6233c418980c1196602dc1fb8caf02ce034c6328a2501bd033600182750bc624f205cc00304ea24f407585e30006045c4a283d309f6047423d80f7019a10ac2a7810f187a32cc49f8839126a17f405c8325191903de29b8513033d033606680f700060ea44a2847b07a625bc27d893f087a2c74164837502560e1c1e78611044e09b207bc0fb000603341d48117128a0f4c27d811d08f625bc07b8cb316ce2c74089812b01f22edc5a285d702060e5c39a40fb928a126c49c40f781ee03e640380f90ede0be207cc945032225a207bc00304f60a045d080cd02322b140018275127a32bc4a2827d126e17bc57e808a819b000c08b827b05022e8413a893d128a0f4c27d811d08f629dc61e88390a9e24fc659810f01d624d42fe85e30173000c13a827d127a251449b8ac5065a022c0238938811734c4678800304ea) (ReplayFast.packedGroup 6 0x6c49f83ad010a263414a801103ae204c016897b00021d1c00f801d015a1474050800d0369008e001801b127e0eb4042829500260044011802703ae310405a80670102012c10280490a160b343438387124e020c1ce84b3005b000c00d893f010a0b3a00dc01b1286004c0118081001a019200dc003128a17c403880030036004c4a2898d0022008c01680130022251400e809312f500b600f806f075e310409a401f8006051c14a802703ae276416d8051011e02c4257401b80260044000897a8027000c4a2801300b217c403885ef0bee17d449a898d003e074c4988bdf0036000c4a285ef126a263402c801f126201c42f88085057a0b3c04e818503ea0a4a00dc93f00d2006c23d82bf0bfa00b40ff8548805b07d40fb83fe803f000c00f8059028e17bc49a829515c6251403885f10936004c1e5802d0bde24d42fa85f70be2251401880d70bf21d443e2804300a900b6119894d047e23142fe816500de010c01683af01e204d415785b4803f0164009851d1616146c288850b006e18c41ec82ab009a000c4a280590c6211ec01d851d006e0f64585850b0a36007c00985f10bde1d2449a827b05020a5444f80f3040e0ee413283bb09260bbc0aa82e8809b12cc0b2802d800600e44a285f100e21f145738b6504f60704115401f8006004c4a2801f126e2484096818b096609f43a4401f80062514023893f00ea00b400f8059028e17c42f785f70bea013449a829500e601dc0ac893111c901de4a286311616142c0d2407580062514023893f010a004c2f885ef059e01da02cc943007701d402c897a8027000c4a2803b128a126c0a3801d00fe000c3188b6d00260f641d6807d127d00ee4a1802100fe11ec16280b715fe06fc0f884028043000c1d680b7127d004e0018b6d02b60f6403e80130a1600ec1c381f102be107200ec021003a0b140a6401983e22bfa00ac00305922ce40c3400f84f2091c0be80e28007000c0d48019016a0054054800f1266099c3b58ce1072a2154423400f811a24f404b800e811b06a40018019016a02344998075034d020e49f8083166902de00680dc816b003431740b1801a0482056c00d020101460068050805b003401640a9801a197a051c00d03d9027e00681d0812b00340e24093801a06ac4a34081801a0202036c00d00d90246006814e811b00340c0408b801a03fa043c00d036d01fe00686f880fb00341264075801a042a039c00d0a5501ae006819c80d300340d14067801a066a031c00d05950166006817480ab00340944053801a1a32025c00d0e4d01260068196808b00341f94041801a024a01fc00d031900ee0068160806f00344bc4035801a180a019c00d13e500c600687548057003409c4027801a172a011c00d02650066006812e802f00345e54015801a25e2009c00d0b4500460068108801f251449c817709360bea006c00f001a178c499400f827a24f2006c00f127a004c49f8117010a00344a283d309f611ec16481ad075a17242eb812b117a0b3c00b400f801a004c4a2893f03ba0052006c939128a05ec00683d316510036008893b128a0c4c23d893902f6003c00683d31786071c013401180222514189893902f6126c17d4011928a0c4c23d8011127205ec4a1874f03f2027c6554017802e0e1a009c1051272061c6578c650026088408b8b9b00662f6c5b1802b15b6097449c893d128a011c0298c7907a61e845bf893515a600440588cf11992259c2f182f9158a0064402813b0462008c0188cc9127200cc49e8945008e088408b8b9b17b62d8c0158adb04ba014c3d08b7f12ce004c2f18019126a2b4c562813b0462319463c8aab185a008c07e8baf008a1d9417c898d0be217dc01a81431a8602941e98939002233c410e81cd062206e465940319286350403480310e9e249c49d8067109622043ee88b303921e940d0892c8047004c019893d128a0be42f1802b126a17c42fb80351286050c019893d0bee00d46a1894318ca00ac49a8939006624f44a280470026178c17c83af022e17c40378cc904422e6c5ed8b6315b6097402987a116fe259c00c8ad3158a04ec118898d090231e400880b109f61d9401d836b06de008c01b8cb3010a175c56780db00ea02b201dcaab022e2e6c1108b6304ba1e845bf8c2d128a24e467881c9012a32cc0e189b302fe079201ac011148200d2009c221022e2e6c0198bdb16c600ac56d825d127224f44a2804700a631e41e987a116fe24d45698011016233c43b787630ed61db42da8c65185a00d44a18d43093633244b38191158a1f0c00c8149169a004c555823107f2155449d8baf014a062402281c3007607f2009c939006624f44a28047143e0f4c08b84fb0ec61dac3b685b5006a250c009802b126a1d946a1898d0a6631943b7822117362f6c5b18adb04ba014c63c8ad3002202c401f896f04f600dc65983ad059205142eb8acf01b6102414b822701a100fe49c8117006625143b2802b126a26341e98bdb173608845b18adb04ba1e8456984fb043212bc66482bf12ce06442048ac5085e00fc4a2802b126a24e408b80db09d900fe0c98cb301ea0524110811717362d8c12e805318f21e845bf801119e22aac11881cd017e029201dcc5f0046012201bcb4d022e2e6c1108b6315b609743d08b7f185a00446788cc912ce064423b8ac50292))) (q (q (ReplayFast.packedGroup 5 0x76c0188945128605dc24d8009928a184417d4007800624fc1d68005126a24ec161841f01210016002850b128a24ec04f8007001e25140bb8938800f001c0018001001e076c0308938800f001c0eb869b128a003c49d809f03ae07643978bc2800f000c0008061127100160078945001200a400280111286006449d811d000e002a004c003001e00144a2800907aa263449c4011928a0f2c002894500020aac00889388013000c014827503b601e408d4005928a000c002800f015e09d449d809f0026005c23d8001127205dc148806111a2002c03581d706220afc01a8009007e07ec62e8b0d0936022c4a14019800224e4008c003001e02bc0bb82910021005e0868004802b005c49d804505d6028a009c939131a000a004c00f1276027c004806b080500164a280050006003c057827500020024064829112710016001800f000a24fc04280af04ea004c001893f075a141c04289451276027c00e82c7124e250a009c5fd02c61522008c003001e09d40048706800b24e40018c650bb200045ee8baf001e00a45cd800514e62d8c2b988af16fe17cc678893f075a02144a28cb5015e24ec04f81770522263403088d103ae002403582bd062200d458e805b0a16051423d8aff03e612fc664805f108a0e8c04c8bc508ee02445d98c2510422c6c0438a8b046d00160018001127e0eb44a2800f015e24ec04f800516c205dc148898d00c223440eb800900d60af4188803509b2142c23d8aff169a21141d180e701222b6a002c003127e02bc13a800515620044001893f05860eb4042894504ea0014558825d0ab22d340b6803d0906233406c8a7b0622039446840118ab217f45a6803d0155003e49e8001800224e2006c11b0135001e015806c8003000c4a2847b000224ec013809f175e001c5cd8063008206fc3f78cf1001a000c4a280011276009c0df806308f600741628943080602dc0108018801b00343b785ef061a24d456d8c790be2178c5698a09012a1c2c562830512860ebc3de80d5182e00bc037805d15ce1e8453984bf04a209f413a831f020e2f6c5b180a718ca0b6461280a515562c6c062800e801b0034000893b013e009c01b802b00d9003e0078236801b000c67880011276027c01380070fde25140df8063030e11ec5cd8943093609dc17d8c17161a2d344dc8271021e2f6c2ac8ac515b6063c027807b02920c140b886d901861c0c5b180a5048e004c664801119ba337c5c984bf0fe2292c006824a8027091c109817d008e32d2008ca8b046e09040238230800300042f78934801b000c23d818b008e0d7c00a8c39127d000600180130046250c0a389450936) (ReplayFast.packedGroup 2 0xc00780290016001449a85db04ea0a0c6038939001a09a41d785ed000e00540b9894502ee126c1e5847b0012047404480390165003649c800f0ede25140bb849b05f5001e001800f005224fc28380850016001449a85db050609d41d68549000e015c006400b800a24d42f685e91272003c49d81d703b2)) (q (ReplayFast.packedGroup 1 0x24e40018005000212d449a893d039e0092002c005126a17b42f4893b000e250c1a18052800f001449a85ed1276027c003850b0066028c20c8b2c800f) (ReplayFast.packedGroup 0 0x128a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000000040000800000000000020044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000000040000800000000000020044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000000040000800000000000020044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 155, 174, 207, 210, 215, 219, 234, 250] 0x400040008848000000040000800000000000020044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
