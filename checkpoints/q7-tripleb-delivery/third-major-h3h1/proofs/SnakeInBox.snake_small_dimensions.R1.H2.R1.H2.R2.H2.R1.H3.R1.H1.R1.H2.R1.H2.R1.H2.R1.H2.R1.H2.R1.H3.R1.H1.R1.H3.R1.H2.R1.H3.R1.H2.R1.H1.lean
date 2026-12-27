import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c2344678c9)) (.fork (leaf 0x10c175) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45588d) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c631461883)) (.fork (leaf 0x1c61cc35863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844f89d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429813) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422744681d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b232462889)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1742d81d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62744d81b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0x104a07) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0xd618c2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16224446889) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da394568a5)) (leaf 0x1ea2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4781f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee35c69897)) (.fork (leaf 0x1962ac45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c658c7)) (.fork (leaf 0xea1cc31833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xa212423809) (leaf 0x4e01c)) (.fork (leaf 0x1722c454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x1da2b44682d) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1101d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be17c2b81f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3943a86d0cc1963084504a)) (.fork (leaf 0x10116f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023e478881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x2022043e861) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce33c63847)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x118a2f)) (.fork (leaf 0xe61ac33863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238440861)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ea1d439865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x6d05a)) (.fork (leaf 0x1762b4558a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x114197) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xbc5712e0)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e88c))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023846c8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c234467851)) (.fork (leaf 0xfe1dc39857) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1da2c45688d) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca19431845) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4c821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646a899)) (.fork (leaf 0x15e27c4788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x17a2d45683d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac2782f) (leaf 0x129822))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xb155b2b4)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xc21742681d) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba354698c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619431823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1131ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb212422809) (leaf 0x5b036)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xba16c2a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xba1340e80d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xda1ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63746d8cb)) (.fork (leaf 0x14224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1181cb)) (.fork (leaf 0x1021c437831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x101147) (leaf 0x5)) (.fork (leaf 0x1d22a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16e27c4c897) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235462855)) (.fork (leaf 0x12622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232463889)) (.fork (leaf 0x1da1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c64859)) (.fork (leaf 0x11518d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x102175) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11d80a)) (leaf 0x1f62fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b45288d) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631c61883)) (.fork (leaf 0x101163) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768d1)) (.fork (leaf 0x1822844f899) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459833) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744a88d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b234464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x103145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2c4578ab) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x124898))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10e1ed)) (.fork (leaf 0x1be2844f81f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0xee1cc31833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd212423809) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62ec5989b)) (.fork (leaf 0xba16c2a84d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da394718c5)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be3746d85b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x123896))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239c64869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c63857)) (.fork (leaf 0x19623445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10d1cb)) (.fork (leaf 0x108a0f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c460881)) (.fork (leaf 0x1622a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1d239c638a7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x2022043c841) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101c7)) (.fork (leaf 0xda1942682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a626c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2fc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xd619c31823) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10313d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c6a859)) (.fork (leaf 0x10e18d) (leaf 0x133836))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x73066)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b23544c859)) (.fork (leaf 0x13e23c4580f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0x131832))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xba1542681d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ba35469855)) (.fork (leaf 0x1021fc3783f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee15c1b817)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1161f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619431843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1d439855) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x6704e)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10d197) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xba56d236)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xba16c2681d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da394628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43a839) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xda1341680d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19e324638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x12781e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227448821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a224447889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842e851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4b81f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15626c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1d439863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109147) (leaf 0x7)) (.fork (leaf 0x1722a452889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422744a88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba35462855)) (.fork (leaf 0x18622c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2644a893) (leaf 0x11762726c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ee39c6b8c7)) (leaf 0x1ee2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19631461883)) (.fork (leaf 0xe61ac31843) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x14227c4e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108175) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101df)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1b616c2581b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21dc39857) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19631c61883)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122814))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d232462889)) (.fork (leaf 0x1de1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2744a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1be36c6b8d3)) (leaf 0x1ee2fc5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xba1540e815)) (.fork (leaf 0x1622bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3945a8a5)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x17e2ec5783f)) (.fork (leaf 0xce19431823) (leaf 0x124818))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x17e2844f81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee35c69857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19e32c6388f)) (.fork (leaf 0xee1cc31853) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xb212423809) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x139842))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21742d84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a433849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722d459895) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe17c2781f) (leaf 0x123816))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c63897)) (.fork (leaf 0x15623445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0x10416f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023e460881)) (.fork (leaf 0x15229c52889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x13e2644b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2c45788f) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c6989b)) (.fork (leaf 0x16626c49883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd619c31843) (leaf 0x12589a))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b235c6a899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d439855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x115197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x14620c11803)) (.fork (leaf 0x1622b44682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfa1742a84d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde14427847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc5388f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6388f)) (.fork (leaf 0xf21d439855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5d03a)) (.fork (leaf 0x1762bc568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x10f1c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e891) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f851) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1be2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c4b857)) (.fork (leaf 0x19623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xbe15c27847)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x107147) (leaf 0x85)) (.fork (leaf 0x1622a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xc217c2b81f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744d81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba35462895)) (.fork (leaf 0x14622c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x16a2b452825) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1722dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe619c31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b859)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x103175) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x104159) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234467891)) (.fork (leaf 0xf21dc2b837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622b45282d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a632c61883)) (.fork (leaf 0xca18c22825) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b235464859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d234464889)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x107145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xb0d5a2b2)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d88b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235469855)) (.fork (leaf 0x1021f42e83d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc5582f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1de39c578a7)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619431843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10f1ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0xe618c29833) (leaf 0x12b826))) (.fork (.fork (leaf 0xa212422809) (leaf 0x5a034)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d855) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394718a5)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ca35462845)) (.fork (leaf 0xde1b435863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2cc52895) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5789f)) (.fork (leaf 0x10415f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239c54869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10f1cb)) (.fork (leaf 0x1021c437851) (leaf 0x12a824))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x20238460881)) (.fork (leaf 0x1722a453889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x11519b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x20220430841) (leaf 0x130830))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x17e2e45b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1de39c678af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646b859)) (.fork (leaf 0x10f18d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b454831) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xbdd742e6)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ce394718c3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1da2b45288d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c6584b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f460881)) (.fork (leaf 0x16e2bc53827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2744a815) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1aa34c62895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xe619431823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x109151) (leaf 0x1b23542c855)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1cc32855) (leaf 0xf15db256))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x110197) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1762744d81b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12789e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63746d85b)) (.fork (leaf 0x14224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x17a2d4568a5)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae34c63857)) (.fork (leaf 0x19626c45883) (leaf 0x132834))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0xea1cc31853) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x87)) (.fork (leaf 0x1d22a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1181dd)) (.fork (leaf 0x16e27c4b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be36c678cb)) (leaf 0x1722dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xe61ac31823) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c4778ed)) (.fork (leaf 0x1822844f89d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x10a175) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1161ab) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x116a2b)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee)) (leaf 0x1f62f45d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30ea0f6c1991871066e0cd8c2c8347066c615418f983a063e0d1818f831e303a0f5c1a3181507a656e82d683cf2b64160404995b201220f2c41f03cb274c57841e3857e078e44b8af283c32bc40f0c9c103c32efc4e241dd8156074e225813c83a3105420341cf93ce26fa0e6c759039b2e1c3ab41cb870e05820e4c6c30ead071e3ae81c78d661c6a0e2c007038b210c0e2c7ed10f1070e34581c38d1a2c120e0c16b038317140e0c91b0b7106fe70081bf9c0606f645881bd85a62bb20ddcde3037700046f241b999ae06e635d8cd8804f04f4013c0270285069e045808480570c7c015c02b064d0676572819d8e3606765c08718832f310c0cbcc45032b173c5734191999206460b68cca831b339c0c6cce903031b3c0c0c6d103032ba40c0c18115e9062e681818b9a0a06263778ae4830f33d40c3c17119ed03a630f80e981d22baa091ccb5024732cc091cc8702472cf464440b58246327a005c00b016b32bc05acc9f016b04a405ac00b016b067c05ac1a1016b32bc05ac0b5030f31740c3cc6d030f31fc0c3c00b030f06840c3c193030f32bc0c3c0b5030f32c40c3cc95030f325c0c3cc87030f32240c3cc7b030f31ac0c3c1a718b504a66388129967631ca05acc9f016b314c05acb2b18a9002e0dc800b816a002e0d0800b98de002e0cf800b98c2002e0ce800b98a2002e0cc800b9882002e094800b8312002e0c5800b831a002e0c8800b830e002e00581959f3606567cc8bd08017002c5ef4187830e2fb20c8c19517ed06360c88c048317063460a418983123092094c197186502d60d080b5833e02d60c980b5833202d60cd80b5990602d664280b598e202d663980b598da02d662e80b598be02d662980b5989a02d661d80b5985a02d609480b5831e02d60c580b5981a02d660780b5981202d65fe80b5816a2fea094cc1d0253305c09441b9834206e60cf81b9832606e664c81b9993606e664381b9991206e60d281b998fe06e663681b998be069e62581a79886069e5928c44834b32240d2cc87034b31c40d2cb3518e5068e0d181a597f206960b48bfa8347062c5fe41a198c606860b78c64833f064c0cfc19d189d064e0cf81938342064e0c981a3831e068e0c581a3983e068e61081a39832068e60681a3981e068e60481a397fa068e0598bfa8343066c617419f833230f20cec19d033f066c0cfc197186106760cc8c3e8337309c0cdc0031851066661a819982d630da0cbc189032f064c6114189831a06260c48c12831b06440c6c18d180506460ca819183222fd20cac195032f065c0cccf9903333e5c5e7419780162f720cac18717d5064e0c48193831e30420c4c18d03130624600418d832206360c68bf2832306440c9c193032b3e5c0cacf951799064e0058bda8323061c5f4418f8312063e0c58bfe831306340c4c18917e106360c6818f831e06467ca81919f262f2a0c7c00b17b106360c38be6831706240c5cbef0317062c0c6c18d031f3e440c7cf8f178d06360058bd48317061c5f141898312062e0c5818d9f2606367c88bc88317002c5eb418997ca061e56e8be080172b645e940098012002e5bf800a830b00240c2cb7d0015060e004818396f6002a0bac00902eb2de40054173801205ce5b8800a800f0024003cb57001500160028007962a001a0b8c00502e32c4c003416f800a05be588800680070014001cb0f000d00060008003961a000a0b6c00102db2c2c001416b800205ae584800282d300040b4cb070005059e56f816795b62c020b2cadd02cb2b6457f416395b6058e56f8afc82c32b640b0cadd15f5057e005815f95a200220aec00b02bb2b3c004415b957a002a09ccab1001504de557800a826b2a0c00541339502002a098ca7f001504be46380068257231400341279186001a092c8c1000d048645f8006823f2204001411b90fe000a08cc8730015045e3728006822b1b8c00341138dbe001a088c6dd000d043e36b8006821b1b54003410b8da6001a084c607000d03f6302800681f7180c00340f98c02001a07bc5ff000d03d62fe800681e717dc00340ef8b5a000a06ec5a9000d036e2d3800681b3169400340c58b46001a061c5a1000d03062cf8006817f167400340bd8b36001a05dc599000d02e62cb8006816f155400140b58aa2000a059c54f000502c600380b18a9a0012057c007015f152c0024099800e02662a48004812f001c04bc5470009025600380958a8a0012049c0070127150c002408f8006023e2a080008107000c041c53f0001020600180818a7a000203fc00300ff14ec000407d800601f629c800080f7002403dc531001501e6292800880ef147400440758a360022039c2eb000901c6174800480df0b9c002406d85c60012035c2df000901a6159800080cf0ac4000406585560022031c2a70011014e0c68004808f05ac000404381860012020c0c1000900f605f8004807702d4002403781660012018c07b000100be03c8000805b01cc002402b80e20012014c06d0009009e0348004804b019c002402380560002010c0050043008c003401f800a007e0108006803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (q (ReplayFast.packedGroup 6 0x7e408ecc71023b32cc08ecc53023907e663681f998b607e663581f9990207e664a81f9816a32aa0f7c1ef03f331ec0fcc1f90873048c64841f583f207d609181f583ea10e664a8439995a10e60058cc6886f062c68744359a423442108c18b1a1906661088199886a06660f98199995a06660cc843783ea325a21accc3086b07cc21acca7086b327c21accc1086b32d421acb3f196507ce0cc81f3992607ce64881f3834a066e0c78c768333063c0ccc1ef18f9063e0f9818f886a063e21b818f8332063e0cd818f8866063a21bc197189110d62098c588867305c219c061183110c66ea8431800e375a215ce0f0857001470844299c3a10a670f8429885210ae17f8af088533874214c30b1c3d109e76d842788a23b62211cae50847108c213caf3084f3ccc213ca611e69108e799842386863cd2210caf908433d74210c3c31eb5107e7be841f830a3dfa0fbcf8503ef00247c341f583de07d664081f583ee07d620981f5833e31720f7c1f503df107c0f7c19703dd107e2098c5a832f310c0cbcae7032f31140cbc197083f024457041bf9c0606fe0df841f95ea107e16a8e008447088c57444178d721e92209cc53082702b462a440d9966103665a840d8d3a103634b81668813393c204ce6308133994204ce550813395c204ce4908132d9471f44078ad21932201c167080705bc0b244018ad61c721ffc6c30ea90ff648083ec87eb171c3d743f38f562b9a1f7c6b90f550fb64838166825f2bcc097c12f07db048451143e98c1a0fa62b4856287cf06041f3c0ad07cf1f3c11143e595e60f9651283e5976e289a1ebc94115dd0f363d18ae687971d3c1e5c10d0ea50f261b583c986ca05921e3c0a302c90f166c583c59b1a0f163fb8ae687073a9c1c1cea907070c4c1c1c98b15dd072e1c181ca878713c41e1c3b315e50f062748af8877f0f3c1dfc06d07a90ef638b8ae4877724741ddc39315e10ece54c8ae6874f19f40b3439f95e20e7e073839f888a10221cdc4a5073712b458143878ca62b8206ac0d101ab03540b0437f88fe0dfe23e816086172bdc185c8cf06170c2c576437d95de0df64a3837d976e25221bcc24506410dbe4a18aee86db28845794367938a2bc21b1c48106c711941b1c47106c72bcc1b1caf506c70d441b1ca7714850d8634c83618d362c121a8ca4f06a3292c1a8ca4906a329341a8c16706a31a4c1a8c69516090d2678c834994a23c6a1a3c987068f26340b3434595e20d164e38345973a27221a1c4ab15ed0cfe4f1833f93da2c12030c061067f1654576433d8d3e0cf63508b0486771dec19dc77916090ce67b183398a323d9219bc97d066f25e40b34335869a2bb2199cd3d1aa50cc657583318dd620aa197c47115ed0cae4a58aee86532b84194c0fb065303dc325425584aa2baa18dca3f06372eec5214319851a051a18bc6af0d4d05d67a3817582ea3d2218acaeb062b0a1416743139d4e0c4e1f28ea886233c64188cf1b06232954188ca5702cd0c3e14a8146861b0dcc2744309964e0502183caf1060f1024183cb6908090c0e73c8e8e85fb3b9417ec1731dcd0bbe7b382ee85f32bc417cc38508090bde3ed8ae8823f2bd408fc8ab023f047c17342db89aa0b6a17acaed05eb13241a6418383063dc2177c1831edd0bae52582eb94922c12174c86705d3217c174c86f05d30b3c57442e794822bd2172cae105cb20f4172c60f0c9d0b8e35a816685c3101c57841258f0e1a9a07cc0f902490b7e37582df90a60b7e3af875685bb1d7c16ec76316090b5e47e82d7970e23ea0c1cf6b0307060c7b642c185822b82169cb6b080d0b3e57582cf840a094a088c0fb022304440b342cb8e9e0b2e5d587508587101457842c18c9a0b065ca864a837b06f457a42bf88122bc215dc0fd02cd0ade57282b78e2a0ade5d58712856b22a44794125824a059a159cd8b056708d46c642b184ae2baa13ec27d15dd094e1298aea855f217c41242ad94ea2c12155c35115d90aa617a82a985de0582048c09105531744577413195ca04c609882a98ec61c6a139c30104e508b6574822d82f208b2153c6c90e9d0a961f182a587be0592151c8f705472eec47d42a195d60a8610682a1836a094a14fc65115c10a7655b828e84f725bc13d428f939e0a3e4e58b0485172bc4145c41d0517101c144c38f05130e440b0427d849e09f64a3827b92e6059a13cc65515c109d6136827588e22bd2139c2f902c1023604687a484df0294111426d8eb209b65d3875284d711c4135caf504d71194135c48104d72bcc135ca9704c5099e0a58267829a0592132cae904cb1444132c0a90445098e44a8263949a288a130c91304c324540b1425f871a097e1c5816084a323e4576424f95de093e4a1824f824a251a126c4f30f49092e1be824b86f20582124caf104930bec0e842478702091e1bf8160839f2bc40e7c911039d09161ab824586ba0592121cf8d1f3906ee0dd8dee848306ec6f6423f837637aa11dc1bb1bd108de0dd8de6830f061c680422f830e33fa115c18719f908860c38cfa843f061c67c418d831a33ca10ec18d19e1085e0c68cee842b06346764213831a33aa0c8c19119a908460c88cd283ff064466841fd8322333a0fdc191199907e60058cc483ef068463641f5834231aa0f9c1a118d107c60d08c6683df064c62541998332) (ReplayFast.packedGroup 6 0x7b211bc545046f08dc218c431088736ec221c4431b9510c62188dd88a8b36942a1cd8f0a8335e429fcd630a7b3544219cd3b043f349c109c18b1a2907ee65c81a28317108c0c5c18b03f7087c0fdc21303f7336c0fdccb703f5062e0c58d068847328420fcc751915065e60481968487301c0cb41f7848607de0fb841f883e3e0a0fbc1f71f15090e1218423884610ce20f8f80884707dc7c4417582ea108e7a2842388463cea0bac1751e9d104e20984339e8610ce2118f38882705d47a642418482104e2138ee284830bf4777423f847e09062138ee0847f0bf4776423b847608fe2138edc84770bf4774422b845608ee11d823f837e383211dc42b1c3508ae2148e2884430884115c22b047706fc705422b88563862110c4291c4d085e10b8221844208ae0df8e08844310ac70b42178852389210ac215042f085c110c1bf1c0d085e2158e14842b10a471141bb8376085610a82178886374a10ac4311bc107f612081fd83fa08562218dd083fb10c46ef41f1847e07c60f881fd8886373a0f8c4311bb907b611d81ed83da07c62218dcc83db10c46ed41eb83d607b611581ed825207b666f821683d7062c68541a3834607ae11081eb842a07ae0fe8cdc8347062c684419783e2065e2098197832e068e0f681a3834607ae0f5843288ef15b423bc04515c111ae23b846b95ea11ae235853d94262bca29dcf3d0a770fdc79f45399d9e14e676685398a7214ee766853b885e3b3a29cc1e515dd10e675384399d5210e61c184388a6f000429bc8cb0a6f22ac446453582d614d62df85b887ff1d741ff438995e20e261c4853588820a4a200cae508031d84200453382d614ce0638533814a0212298c46515f10fa60b483e8862f05b418b436182d60d86054808486a329241a8ca4b06a30d841a841c7838e2b92297c47115f114b6318852d8f120702295c3d90a572ca41e9452995c214a63278529971609e2184cae706131eb4184cb8d0f550516184814485af0b5c57645278fb22ba2292c7a915cd148e3d68ae68a3b1f5c574451b8faa2ba2003c00710f1143e38e8ae48a1b0004446450b94462bca283ca3d15e9140e5228af48a0328fc57a4005800a232227fca3b15e913ee5218af489e723cc576440f881e2bc2278c64d15c113be3258ae089d3193c57044df904e2baa26dc82315d513660b7860889af251457740ad815a135e56f85e889a7251c57744d1800616aa0b9c17314190a8e1518aec899f23f457644cb91f62bb2261c8f515d913064e48af08977270c57843b5876a2bba1dbc3b715dd0ee61dc8aee897305c437344b782d6021225ac169006512c64e38af085db001417644a389462bda257c16d0d4d089e1138ae8845308a45744225844a2ba2255c9bf15e1129e5128af2893b289c57944998e322b9224bc71315c9124e38d8ae489231c54572448f94522bca0c2c18515890d4e1a98aec86970d2c576400980122b2a246c82915d5122e3d28ae68913287c579425984b22baa12dc25b15d5095e12b8aea890f05ac2dc446190562baa0ffc82515d507ce4108aea83370024297412983fe04a6094819b997a066e65a819b9966066e0f9819b8252066e65e819b8246066e659819b996a066e65f819b8d06066e64f819b9946066e646819b83361186638846181d231ca0f9cae102a504a6230812983e604a664f81298252121e244848788c2121e243848b8336122e647848b98ea122e0f8848b8826122e0cb848b83da122e0d1848b8866122e0f5848b980e122e58d8c0889131184244cae109133224244cc8d0913121c0cd4129990e04a664681298252066a243cc71090f033c6394485850e097219bcea7066f0cdc754448395d6120e4118483975e209a240caf109032744240c61d03c111ee072847b81c2058223ccae108f320dc23cc5cd053d11d614a847580b204f2239cd3708e71d9469c446f801214ba234c75d03910f2e13683cb879611a63b0816688cf2604233c98916090d36576834d86960d361a684678592119e0168164886710cc60d41f383e6329a210c4211ec1118e2108f5e88c307cc6544197832e311a209c41318ad117e574845f8156117e14a822288bb2b9c22ec5cb08bb2b9c22ec7e30f51116e72a845b86be395a22ccd8b08b31f9c6c6445795ce115e3f084578d661eb222acea708ab25d4754444d863e11360378320888f00140b244439b92110e0fc8dc6887f366421fcd9b087f362c21fcd8d087f35fc21fcb551aed10e64c18b04886f1f4c574440595e2101620284379666103a21ac85f1041102e41a882287ef132c1fbcaed07ef29e41fbc4c315e90d3e193834f96320c8a0bec17d069f2164574429388160a4e5af8404841b25c4106c96d160907e643181f995d60a4a0fac20f03eb08340b041ef8d9a1d3a0d2c3f7034b25d457741a1869e2bb20cfc46515e5064e0b4856283232b9c0c8c7ad03232e8c3d4418d9236063648c8162830f05040c3cb29028d04761f0811d87ba2c0a078caf101e3270c078cbc1137d002e21a800b886e002e0c3800b831a002e0cc800b99ca002e0c8800b83ea002e0f7800b801603c60c980f1833e03c60d080f1998a03c665980f1998e03c663880f1834a03c608e80f198e603c663880f1996a03c665980f1988603c662280f181e207e631c8ae0823b312c08ecc5f023b))) (q (q (ReplayFast.packedGroup 6 0xee232ac67f0cab1a0458241e395de078e0f186538b9a0dba195cb8b065504ae09586538242135a027c035009f013c25a465195ce19463f086518d6e0fca1a1c34315e510be217865193b62bba04ec0db013b03142774087813a021a327caf10c9f0c14327c43d0809152673a85499d1a152674f85488c5f2bac317c2850c5d19363ae816683472b9c0d1c84303471f7c184418f9d363aba091c18f0247048c0d146418c822b9a325ce331c91192678c864994b63c6a1f8cea707e30fc475446479dfe3c3a321c0ab027918b60f7862d8d9a18b21a3cd611ad1080e7538203868e3aa2084c109040703dc26942018402080e10181608c5b02f43ab45498ae615262a4862d8aea18b6762862d8aee18b611f862c8c771f7c31d45d995d217663f085d88c831ae4572463f95ca18fe134863f87de2b9a31ec28d027918ee3f28b048c733a7c7594087810e12da31bcdf10c6f0af46f9463595d618d6146862f835e094a167c287059d030e24880c38186124a316c57b0c5b3bdc316c61f0c533c0c310cf111e3d06960d281648c3f109c30fc4130c3f060c30fc4630c3f07ac30fc2ef0439184e3f181668c1b1ba4306c6ed02c5182e6b48d7e8c13172c4a6460795d2181e36086078fc2149a302c5e1090d180e57086038b9a180e42384f08c032ba4300c5150c0305fc22f43b395360ece1d98aee8bff036c2ffc0c509d117f624585fd81ee0fca2fdc90d0bf7242458245f995c217e633d85f98b8e0a7a2fbcaf30bef2b942fbc6b90bef298424e451d8a3a2ba22fac835066117ce06985f381ae05822f8c8350be316c441645ef87ee128a15ec1e3057b0af457745ed939a17b64ea82ea87db0fb42f6c7f10bdb1fd42f643ed8fda0fb63fa83ed8fee0fb63f883ed87da2c122f6c90b02cd17ae44985368bd3089c2f4cb430451179e0b185e78b7e064a2ecc6c50a4d174e41a85d38dd620b22e8c5d90ba319ec33c45cf94ee07ba2dfc6f90b7f1bdc0b145b995c216e61a885b98b4216e62b585288b6f2bcc2dbcb050b6f0bac2dbca5d094d16d644785b5913a14322d9c4410b670334208431b86362bd22d8c6f30b631bc40b145af8e0a16be384836c8b5b00ac2d6ca6115c913d623d84f4862f1bc418b45ab95c216ae2e485ab8cf60a7a2d4c62b0b532b842d4c9d10b5317242d4c67b0b5320f414f45a78d6e059a093c49d024f049c1b645a5941e169650881628b4706bc2d1cae50b4720d42d1c18908c114762ec851d8fc6147617b851d9752147214bca0f052d168652685a1949e059a2cfc19515c1167617d859d81ae164a14bc8910a6d09fe13f8297852e2c0a2cdc4db0b3720b42cdc2050b37216c57445998416166610481608b2f039c27ac44108210ece1d984f589ea2bca2cacae90b2b05e42cac239044d164e01c8593836212d22a6c623090d152e4e9854b885e2bba2a4ceb30a933ad42a4c3130a933a6c2a4ce7d1d0d151e57585478dd6151e41a848c84773bcc11dced1047515167558ebe8a87085474e45419d063a7229fce831d2d14f672d8e708a4338bc72244319c5e392a214c4310851147e6c88da689f336446d644d586d635ea221cd651af510ce6b28d80843f087c6a9442b9a2e34ba0c5c18b1a51108e68b8d28846f08dc211c54d1d5908de10a82378a963a6210ac215046f1524742421583da08562a38e7283db06fc0f6c4431cb906fe0df81ed8856391a0dfc1bf03db07b410ac215046f08dc6fc41bf837e38c20f6c42103db07b4211c5451b7d108620584218a8636a2205c403081715046c9440386d6100e29f8d7c86d70dac201c53d1acd0dae10f836b8866355210fc213043f087c69f42138316084e1098d2a834f05ac0d3c013034f091c0d3418b83f6062e0c58d1886cb06bc1b2caeb06cb06cc1b2c40b15c900ce0078033801a00ce0b4803380b600ce1548032810b05ac042c0d1010b022c042c203010905b61b5816d920a05b6487816d86ca100a092c6f7024b2844092c16d024b1b24092c6b10249107e4ff85f2858f1354163404b89aa012a1fdc52107f508be28f84f8831f063c11741a3831e068e65181a38346107e2118cba83f7063c0fdc1fb083f107c652417582ea1082213c4270841161678a8f248aff3c5c791457b9e2a3c8a2bccef91e1115de77c8f068aeb3b2412045739d4a3ae22b8cea31d7115be7528eb68adb3a8c75b45659cf23a422b1ce7b1d1d15867288e668abf394c733455d9ca639a22adc22b1c7506ee6d981ba8ab336d40dd45579b1236722aacd871b39154e6c48d9e8aa3356c6b8400b8016352a117cca303f5063e117818f831e31e2117cc75191d07de7ba81f6843b3dcc0fb42119eea3de20f5cf731ef104a60948d32801704a4005c00b1a6906660f58d1a82531544094c211025308bc094c21d025304a40ccc19919c515460f58d1e8a9f07ac68e41f79eee07da0c1cf69030510867ab842088c73d4c23141759e6205d2213cf2f02e9104e795841284833b5c120423f9daa08fa17eced305fb0bf4213c4271dbd0bf617e8eea8a9b3a542a5ce810a9339bc2a3ce590887390c215c1bf1c5908ae6ff822a844337f411042179bf6085a214cdf7042906fe11b81bf885206fe21581bf9bea06fe0df8e04885710ac7094429885238820ddcdc5037507f66e181fc83e337040f844319b7a) (ReplayFast.packedGroup 6 0x1c8a387c8a10e1d14e6575853990be14e22f5ca0f0bd517de25485f68eb317d4575454d8f1215362e2854c8b270c042c9426384c62bca0d3c00d034d13de1d984f68c0b24843024755920a1d561e48755921e14ea3a8c7830ea316f43a8c5d5090d1d363c3874d8d5a1d3637884ae852f246414b43c387860f023a0c2070e8306243a0c81304a5079e15e81e68857153c215473d83f21cf61438437886e2ba239dc64d0cfd1ce61bf8af88e671ab424547319d8a08fa395c5910e9d1c8e3918af2835b06b402ec05d09691c9e07681608e4b11dc18f47238b421c8e35b850a8e431ac4257471f95ea1c7e526871f914e140238ec7610ea91c6e06c871b81761d62383cae70e0f1c1c245471995ce1c6642487198d721c6638382688633016418c4717888a1042074c0df01d3038c0b040cf819e03a60748ae08aeb15d42bb414780b6097a0a1c143028f2c840a346939d5e0bf634982fd9d820bf22f4c5e915d11c565708715853e1c565c083868c9b1d843264115822a059a0aaccb502ab32cc0aa471395220612388c1ff0e232ed426d43419c820d061a08e3e8e1f1694387c88f0a191c3672a870d96ca395a2a2c54504751c2e48e870b86e62bba384caeb0e1307fc384c4db0e1307e4384cbb504511a5e0a986978d2e2b821d9c3b315cd1bf630b86fd8b821bf63c186fc8e0f2ec41e6407380e6059234ccae90d3335d434cc4590d3335fc6ca462995c218a664486988a371a3c31444098812146a260caf109831304383cb970955194e3298aee8e0b1d74382c6c10ead1c0e48f87039242058a37ec9210dfb178c243444d836e1136006844d8602113601c86fc820f00e418f4105820a041e083844d889a099a21fcd9b087f10fc381cd751afd1c06576870183421c065ad83348dff038c25a46fd82c21bf606a84b48df7163c37dc6ed0deb15a40c946ef81be1b9a374cd8b0dd31a246c6432386461ba65ac83208dcf029c25b46e5818e1b9606481608dc71a3c78146e181561b621dbcb59076d1b7e2e481668dbb18cc36ec63102c51b6e09e86db965e04fa367caeb0d9f18cc36746d987aa1b665ad83d28d9f0204367c07d0d9f1b3c57546c98d922bca36bcaf50daf140c36bcba70a011b5605583d48da701540a2459f906e167e2e684f0812302442cf46d180060592367c8350d9f16c426d46c98a161b265d0848e86f3000c1bcc3eb02c900fe01f837985e60de235fc98702cd1af603886bd80e60d3a35dc8ad0a191abe01281868d5707e4355c8590d571aac57442af8dd60aba353c6a715d505de575817782ee1abe3538ae88d5702ac11146a98dd6124a353c8590a8d1a96055813e82830504352c0370279199e3528667804e199e1df81648c4b38fc312ce610c4b38ac29046058c4a1812103c667040f081c57446a582961a9605081428d47112c351c0ab079d0e9e33d83a68d43053c350c15116051a7e572869f89521a7e579869f8d721a7e53084908d37298434dc2f309451a660fd83b88a930c742a4cb6106490abe31582ae8a7705c40b3432b95de0cae19584d68a73183c2304243848614e629c853b8a76152673285499cee152672f85488c3f090c30f45758a7215d211dc53b047714e411d42fd8a720bf22a7c1b90a9d10a631b8428842f18dc10b440b8372102e0cb840b881636b2110c6370441156e31b855a833306e40cc4129837204a210ac197042b18dc10ac1b9042b085474b41bf837206fe31b81bf832e06fa26ac1b909ab065c26a44038372100e0cb840283db065c0f6c1b903db18dc0f6c1ed1ce1062e0cb818b8372062a210c1b90843065c2104695832e1a560dc86958816369a10fc1b9043f065c10f42138372084e0cb821283f706e40fdc19703f5048e0dc8123832e048a1b5c1b906d7065c1b5c36b1b01154600585508a8706e42a1c6370a87065c2a144278486109a0bac24302e9104e12184128af314ec2bc45778a7615da11fc539047d090629c82419d960902349c53b1de91a3e29d8ef68c2b1854347c61902c506a60d4868f835a058221ac43515d51a360da868d836e0582345c43f0d17357c6b4467795ca19de20086778ad619de3b086768d131fd4344c7f102cd1a1e57386878efe1a1e3f181908d032bd4340c1670d031684340c8a505cd0b5622582d582860b560a082d5814e0b5602d8160837b0b540de467f95ca19fe287867797420ef20b6ce5502db05b472b465393a2194a33acaed0ceb164433aca7709e502460488ae68ce72b9c339c5cb0ce71fcc1e6429385262bc2338ccb50ce31a0c659422595d2089628a822582fe089212dcaeb04b706bc12dc28504b519be572866f8ad219be423849084b32bac12cc28704b3032c12c466d832e19b60dc866d842619b623983328a97152c336c41d096119ae1ac866b86b62c0a2bec57d0cd7159c0c9451b95da146e22d8e62886f146c21bcbb1086d199e3c28ae6892b294424ac49515e91996578866585f6199620e82d385a60afa32fc89106d9002e0dc800b9a22002e32f800a8a772bdc29dc46b1de106e657281b983722b9a121c53b15ed065e5728197832e090e23b82428cbf066409445df8c4a177e2ef84868cbb11cc689426984d21976320848a8cb72bbc32dc5cb0cb326341eb405180a2196601a84b4877332d41dcc153196506560ca83b98b9a)) (q (ReplayFast.packedGroup 6 0x65e31b8197832e06e60dc8237846e3afa0ddc37703770ce40dd424386ee090e19c82428cdb1ff4336c79d0cd9187e19c861e8a7b0ddc29e440b8f3a102e3fe840a8acb0ddc2b2430386ee0c0a10ac377042b1e7410ac7fd042b1a3c10a44d58f3a13563fe84d488071e74201c7fd0805062e3ce818a88431e74210c7fd08411a563ce86958ffa1a5210fc79d043f1ff410f41238f3a048a199c7fd06650dae3fe836b8f3a0daa2a8c7fd0aa1002e3fe800b8016206e6ad8d728a870ddc2a1c7fd0a871e742a1c68f0a85060e19c818285df0ce4177481586ee39d2408c7fd1ab1203e3fe8d56901b0ddc73b41138b9a044e41b81138226203606084f0822720dc089c4790227044c294480b813a130a026c04d09690b0e22282c28223093c088480585c2201659c840e822f2bd408bc6c3022f045c27d480395ea200e3618803949e13ea400c2071003081424146138fc2184a089c375021f10bc18f410b95ea042e087810b879a042e089810b821613ea17cc47b058507b622082f8821f043c0f6c11705cd06fe3fe81bf86ee06fe3ce81bf837e07b629e81ed8fce07b23ffc7b90eb105f60be86aa89f313e40f8407383021d3a016c041005b00b403944498892066a3f3ce3f0fcf1c34720433986721f9e3f387ff95ea1ffe7b187ff95523d9219cc33915d11f9e7b187e78a2e3d9221fcd85087d14963f38525847a2ba2088c48b0223044429244d395de134e48884d393a2134a3fecd4d0ffb081c6a7468b95d21a2e6bb868b9b061a2a202caf9080b0e14202c5110f790f5e57783d7880a0f5e20783d795c20f5e0f283d68fb32bac3ec47bd8f7a2be23fdc6e31e211fe646587f9919a058a3f9c46515f11fae05787eb812e1fae2d087eb88ca2bca3edc375063d1f6635587d98f2e07fa083c42d020d1f5e57987d7949a123a28fc51f08510dd623b8ae4810b02a4042c37501091f560b087d581aa1f5612f83608df7186c37dc8cd0df51f4e57987d3949a1b223e4cd8b0f9308e46c647c78966128a109caed0427112c109c05f04251f162328af68f6318743d8478b82c61e2e381850c8c530b0c314c3070f150d2e288845e84272bb4109c4c904270bcc1a540b58f3a02d605a821382b2084e65a821283f71e740fdc1fb0c511e76638879d98e6033a313cd6b0c4f35fc3ce4207840e189e3138aea861b1444186479781561e5a3e1c76d1c990f5e2e683d68f7f368c3dfc8191b411ef65ba83c08f731e1c3dcc78902c519c6577867187ae19c65e084d683f707ec338c1230ce319c464f47b1907a07fa3d6cae50f5b11dc33f44fb85ce13ee5de84fa8a770fac29dc9870a751eae16887ab8a2a1a8a3d4caeb0f5320dc24143c99caa0f261e48e568eef02ac0fe475583e21d566ca8daa87a339541e8c7551cad07f61e781fd96ce0f420f8c68f03e106ee34781bb89d206ee6c281bb837607f66cc81fd8ab607f66d781fd8ac207f60fe877786061dde3b687778ada1dde72687778aea1dde73187778af61dde73b87778eee187a214c68f08511e9e34781fc8ab31a3c2ac45638d1e06ea0dfc68f037d07b634781ec8a7714ec0b2451b882a146e1b88410881338cc204ce4f0813102428dc55d0a3739dc28dc5630a373a2c28dc56d0a373a7c28dc5750a373acc28dc57b0a371cc428dc51b0c3d102672784088f47115474943479b320d1e21f834788b20d1a235c46b15ed1c762c3871c8f431a24573462f896618be25483e484b72bac12dc25b0c5f2cc4317479f9caa1e7e4878e568f3b365c3cecd5f0885122625984898952122208ac0c3022b04542494507919a141e2c784f289ff2bd427fc4ff0a0f2f1428345f58efe17d657585f590b217d635385f5973a17d23cdc8310f3720fc58247538b0e1d4e3b087528dbf1b7c577479995ca1e663b087998ace19fa029cae900a70a1c029c22900a7014c11146df8dbe09f2195caef065725bc1954797850e088a3cac03d04511e4e04f814283432bb40d0c35303432c840d045ab8d6616ae3f085ab8eba12e21c3cae1070f0e1c2d5cb810b551e46055879188820f3a38ccae50e332a5c38c468f9b721a3e3b28db682531a3c094c1290f231e3c6964129825235123c7cd370f1f34e43c7cb4f1a490dde73683779cd60dde1bb878f95f21e2e1dd8aee8f0b12243becbc506d91dee37281a68c4f1e2c57346238c46189e31381628ef32bb43bcc05f0ef311141a547779d161dde78f87779d3e1dde78887779d661dde39886e28aaf2bc42abc3710aaf10f42ab477595de1dd60f284d28aaf2bc42abc2f10aad1dce5518008859f0b3c57545538b22154a2c6cae50b1b15ac2c6477195ca1dc63ae87718d6a124a195c8950655163605e867e8af316342bcc58b0695155e20a840e870f0e1c570455390ce07ba1c3c5c9070f19ec1c344e98aae13a62a984e99b1613a66c684e99b0613a66bb84e996aa35d207ac4e901eb03d42784259840a09620e5c0110397005c0e5c1cb0af30b342bcc43d079d15de579857785d615de5828577951a142a120c2410af1085e120857683e307c410b468f8252351a2bcc68f0af108ae3478f0484430884115c637045708ac71e476f844238e23b6c2211c6d08fe763823e8e4f03ac393476b86261dae577876b84061dae3b8876b8eda10e23b2cae50ecb21245734723812a) (ReplayFast.packedGroup 6 0x2bb4479c8af11e7279c479c12511e523d62e688f5906e1c1a0f7c5bf03df07bc0b148f38a0e058a0f7c58f03df21640f746bb91221aea472c77f11cb184c3d7421d82d20dfa0f5c1eb0439233e57a88cf8d9a233a471ca4f09711a3e57a868f8d1e225a437caed10df3904437c45b10dd238645384fe91bf235474f48db81d21212450c0e911411da647184fe8c0f0bdc303cb930c0d1d9e3b387698ed22c1246cc2f10e2d14e641b853891af048c21148d59cc6203a469c0a5096d22d645a8e869193049446448d1806a0582467caf5119f2a94467c8af09fd232614b86dc901b3a84759447588f611d236fc0990dbf024c36f477b8d6e12e2387c0130e1f00543bd455981021566041870e889b0044226c00f089908862ac82208ac7158c110455b8ab2156a108c5630ab5060e0c1821083d7060c0f54565901a1592408c80d1d19203e4068e8a825304a440847a79b621e9a28ccd43101d145e28b851995ea146655485198a322ba23ecc7d915d104260848ae08fab08043ea48738c3a21ce1c288728587033c16148c786fe2be22cdc2070b35102e2058af0873f0e7c5784887910e2baa33ec67d15c110d621a8aea821f043c5784825819e20921a5c34b15d123162328af8861b0c3457c48b988e22bda283c50715d9096612c8aea8e47026439142718eca09c2425c84b15e1177e48d85de8f0328443c04033819200ca402c80515e113ee27d8af48beb17d4575478d8f1a22e650888b98d960c5a214c8b9085106e66d781b99b5606e63d381b88da70534369487d870a21f2389c9d90e251a5634a8428886f2ba421bcaa5086f216421b48c390b223063bf882c80132a8400448b39b2a13e2313c8b30c4d102e1bd81d083e3102c0f8459f8b3e2b8245fc001117f185c45fc61b02c522f62b688bd9d3e22f62ba88bd9d6622f639886219e16188657a862195e6188677d862186921882199c33308650e7e178839e9177079445dc42d06f922e66af8694916f255445bc95909fd179657485e5954a17962f288b790ce10de3668436831f063c11f48159cc22052425c385109522d6719888a916722746ca48b1993e048a451ccb51147056465948a1851a097244ec4591aed226e6c5889b9b1a1ff611c87fc91332bd444cca4d1133229428145a78b4e0f92368c2390da1225e0588897812e225e0578680888f362c223cd8d088f1ba4223c23d088f08e422348939b16224e6c68893847a224e11c8244911b08ac7884873819e21ce2208292909721cc578479f840a0c323c0c78110950dde72a83779cae0dde3cf83768e1b22ac33a40c1818213c20fec1bd03f9189640a86258e1a1892445ce49110507b657881ed88f607b2444cdaf0f4d221e3bf8887906e137a442cd41101d177e2e285de9107397c40a4881852a077229ac5d50a69070e0e185a08f07108c199430b80760c2e02186d883731db40dcc1f103710bfe17f830b86162bc22efc7830bbd07063c181c085db0d5c17640fd81fa253243fc17b08bd21f6220887d88f60a4a43dc3331ad521e60fe887980d221e61df8879879e07a60de81e890ef217c39542ab8556059243ac33308850f1e15283c6844f3a9c113cea9044f0fc41134873888221ce07382928a7738d47244227931a14ea039c073044d086e72f821b902a3a1a10cc2190437086c1e748718b420b9a155caed05570b24155c357055521be749886f9b0621be1a3886f9b5e21be3d3886f8eda21be6bf886f9b2a21be2af886f9c9a21be6d5886f9cc621be0f8886f901a21be719886f8aca21be724824287b33a6c34943c787b20f1e1ea83c785920f1a436c7551c6521ae6d581f090d30ccc434cd6b1afd218e16683ce90af02ac029484d815611d2210c421085104f6053813c8c4315ec310c6e30c43188430f42d385a62bc2425c6cb0e41164e02c85938192164a424c6231093058c424c58b032500ce01c8032908b02ac36d45e182c615362f0854c886b217c21ac435108b2ecc0ff453d8a4214f2183c781060f1e0c0b142bf857e0c1e1838774882f2b9c20bca97082d14966c585258a4a3632004c86100111e5e3cb8ae88bf739542fdc5fb1cad19f62b5867d8cfa14a2421c24f02cd21061c28841883a16ca363c6c7095d0f2e23483cb82ce0f2e2c183ca907f2bac41fc7b90f5120ee572883b8eba20ee359850e90730e9c2944833851a061a418cae710632a5c415c6b90e0d20a607382ce877b2b941dec761077b15ac1de4827840e209e10284da904b1874167468f97521a3a411c9ef09610306060829e904310bc410c9d105c1207e4e884f0903b09ec40ec5c906f90b0e30e82c2903710bc40dc9d1057d1ff6292816487d73a9c1f5c3eb1d511f8e4fb80088d1f025c347c0af0d1d0de675383799d520de61f8837986f2080a3ebcaf30faf22543eb479d86561b7a32cc5c90cb11b16448836e8d1f2bd4347c5a10d1f140c347c31b0d1f2294327c6c502cd18de44887b889df1b1418d410f86e20922084c52902130dd4084c10f053d0136127804d8212059a01ac0350099118e05d84ee881322443294377920a059a0cbc545032f065c1bbc3131cf90ce63f183398fc20ce631d83399206059a177c46305dd07b60f68af084770a041144237870a193a0dcc37703730ce4204419786ee065e3ce81978ffa065e34781978476)))) (q (q (q (ReplayFast.packedGroup 6 0x1324035cae700d72a5c035c46b00d70af4035c6b900d70db4035c69b00d706ac035c16b00d73444035c1af00d73684035c47f00d706c4035c25f00d70624035c47100d72bd4035c6c900d7292c035c13500d721cc035c23900d720d4035c62b00d724dc035cae900d71444035c20b00d702a4035c5e900d701c4035c3c100d70eb4035c07700d7112c035c1d900d701ac03dc1e700f70b1403dc2c700f70fec03dc4fd00f713dc03dc07b038b39f40e2cae7038b3d440e2c787038b35dc0e2cae9038b2bd40e2caf3038b2a5c0e2c6c9038b16a40e2c62b038b1ae40e2c36d038b38ac0e2cd5f038b15440e2c199038b04a40e2cd6d038b13a40e2c211038b116c0e2ca4b038b04d40e2cf27038b1f4c0e2c723038b3aec0e2cab7038b201c0e2c65b038b194c0e2cc89038b07ec0e2c06f038b35a40e2c68b038b35fc0e2c889038b1db40e2c55f038b0c0c0e2c243038b27bc0e2c297038b1fe40e2c849038b12c40e2c5af038b1b940e2c295038b0a3c0e2c149038b1a440e2407b80f607560ff81d590aa075643281d58a12075614781d5830a075648881d58db2075618581d593060fe2038cae700e308e4038c46500e32bcc038c4c900e32a5c038c46b00e30af4038c6b900e30db4038c69b00e324dc038cae900e31444038c06700e306ac038c20b00e302a4038c5e900e318ac038c47f00e306c4038c25f00e30624038c1af00e311c4038caf500e31b24038ca4b00e31f4c038c87300e320d4038c91700e30c24038c92b00e307e4038c85500e32194038c68900e31654038c23d00e3088c038c50900e3000c038c24500e30754038c9e500e30594038c70100e30c5c038c07103c7244436c403d80be00f6225803d814e00f619a803d840e00f63bf803d8f0e00f61a5803d95d200f65a1803d82f200f6288803d8f3600f6114803d827e00f61e0803d95c200f601e81e3875a078e4e881e383c60d36499834c866b062419acae7066b20d419ac417066b245c19ac5cd066b07e419ac6db15c1076657481d9841607660ea81d983b20992121c45b04873904121c33504873934121c893048721b4121ce630487203c121ce4104873bec121c1f704873924121ce8704873a84121c573048715d4121465b9222196e5e0865b935e196e0c6865b8db2196e2be865b8cb6059a48bc1af122f245c2d14873847221ce5738873906a21ce15e8873899221ce1c28873887a21ce235887380ce21ce238887388ca21ce23f887395ea21ce5798873952e21ce35c88738d9221ce1b688738d3621ce0c48873882221ce57088738b9a21ce439893d93a224f6294893d853e24f61e6893d81f61682208c5f308231074208423995e208e6033823988fe21f2116c0a5045b082c116c143045b099c116c2390459073e3fc81ce92732b9c49cc77f1273123449cc7b7061124de31589368e671e1c39949378efe24de42d85a28bc309842f041ab836206aa3cdc05f0f370a543cd49359e4e104a499caf312670a5c499c61d126720f4499c91b12670634499c0f512671fe4499c5b1126715a4499c58d032516e641e85b9952e16e635c85b984d616e62e688e481eb274407acaf301eb063407ac56901eb03d42dcc4f10b7316842dcc9330d9114a62b585298a5216e606c867e86a316e41a8c351126b172438a49318ad21692284caf30a1316dc284ca5f0a132bcc284c5b70a132a441b641c39492070e52581c2862f2ba418bc511062f119418bcaf3062f11c418bcaf5062f11fc18bc46b062f0dfc18bc25f062f05ac18bc265062f0f0c18bc181062f1b2418bc3170a132924284ca4b0a131fe4284c29d09611126284844886ab20d41aac7b909b501be215806f88e62212035c06b00df01bc1aa479382961e4a3cdc44b1089061652481859496061657881858c5606161b3818593ca06164f8818585d606163cd818480af015c496c35d0e0116a657085a98c3a16a641e85a98b5224b633e85a08397017c0e5c511039722040e5c0ab0397072c23d42f9888a0be20d5c1ab02c1061652f81848d632a5c358c6b1125b1734496c8370f4924ae26d892b97321232494c83703d3187426d406980d207a247ac8f515cd249e6ca87a68a07140c493cba905cd249604a89258d6e239248ec1fb12390a0e350828396060a0e1418148924711f4491c47f0be50fde1fb8af684872bd4121caf304870d24121cefb04873c2c121c24312471884491ce9312471cc4491c4551d65247e7318564842b147c10ac45915cd065e10a8196923b10ac442433992020ce248bcb9d0919243e17d884091bf237c759488b9ad21a620fbcaed03ef39040fbc45b1115060e0c181f68c0f2ba4303c8590c0f1dfc30348f991f21682145c593051524361c2890c913b2bb444ec8af113b27d433a44f989f2227644e81f0921b110436a423f9d5e08fa38bc0cd0e2d242e3b78e4c8fc3082c299460795d2181e36086078fc2181a0d3c47d034f11fc0d3c37f034f1b940d3c0a7034d242623f890986fe241e12f86e68c1325cc304490582d60dfa47ec12502c51dce55b877393e21dca17bcb9305ed23ee23d87168ab315640b347578d9a1d5e31687578eae23ee3b38166867b32d419ec33d196523e62e488f992e6253236ac5110da9208e308882290ff2ba443fc51110ff082443f48f78efe23de309830891e7) (ReplayFast.packedGroup 6 0xa2417c40f5839e2bc2033caf300cf2b9c033ca9700cf1ae4033c83500cf1324033c46b00cf019c07ac18901eb1bcc07ac6f101eb1a6c07ac36d01eb224407ac7b901eb040c0b1406795ce019e5798067952e019e57c806788e2019e57a806788fe019e23e806788d6019e0f3806795e2019e31580678d72019e41a8067827a019e26480678b36019e137806795d2019e2888067830a019e57c8067827a019e5738067906a019e0f3806795e2019e315806784de019e57480678a22019e2cd806795e6019e238806795ea019e23e806788d6019e26480678776019e48880679236019e0ec80678966019e34d8067835e019e1b280678356019e0ff80678f0e019e054806783f2019e03380f581ea04d636c813580ae04d635e813483b3079c0eccaf103b324640eccaf903b304f40eccae703b320d40ecc62b03b309bc0eccae903b314440ecc59b03b32bcc0ecca9703b31ae40ecc26b03b311ac0ecc36d03b324bc0ecc41703b30f340ecc7b903b305a40ecc37f03b302a40ecc5e903b31e840614185869a061634d8185836206160d7818586ca06160d5818583b2061612f818583fe06163c381858f120616054818583f206160c2823d80ce08f62f4823d844608f6364823d80ae08f6380823d82f208f61ab823d848a08f609a823d847a0f964f583e5879a0f9649d8366869b2b9c1a6c835069b2bc41a6c62b069b09bc1a6cae9069b14441a6c59b069b11c41a6caf5069b2bcc1a6c6b9069b09ac1a6c46b069b2a5c1a6c36d069b0f941a6c891069b06141a6c82d069b1ee41a6c169069b08e41a6c0c3069b0dfc1a6c5cb069b02a41a6c3cd069b1e842f4426f90b623020c2ca4b030b29240c2caf1030b21540c2c8650309079e57c81e795e6079e57381e7952e079e35c81e7906a079e26481e788d6079e23881e788fa079e23f81e784d6079e57a81e7869a079e57081e791ea079e2e681e78c1e079e57481e7882e079e1e681e78cfa079e28881e7840e079e0f3826f8f4209be34d826f8bd209be05481aa8473030c13741e78c1e079e57981e7952e079e35c81e786da079e0f38239912208e611c84898ad21ee2208caf3082322543e943fb874e1c52172c35705c90fe6181856c87d3297c38943538b861c521a6c43d069b0e14208433588a20cd622280f0838b10740e2c2890e2d05462f982e0827b0bcc09ec1c5027b2bc409ecaf9027b119409ecaf3027b11c409ecaf5027b11ac09ecb9d027b2adc09ecab5027b2b9c09ec835027b2a5c09ec151027b04f419ac03d01fd0546570815193a205462e681518b3e05461a88151882e05462b4814f8c6e1b22081c5c5082d03fe57480ff95f203fe28880ff88fe03fe23e80ff899203fe02f80ff852a03fe2c980ff8dca03fe22580ff815603fe22480ff86fe03fe12f80ff829203fe10580ff8fc203fe1e080ff829e03fe0a880ff8bd203fe07f810382060cd603b833587360c7a119c26504672c0c119c179046708cc1224317906a0c5e35c849283cf2bcc0f3c6b503cf293c1f2413d838a04f6578813d95f204f6232813d95e604f623f813d88fa04f65ce813d899204f60f3813d8d3604f65d0813d835604f6573813d952e04f63bf813d926e04f62d1813d91ea04f60fc813d95c204f602f813d889604f6372813c83cf2be40f3c46503cf2bcc0f3c46b03cf2b9c0f3c83503cf1ae40f3ca9703cf20c40f3c36d03cf17140f3c89103cf16c40f340f5923603d648c80f58b6203d60c680f5978203d657980f595c203d641e80f58a5203d62b480f581ea0c5e49784f08617172c47242e585920d4a171c64d0eb50b1e50786ba83cf2bcc0f3cae703cf20c40f3c6b903cf2a5c0f3c5cb03cf0f940f3c1270229071657c81c5870a071623281c595e6071623881c595ea071623f81c588fa071623581c5858e07164da81c5933e07164dc81c5973a071655b81c5956a071618281c5807a071626481c5838a079e23f81e788fa079e18281e7887a10420e2cae1038b20f40e2c351038b0b940e2c4b3038b2e840e2c69b038b29740e2c189038b06ac0e2c529038b017c0e2c47b038b079c0e2c297038b22440e241e78616079e23d81e7887a079e0b581e795c2079e57a81e795e6079e41e81e786a2079e1c381e783ce0b8e57982e395ea0b8e3c682e385c6058a0f3cae903cf079c18bc20b062f1a0c18bc6e7062f0244084430b91020c2e573830b8b722ba2172c46505cb2bcc172c46b05cb0f94172c6b915cd0b8e57082e395e60b8e57a82e38ad20b8e1f482e385ca0b8e2bc82e38caa0b8e0de82e3953e0b8e54582e38a020b8e131864e858f0c14163c47d058f11fc0f642c58b9a105a137caf304df1684137c49d04df1f5c17142438cd6090e1cd832684732b8411cc83d1071079e21e81e780be079e05581e7852a079e23d8148807b00f457c4185851e06120f1c83d03c7185426d41d5852a09ba0e2c1c50ef106e62ad81b8807b0bcc01e41c5837a143209acae9026b144409ac0a9026b099409ac709026b05e403dc30b02c901c63be848880d708c4335406793de019e3fc80f0807b08e401ecae7007b0af401ec4c9007b11ac01ec067007b11c401ec465007b11fc01ecaf5007b2bcc01eca97007b1ae401ec36d007b1a6c01ec1b1007b06ac01ec25f007b00f4035c06700d71194035caf300d7)) (q (ReplayFast.packedGroup 6 0x1a0e17f86838ff20b4a15ac8cb056919b62388af487b70dcc1edc2a507b519ae42f866b83f219ae42c866b83ba2ba230fc5170f7901c61a180708b0711642c1c6e90b072ba42c1c0030b071f240b241b99ad206e62a881b989d206e60dd81b9851206e60dc85839b16160e6c685838dd2160e36886988ae7160c2b9c76104d913662e584d88a071774281c97312d513de2818af4896f081425bcae7096f357c44542b5856a2bb2237c16308df22a43c542b188fe2bda03cc33700f3000c0d2407780c601de03b807980f22c0a04dc1f90137216415840898112026e04d84b685b3113c237422f89ee08be11782d8897b12f42b9c4c71605159e57385678b8e1a1a0c9c567032716040c943b79d0e0ede75083b78ae60ede2ba83b78af60ede1db861e8a1b13cc286c8ff0a1b064c286c35f0a19196e17e865b86263aba248cae5092316c4248465388e22bda23ccaf708f300f4572411195de044657081118c3a04464e88111906e04462e68111822211e2153c591054f29dc153464f8b82058a31bc37504f10db60fd836c8c4f19b457245f38eea17ce15e831e8bcf058c2f3c5890bcd172617987da8b871d942e1c83704a9146e220851a8b7704a42ddc1991a2111de28b8aaa80932b94024c4770091168e3c386b0890f1384243424385e6090a284c5a30fb1073e0e78ae6838b0bc40e241f183d207c210fc50915d507a610f81e883c7078c57545b9816224922d7c8f715cd16a643e8af086d70dac57242e585ca2bb229cc47f15ed02de05b8aea8a4f14e4575405780ae2bb21f2c82315e1002653a8008870302bc36f41f383e62baa068c38107c9021e1c68087841e021e068808685ef2ba417bc2f70a4d168e3888aea87d3213c1f4454d922a15320d2c1a51d4d01be0378ae48b370bec57b45958b4216560b38595914e1b5a0a7c5bb029d044606081108af32b842bcc83d01810d561aa8aea8a5305c419b435186a22b820a0c4450281069675481a587e20692286c3750641142614385098402094a27ecaf109fb18ac27ec9ef01e107ce0ff81f3976607ca27cc08b0ddd137657284dd907a1376375867689332b9424cc6eb0ee1122601e8489852e2bb2243cae7090f0ecc243c4dd090f0f34243c7f50451117e575845f83ea117e0748634885f11fc57b441388ca2bda1f2c08b0fc10f4e42d83d394e61dca09fc44b027d0f3e57883cf85fe0f3e17983cf90462bb21dbcf1f076f3c441dbc6e3076f1cc41dbc3131d65040e0818ae6802f005c1dbc011076f097c1dbc511079d0d0e5308342876b039c1dac441076b0e141dacae9076b0a1c1dac791076b24341dac0ab076b009c1dac06d076b014c0b2436d9a4a0db6572836d9a220db6239878280cf1194033c47100cf019c579433b95ca0cee2b5833b89320cee248833b909e0cea1b5c84710750d960de8365915e0f4a1a7caf5069f29dc27f42b593ce0ad21a6ceb105f900960148025804a04fa15dc0c105750d1e053870e866b214c19ac861041906a641a8ae4808314443514037808200de01b83d480bb058402ec2a900bb06a402e42f995de0be61db83b4851335a4144c68b051336141a3426f830209be3668222847b2bd411eca77119d08e65738239908e20aa116cae1045b1734116c9d1053d05060b0814188f6050602d814083d307ec0f4c54f03d334b40f4c88503d335ac0f4c36b03d3189c57341519e3e0546209815083cf1e2424341d9897a128a07ecae101fb172407ec0fd053d073e20184f8830b35dc34a4179993e05e61dc818a82a305d40a8c2ef03d5053e2eb8486827b11cc572413595d204d60bc845e82330dc427a411382a22bc2084c3d502131144279403d85e600f601e8af881ff10bc402403d88ca00f205bc83d03d1019e3c68af4807b2be401ec6eb007b2bcc01ecae7007b2a5c01ec6b9007b20d401ec03d00cf1324033c46b00cf11c4033c47d00cf11fc033caf500cf02dc033c4b300cf1a6c033c1b100cf04d4033c06701ff1dfc07fc0ff02132b84084c5cd02132744084c61d02130f34084c109022713c4089c113023303ec08cc569023316840a740679abe019e0338119993e0466091811989920466573811995e60466238811995ea046605b81199a22046603781199ad2046671581198aa204662a78119825204666b6811989d2046634d8119835e04666d081198422046623e8119835604660b5811988fe04660d88119826a0466793811994ba046652f811989660466785811988d604667a881198d72046641a81199df6046609e8119807a0466184811986ca046648b8119925204663678119819e04660fc811995c204660e28119869e046675d811986ae046608c8185927208b208cc119030b0d240c2cae9030b35d40c2c459030b1ecc0c2c78d030b1ed40c2c85d030b058c0c2c18d030b18ec0c2c891030b14dc0c2c86f030b27840c2c20d030b22b44b540b788fe02de23e80b788d602de03380b780be02de57980b795ce02de54b80b78d7202de41a80b7827a02de1b680b7912202de0e780b78efe02de3c380b78f7202de57480b782d202de14a80b786fe02de05280b7826a02de36e80b7892202de33780b7816e06120e7caf3039f2b9c0e7ca97039f11ac0e7c6b9039f11c40e7caf5039f20d40e7c5fd047106165708185866a1b6a09acaf1026b) (ReplayFast.packedGroup 6 0x664037c06f023f208c08fc123023f1a1c08fcc9f023f0f9408fc11f0d2b1194579469199121a460fd869180de34421f2caf707cb2be41f2cda307cb019c1f2caf107cb2be41f2c3e50d232bbc348c0d106fd100e091854e87cb177c1f2c9d107cb06341f2c7f907c9004600884039b42100e1088403880616ea008c69100233444008c199002304a4008c00b00232bb4008c0110d2b357c34acd6d0d2b13a434ac55b0d2b0a2434ac69515f11c5e57487179aea1c5e22c83d48d2b2b9434ac8230d2b2bdc34ac03d0d2b2bbc34ac37f0d2b083c1a346919a221a460cc869182521a4600586919b461a46108869189d21a466af8d6c8807002c201c4e90807357c6b640118066004602d801195ee004668880118332004609480118016004657280118022100e00684038356100e22684039046100e6d084039ade1a52153c6f7054f217c1534185880606122d9ca770e39118e05c846288a719fc229c0b904d90a6e53b829b8ea60a6e2348166842b0a6c10ac4530d21061610a81848337131c0cd41ef94ee07ba20cc4190b650076010801c8e17017c44042eb95d20bae05582eb850e0bae3c1866682bb057417546b18c561cca32fcaf30cbf2a5c32f46af88e22be2246c48d0d5f2e74230420d841a1abe3f4827a8d471fa410640bf817e13ca312cae70c4b172c418451d95d214763bf851d90b614720fbc1f70c4b1894441424b80521aba0e8c70b15f1004e00981d1801a074612581d08d2f058c34bc6ad0d61003e007869780261a5e1bf8af88ca71ee435e45219106148640a85218fce1482300c41d0e2d167e458806e8a6f2b8429bc61d0b3d13f610384fd8a4e2b9a12dc75304b72e9438e411f835e047e142811f8196047e12e811f95ca047e12d811f8dd6047e08f84fd8c8213f63b284fd95ca13f60d784fd8e6e13f624984fd8e1213f632984fd90522bb208fc765023f2b9c08fc593023f13f408fcae5023f096c08fc593023f047c29bc03d0a6f2bbc29bc0d106fd047e572811f84b6047e375811f835e047e142811f8196047e12e811f8c82047e3b2811f95ce047e2c9811f95da047e4f3811f823e14de4f3853795ca14de57385378b2614de12d85378e6e14de39a85378d2e14de4578537824a14de29b860190aa1fe229bc4f30a6f00f429bc85715dd047e249811f8ca6047e57a811f915e047e092811f823e14de3a3853789e614de48287f8823f2b9c08fcaf5023f049408fcaed023f279c08fc55f023f1c0c08fc855023f23cc08fc5a5023f14dc08fca19023d13f617684fd815613f630084fd8d4613f63e384fd83be13f657a84fd84be13f609284fd905613f657684fd86fe13f648484fd82d613f604284fd812213f608084fd8ff213f657784fd882e13f618784fd903213f242bc0d106fd21560b5837e8d2f11c457a4155996a0556659815582aa1a5e34b83d0909f02c43d048399d4e20e64c18ea887df2b9c1f7c84707dd080610088d287b739041edcaed07b7116c2b0401d803a0f6e16483da82a31b8c0a847e390be1f8e55b87e395421f8e53a87e29057032c415cae910570a1c415c20510570104415c0ab10571444415c44b10570b24415c053105700ec415c14d02c90a6614c819a829b0534415c05502911ed62c887b4905329dc57a48239a4a208e2398796903f0a2444448059abe0a220e1c1c315e91f1e2cd8840879f0bec1e7436d86da110a266c51707811126266844880772ba401dc0a3007700ec11445298f8e2bda11bc23715e1069629481a48fbb2b943eec5690cfd157e576855f915e157e53b850689f30dcc27cc16109f307d427c455d8aba157e2af87dd8fce39323edcd5f05111f6657a87d9954a1f66470870e8f7b2bb43dec9ef0f7b22ac3dec7f909e5154e0b0855384be218a166ca770aa5005e22580178156005e1668016884707ec21147b593ea19e23d9c8370f6717343d9ca970b711e461c287908f531874443414b8c3a1ea2050c14b014302840a444b795d612de6d184b7896e21aa386c70d15d91e5e69688848f171074089478591121e163d38785896e3682247c48f15e50d4e570835393a20d4e30b83528f07215c574477d95f21df61bd83c08ef311ac3bcc4710dad0abe1578aea8b67166c2d942b980420ae600e82b880e717a4039477383e238ca3b0c81f15c11d6e3c28af28cbf2bcc32fca0f0cbd1cce575873390be0cc2360c82915d516ae44f85ab911e1e2a1eacd831b31010e36085aa807700ec021c04307a91a1657b868595f21a1623f868588fa03a2171c6eb05c5195e4e884f78b9a195a176cae905db14443cb41c38b4213da0aec15d03871a140e142b9854a0ae615c82ec8e2711c457c44cf907a133e57384cf8f72133e35c84cf8b82122a192c2bd064902fe05f84ce8e2320dc2b3470f82ce1c3e309870f8bba1f72348c4cd0335129e401816686af0d5c348448f891e129e5d184a68e13132434d46e795ee1b9e57c86e788fe1b9e23e80e88dbf29dc39546058b821812368ca97022107c66af81f183e204f2367c73315cd1b1e21e840e8d7b2b9c35ec83502051aee03e86bb80fe1ad63fc86b593ce13ca358c60d0d8d1a8e57486a382f60d2a34cc5830a3d1a5627482108b0714942c141519e2205462bf81508d230ae4192468783f61a1e2c98c86826713cc099c1330995))) (q (q (ReplayFast.packedGroup 6 0xd3e57b834f906e0d3e572834f833e0d3e3a3834f8b1e0d3e2c3834f8d520d3e57a834f94ee0d3e457834f95e20d3e30e834f88260d3e579834f88d60d3e092834f869e207e438881f89f6207e4b4881f8b8e207e50c881f83ce11ba224c689103d0d663e6835988b2249a13fcaf104ff1d2413fc83704ff22d413fc27f06b32bb41accaf706b30bcc1acc4c906b32bbc1accaf106b31d241acc83706b301841acc70106b32b941acc19f06b306c4119427f95d209fe3bf827f8e7e1232119c5290d5106c61ad81b186b206c628881b1836606c60d88233840e08ce3bf823386fe08ce1868233815208ce275823389da08ce2f4823384fe08ce2248232916b20dc45acaed116b2bdc45ac4c9116b06bc45ac2f3116b14a445acae5116b067c354cae50d531cd435447cd90f61f32458c3750d3d0fd61fa81668edf220c3b744db819e136e37384da81ff2bc407fc2c301fd1f366bb87cd9afe1f363e687a690d71054435c2f111f5170e09e886a89e338cc26840ff81fe13c2280c87b0b850cce43d8332817702ec28041c38e22070a454c44111532ba4454c87f115311ec32144d18f7a13423e6cd5f10e90ede57783b79cfe0eda2cbc2fb0b2f10542cb47cb8f9a1f2e3e584fe913f11c457b488593a2221630e8885906e22164428536830f1b940c344f7817613de05c84f68d2b2be434ac69506fd1dce3aa88b48e7311c457c4501817209e2109c31b04271404109c1bd04251c86508872082e727340b9440782d2101e0fa84078dde1ce20f8cc9f03e3048c0f8cd5f03e335a40f8cd7f03e32b9c0f8c1f1080f22cc203c8a3088d020664f80819c56020646a808189a202060aa877280a70814029407f80fe0206040840690e31194438c47110e321c4579488b86f6222e20a88d8910f14f4443c7c9110f14941e4488582a6195a440c68b11030a24440c5f51ac121f6239887d90f621f6239887d9b4221f6573887d8bea21f66bb85c39afe21aa0a8ce9f02a315bc0a8ceb302a315d40a8c73102a1027e574809f813e170a422c441108921ce22a88739d263a6a437caed10df22ac05f486d95d621b6315843483ab0754574483183f220c642c8228901f1144407c9e7101f02ac1df47a99c661ea227bc83709ed0afe31482be8e9f01843a747118e222b9a3cacae10f2b0ee43cacc890f2b327c3cacda10f2b2b943cac4730f2b34443cacae70f2b10a43cac5f51aed170e3ca81428a172bcc285ca0f0a150ed6107868c8583108c160c8750583147c160ce3f05832bb4160c53d058305540df403b95d200ee102803b876a00ee143803b888200ea018cae100630244018c0310583170c16047e79c6a10c23e3caf10f8f0bec3e3c41d02251e3e068868c8233105408c42918a260a423bbc83115d50dde1bb877788b62bb228ac1fb0a2b208c68942d185a2145628a877788961dda3adcd25101d146609e887489a32354268c7c709a31f9c724430f818e0c3a013c0ab004d077602d81dc813b2b8404ec167013b193404ec56b013b0274268c69d09a109563b28255906a095224acaf3092b1ae424aca93092b297c3ad419f8d72067a0fdc1fb092b221424ac519092b1e3c2114079892a01e2435cd5f10d72b9c435c75510d71d4c435c45910d735dc43a486585f62bda431c3b307811a9e34486a78fda1a9e3fb86a792022c1217ec77f0d4d01e617e807980f23aba42ecd110245215668884428d4b0a54352484f8eca213e32083cc8b37166c427c001109f105408c46d18da22bba41ecaef107b2a5c26b474f80be1d3a418c83d066120ae0fc829a880f1854203c83d080d0c5e18b8ae488cf119c32648298c4e1a2a40fc091079920561c58815871a205634688158356205643b8aea889f108c43a4299889e0a620e9c05f03a50ce619c861284732b9c11cc5cd04732a5c11c481185fe2046179881195da20464f380be8247048c408c88510231464408c78f11ad203e201880f9a5a203e28c880f9046203e68988d68fff2b943ffcd110fff11cc48e411f8aa2047a175c5ab05d7189c175c4e905d71a2c17546878d0e2baa3e3ce65101d1dbe73288108acb39942b2455d8ede15723dec76f1c9d1db63b6855c8f531db472747a79b2e1e9a3a9cd9710d516ee2dd8d6c8d2f16ec6b7400b8b76002a094c1291ad9189e0948d6e8b5704a400544338c4e10ca221c627088510ae3138d6a83f707ec215454f83f6153a091c123085508062d5816280e301c457941b38366245a006c00d0401188e1838696811f023c3de44cf80fa133a088c11115cd11be3fc846e8bcf1ffc57541e98c46179a0e7c1e9039d0b161628ae68d631ac4575401380262bc227ec20509f9180617886008d771ea4575441986e2106216cc6bb15d90a4614882d8806b038c01ac301006b06dc01a469595f21a56288869584161a561c683c085730b2415c42c792260b1a348c095109d1a1e576868793de1a1e41a86878d621a1e38687b885172bc4145c2fb0515158e715801087cb34b41f2c13d1109047e274811e85d722242b1411f903e158a037c44b05d5004657280118b760046008806f801601be6af806f9ada01be274806f842201be2ad806f851201be037811f95f2047e57b890e80df1a44037caf100df1bec037cda100df2b9c037caf700df1c5c037caf900df0814037cd1100df) (ReplayFast.packedGroup 6 0x43623c810d8e7e0436576810d95e2043630e810d93a2043627b810d8b9a043657a810d8e92043641b810d80c2043609b810d95e2043630e810d93a204362e6810d8e92043641b810d80c20436473810d885e0436258810d9232043648d810d821a054e2e681538c3a054e3a48153906e054e030815388ca054e579815382ae054e3dc815382d2054e05981538b16054e1bf81538cae054e3b081538152054e0a9830e821b2ba4086c77f021b06cc086c48d021b1a14086c465021b11f4086c10d02f72bcc0bdc20f02f71e040bdc16302f702cc0bdc76102f71c64450413782f604de3bf8137836604de4168137891a04de3428137826e061e34281878efe061e578818795ea061e2328187850a061e102818795e6061e12e8187952e061e14b81878f02061e13481878ec2061e059818782c6061e0c681878382061e25881878fa2061e3e78768826f04dc0c3c465030f2bcc0c3ca97030f1ecc0c3c781030f061c0ddc9af03771fe40ddc24f037714d40b341878962061e0c681878166061e2c581878cae061e3b0818782a620ca0bdcaf102f718740bdc5cd02f720dc0bdc06102f72ba40bdc46502f72bcc0bdc29702f706ec0bdc7b902f7207c0bdc0b302f7162c0bdcb4302f705ec0c3c657030f1d840c3c153030f11f40c341bb95e206ee30e81bb93a206ee57481bb88ca06ee57981bb952e06ee2e681bb8e9206ee41b81bb836606ee24681bb8d0a06ee14281bb840a06ee12e81bb84d206ee3b081bb816606ee0dd827f8c3a09fe2e6827f906e09fe54b827f8e9209fe246827f95d209fe102827f836609fe142827f84ba09fe134827f8ec209fe1ba827f80c209fe17f827f896a09fe13f834f82d6231a13fc5a30ff106ee25881bb8b4606320abca9702af06cc0abc48d02af1a140abc28502af08140abc25d02af04940abc26902af058c0abc0b30ec1009639f802584fe00962c38025804a055e578815795de055e57b815784fe055e09b815784fe055e53b8af4826f2b9409bc749026f2ba409bc77f026f20dc09bc48d026f104c09bcaf3026f2bd409bc781026f067c09bc13702ad066e23581c282af2ba40abc83702af11ac0abc68f02af159c0b3413786e604de57481378efe04de41b813788ae04de048813788d604de23e8137880e00b2086c273021b0dfc086c5ef021b22c425a40258e7e009201bca8d006f0fbc01bc5fd006f04dc01bc7ef006f22640b3402d95ea00b641b802d8d1e00b60e1802d8c2600b6455802d8c9e148a012caf7004b1634012c025005b09fc016caf7005b2bc4016c61d005b1d24016c061005b11f4016c47f005b00b401bc451006f27bc01bc9a1006f07cc01bc0ab02ad00b6016803795de00de57b803795e200de13f8037869e00de3d68037840e00de6af80378aa200de57a80378fe600de5798037869200de288803786e600de1e08037876600de77d80379ea200de7498037862600de73f80379d7600de71580379e1600de57280379a2200de0cf8037833200de7938037825200de08680378f7e00de01b819b914a066e46e819b91da066e455819b8dd206ea086c511021b0dcc086c207021b0f04086c3b3021b2bc4086c789021b1e1c086c7f9021b1fcc086c77f021b1874086caf5021b1d24086c837021b07cc086c4bb021b1a14086c10d033706f40cdc8ab03371ee40cdc16903370dfc0cdc36103370e84295410d95e60436235810d821a066e3a3889682af03a431e40378efe00de10380378a2200de57a8037906e00de01b8157815e055e2e3815791820f3201bc46b006f21c401bc181103d00b613f802d94ee2bd2012caf7004b1634012c34f004b1444012caef004b0dcc012c27f004b2bdc012caf1004b0184012c7ad004b081c012c77f004b0f04012c4eb004b167c012c451004b27bc012c80f004b1a94012c037004b02ac012c295004b04d4012c6d5004b0594012c19b004b0f74012c39d004b0e64012c02d004b00940abc1570c8b0e6c18e459f84fe167e45a859f95e2167e57b859f8f5a167e3c4859f8f0e167e3fc859f88d6167e3f9859f95e6167e322859f8c3a167e255859f8962167e3df859f9e4e167e374859f95de167e57b859f95e2167e13f859f8f5a167e103859f9abe167e2a8859f95ea167e3f9859f95e6167e1a4859f8a22167e1b9859f8782167e1d9859f9df6167e7a8859f8efe167e1a7859f9d26167e189859f9cfe167e75d859f9c56167e785859f906e167e572859f9a22167e0cf859f8332167e086859f8252167e46e859f91da167e45581ba8b1b20dc2c6c7f30b1b2bcc2c641bb9cae06ee71f81bb8f7206ee0dd859f8b16167e2cf8d688c8b225c322c181103d0436235810d8a22043657a810d918204361e6810d8b8e0436322810d82ce0436438810d821a19fa460c689118317a405547ad8a221eb657787ad86e61eb63a487ad906e1eb624687ad83661eb610287ad8fe61eb61e087ad88fa1eb623f87ad81d21eb641b87ad95ca1cd623f873595de1cd6579873586e61cd60308735833e1cd6126873581221cd61b0873584e61cd61bf8735896a1cd639a87ac916b09fc45aca7715e9215e2c98856869f2bdc1a7c34f116b231445acaf3116b258c45acaf5116b09fc45ac8af116b22d4460caf5118329dc13f48b58e8e13fa40fc207103f1dfc1a5434f84fe)) (q (ReplayFast.packedGroup 6 0x3c671584f081672be4002c0b3000b04dc002c00501e32bdc078c20901e311f4078c4e701e30814078c20701e32b84078c7c701e32b94078c8350d61033677d80cd9d26033618988bc81672bdc059c13701672b84059c0b3019b2bc4066c0cd01e30c14078c53901e3139c078c47d0f15033600280cd8b222bb2059c00501672ba4059caf7016724dc059c0b3019b1324066c2f3019b14a4066cae5019b20d4066c6b90d5102ce00280b38b222bb2023c5df008f0a5c0b14005826e0016002804795c2011e105804795ee011e2c9837e800b2b84002c137000b0014023caf1008f0334023caf7008f011c145400595ee001600280b3991202ce2a780b3993e02ce57080b390ba02ce31380b38e2e02ce2d580b389d202ce09b80b38f0a02ce11080b395d202ce22c80b39aea02ce1dc80b39e4e02ce22d80b38b2602ce23c80b3885e02ce20980b3838a02ce73f80b39a2202ce77d80b39d7602ce6af80b3885602ce21980b3888602ce45980b38aba02ce18180b3816603c66d080f18a3e03c671a80f189a203c607881a388e22bda078caf501e33c2c078c34901e33d44078c3b701e3220c078ce2b086102ce57b80b3841e0dfa002c00501672bb4059cae90167227c11e40059c5600167498005800a02ce57780b3862602ce73f80b3991202ce2a780b3993e02ce57080b390ba02ce31380b38e2e02ce2d580b389d202ce09b80b38f0a02ce11080b38eda02ce18180b38ada02ce57480b3913e02ce57b80b3921e02ce75d80b39aea02ce1dc80b39a2202ce21580b39afe02ce22c80b39e4e02ce6af80b3888602ce45980b389e202ce74f80b39d6602ce39880b3848202ce7a880b388261882002cae1000b2b94002caed000b2ba4002caf7000b04dc002c207000b243c002c89f000b2bd4002c489000b1e34002c6dd000b2a5c002c6b9000b20d4002c45d000b068c002c6bd000b0c24002c7f9000b058c002c7e5000b02cc002c581000b1244002c5af000b1684002ca5d000b297c002c895000b2294002c33f000b03c4002cab7000b18ec002c339000b25fc002427f8b121782119c5d7046716f40f341f386e607ce15286d8826f2b8409bc061026f04dc0f9caf103e72bdc0f9c59d03e72bc40f9caf703e70bec0f9c41d03e70b4c0f9c0d306fd06ee2e287a4826f2b8409bcaf7026f164c09bc1bb026f07cc09bc479026f2bb409bc297026f0dfc09bc16b026d031e1bf80c788fe031e0638233811a241a0f9caf703e711c457a41c1915e20420ddcaef03772bdc0ddcae10179069e04281a7889a231a05ec593034d02e605e80b9817219fa003c82f000f2144003c7df000d044e432811283671fc40d9c6b3079906c601281b188e22bda0cdc025033711c457b418795d2061a0c6c5211d0d009657c802595ee0096012818d801e063623e85a8830f0a54454417b9aee14020abc61307e9054e5798153952e054e44886c8826f163c47e40258c3a009657c8025826e00960a9802595de00962e6802593a2009627b8025804a055e0e081579236055e2ea81578f8a055e57981578f66055e54b8842804b1874012c153004b2bbc012c9d1004b13dc012c5cd004b04dc012caf9004b00940abcaf502af1d240abc83702af055c0bdc7c502f72bcc0bdc29702f72b940bdcaef02f72a5c0bdc77f02f71ae40bdc5f102f723940bdc9b5049d055e576847882a700940a9caf902a72bdc0a9c2fb02a710540a9c37b02a710bc0a9c47d09e904de39f813795d204de30e8137804a04de41b813780c204de09b81538166054e0a981578b16055e14a815782ae05ee57c817b95ee05ee17d817b856205ee23e817b88f6146a0abcaef02af17340abc8450ec1054e576815382a6055e012815795d2055e09b815795da055e1788157906e055e3a4815795f2055e059815780c2055e21e815795ee055e17a81578d3e055e26481578362128a0a9caef08f104de574813795f204de012813795ea04de3a48137906e04de09b815382a6055e4da815795ee055e3e2815795e6055e0bd8157804a055e57b815795d2055e007815782ae061e57b81878e92061e41b81878366061e3dc859a82af055c0c3c7b90b3505ee577817b8b9a05ee54b817b852e05ee3dc817b891a05ee0d9817b850a05ee102817b8d0a05ee12e817b84d21b420abc02502af2be40abc51102af1f140abc74902af20dc0abc48d02af08140abc68502af1df40abcae502af2bcc0abcaf702af0b1439a4153826e054e574815395f2054e30e8153804a054e3a48153906e054e0308153905a054e0f981538f72054e14281538002054e2c888a8826f2ba409bcaf9026f009409bc749026f20dc09bc061026f2bb409bc2f1026f04dc0a9caf302a72bdc0a9c4c902a72b940a9c47902a71ae40a9caef02a71c040a9c1b1046504de3e28af8804b009457c410d88a204364f78642804b2bc4012c025021b2bdc086c479021b2bb4086c10d026f04dc0a9c8ef02a723ac0a9c61d02a727440a9c4f702a711940a9c19b15e504de578813795ee04de012813788f204de5768137821a04de4f7813788a204de30e813795ea04de3a48137906e04de030813795d204de43f81378d4a04de14a8137910a04de3218137816604de232813795e604de14b81378f7204de09b81538e7e118209bc47d01d1043657b810d804a) (ReplayFast.packedGroup 6 0x11e579804781e6011e57c80478052011e57b8047807a011e5768047808e046e578811b8cca046e06b811b81a60dfa023c78d008f216c023c77f008f20d4023c48d008f1bcc02340f3805203ce57c80f395ee03ce079811b82fe046e014811b81e6046e3cd811b95da046e055811b852a046e57c811b8a22046e57b811b921e046e578811b8b26046e572811b81ca046e579811b8d72046e57a811b906a046e54b811b8912046e08d818790fe061e12f8187830e066e103819b8f0e066e3c4819b8f72066e114819b8dba066e3fc819b8b62066e135819b86fe066e0c9819b88921f820c3caf9030f00a40c3caf7030f164c0c3c11b030f21fc0c3c25f030f2b940c3c0e5030f03cc0c3caf3030f20d40c3c417030f02440c3c7e106fd05fe42b8aee82372bdc08dcaf9023700a408dc90f02372bc408dcae502372bd408dc0e502372bcc08dc489023703cc08dc6b9023720d408dc77f02370c2408dc10302371edc08dc5b1091903ce57b80f395f203ce01480f3921e03ce57880f395ca03ce2fa8ae881cb2be4072c46515ed038628c851e8167066c05940ad95e602b654b80ad8fae02b62d085a6805300a4056caf1015b1104056caf7015b2be4056c385015b0a4c056c0e5015b03841bf4029805202b657b80ad95ea02b62388af8805300a457c403782aa10a2014c029006f2bb401bcae1006f2b9401bc413006f2bcc01bc17f006f2b8401bc61d006f00a401bcaed006f2b9401bc413006f046c01bc1b1006f2ad401bcab7006f2bcc01bc125006f1ae401bc5f5006f2ba401bc0ab006f144401bc6fb006f29dc01bc837006f00dc056c5c7015b1704056c1db015b1fe4056c163015b1694056c0b1015b1b0c056c75d015b293c056c1fd015b22ac056c2e3015b12e4056c3ed015b0b9c056c1f9044900de57b803795c200de57280378bea00de014803795da00de2098037823600de55a8037956e00de5798037824a00de35c80378df600de53b80378c3a00de41b8037830e00de4658037935e00de4cc80378ff200de2f380378f7200de0f38037818200de14f803790be00de3a2803788d600de238803781e600de0568037806e06e61b181b9883e06e65568476830f00a40c3caed030f2b940c3caf7030f2b840c3c5f5030f2ba40c3c413030f2bcc0c3c1cb030f39fc0c3c373030f046c0c3c1b1030f2ad40c3cab7030f3c9c0c3c349030f1ae40c3c0ab030f14440c3c6fb030f29dc0c3c837030f1a1c0c3c1fd030f04240c3c3e3030f0f7c0c3c295030f061c0dcc20703731e240dcc3c3037317a40dcc6af037309bc0dcc5a503730f340dcc89707d9061e2fa818790fe061e64381878a9e061e57b818795c2061e57481879abe061e09481878626061e7158187956a061e55b818795da061e209818795e6061e35c81879df6061e7a881879c7e061e30e8187906e061e6d081879d26061e1988187849a061e24581878e8a061e42981878e72061e34a8187951a061e235818788fa061e78581878562061e2fd8187912e061e75d81878ffe06e20bfcaef02ff17340e5411b95e6046e2fa811b95d2046e288811b8df6046e375811b94ee046e30e811b906e046e157811b9002046e41f811b83fe046e284811b8002046e465811b9156046e507811b8e8a046e429811b90c2046e0ef811b82fe046e173811b830e046e2f6811a83b72bb40edcae103b7171c0edc5c103b7058c0edc7f903b722ac0edc4f303b709440edc9a103b7264c0edc5ff0ab1072e57081cb906e072e4e881cb852e0676162819d80fe1ee20afc16302bf16c437a413585a6111a08dcaf302371ae408dc1e1023712ec08dc11b026b278c09ac495026b15dc09ac15f0b6d02d629e80b58042015e3e4816c80532b84014c61d0053321c014c54f005316ac014c83700533684014caf700531324014caf900533d44014cae500531bac014c5f5005300f4014cae9005335dc014caef005339fc014c51100530dcc014cd5f005304a4014c4e9005338ac014c19f00530844014c02900af2adc02bc46500af3c9c02bcaf300af344402bc7ff00af19dc02bc82900af35a402bc88900af35fc02bc76d00af0c0c02bc057016b13f405ac3c3016b11f405ac46b016b02d409ac69b026b075c09ac1db05e902d657980b595c202d60ce80b5824e02d624e80b58ebe02d632680b58bda17e202bcda100af153c02bc5f500af20a402bc88900af2ba402bc1cb00af1c2c02bc05f00af112c02bc2d100af3aec02bc6a500af033402bc4f100af21f402bc75500af02d4223402985e600a657c802986e600a657480298a2200a62648029855e00a64138029878200a609a8029815600a6014805780ae07ca014cae900531444014c3730053017c014c44b00530104014c6e1005304d4014c6a500530cb4014c39900530e74014c3c7005300a42a442f584ca06aa035c06b0489072e43f81ca85170e0c145c83905150b4e65a82d38d3a32ca0a8c55d02a303c40a8c30302a10ac605582b1888211d2145c7670ed5028e051828b87c61b62084caed02130d9408441fd854607f612881fd88a207f20fbc3750645071646a81c59afe071649387c2834738d40d1ce4903ed00866c680218d22362a00fc021003f007c1e44137812604de04a8376803702bc00dc0b106ed006600c801b80360f22002c00515f1))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4016c77f005b00a4016c0c7005b2bdc016caf9005b1194016caf3005b2b84016c4dd005b0164016c85b005b2bdc016caf9005b2bd4016c465005b2bcc016c0b3005b2b84016c62b005b0334016caed005b27bc016c5d1005b11ac016cae5005b044c016caef005b0dcc016c067005b1ae4016c5a1005b03cc016c0f9005b00a4016c77f005b2bdc016c465005b2bcc016c47d005b2bd4016c46b005b07d4016c169005b29dc01640f990c603e628b80f98d9a0c6a079caf301e72bd4079c5a101e727bc079c3d301e71ae4079c83501e71dfc079c49d01e71b24079ca5f01e72974079c65101e70fcc079c70701e71f94079c33901e718ec079c0f901e719540b940c788ca031e57980c788fa031e23f80c6819b2b94066c059019b2bdc066caf9019b00a4066c1af019b1194066caf3019b1c24066c46b019b2bd4066c113019b2bbc066cae1019b1ae4066c835019b1dfc066c4dd019b046c066c0cd01e70ecc079c79f0a39033601480cd95ee033657a80cd8d9a033637380cd95de03361b980cd8efe033623280cd95e6033623e80cd88fe033623580cd823603362d080cd8426033628b80cd90c6033610780cd80ba03361ba82b680b32bdc02ccaf900b3119402ccaf300b32b9402cc6b900b320d402cc77f00b311f402cc47f00b300a402cc0c700b32b9402ccaf700b32be402cc46500b32bd402cc46b00b3044c02ccaef00b30dcc02cc46b00b32bd402ccaf700b32be402cc46500b32b9402cc11300b32bbc02cc02900b306bc02ccaf300b320d402cc6b900b3029c02ccaed00b338ac02ccc8700b32b8402ccd1100b33c9c02cc47d00b311fc02cc0e900b30a3402ccc9f00b3019c02cc77f00b3116402ccf5100b3165c02ccebb00b303cc02cc8a100b3033402cc51100b30c3402cc0bd00b302ac02cc86300b3093402cc4eb00b31c4402cc3f300b3024402cc5c100b31eec02cc7c100b3242402cc7f900b30c6c02cc16900b30c0402cc059021b2134086c319021b1684086c163021b0434091c43b02470194091c86f02470e6c2f740cd95ee033657c80cd88ca033657980cd95c2033626e80cd993e033620180cd8b56033668880cd8246033631380cd89d2033657b80cd8052033623580cd95ea033657c80cd88ca033657980cd95ca033641a80cd8d72033605380cd95da033671580cd8e2e03362ad80cd9aea033608980cd95de03362cb80cd9d76033642c80cd9ea2033622c80cd8efe033679380cd95c2033664380cd81e6033673f80cd9c7e03360a880cd951a033654980cd90c603360aa80cd8036033634780cd8ac2033653980cd94da033618180cd867a03360668157885607120aac77f02ab145c0aac5d902ab2bdc0aacaf902ab11940aacaf302ab159c0b3415188d6054657a815195ee054657c815188ca0546572815195c205460148151906a054657981518d720546053815195da05463bf8151835e0546059815182360546259815194be054652e815182a2055657b815595f20556232815595c205560148155906a055657981558d720556053815595da05563bf815593da05564f181558c760fba0a8c15502a31a3c0a8c12f02a305442f7415595ee055657c815588ca055657981558efe055630983ee818f164c063c4f9018f07d4063caef018f2a5c063415185fe0a8a08dcaf30237127408dc1270237293c0ab411395c2044e30e811395e6044e35c8113906a044e54b81138822044e4e881138b9a044e2bc88e481e70c4c079c40301e716ac079c12301e7189c079c4e901e738fc079caed01e72bd4079caf301e70d24079cefb01e73c2c079ce9301e70814079c7db01e71e14079cd7501e7357c079c2c501e7156c079c76d01e71f0c079cd6901e739fc079c30301e735fc079c15101e70334079c8b301e72354079c15510a9029e23e80a788fe029e07480a7851a029e23280a795e6029e0d780a78e12029e0e980a7814e03ce02e80f386ea0ada072caed01cb130c072cbbf04a102f62638290808f1bcc37a4005804a0012014c029008f227c57c402995f200a6014804795ee011e02380bd95de02f61b980bd885a02f607980bd95ee02f657c80bd808e02f657780bd805202f607280bd840e02f2079caf101e7003c079c47d0225039607980e595ca039641a86b0808f2be4023c029008f2bdc023c187008f2b94023c0e5008f2bd4023caf7008f00f4023caed008f011c08dcaf30237046c0cdc0f303371ae40cdc029033720d40cdcaf9033718ac0cdc489033727bc0cdc19b03631e1c0d8c78903631ee40d8c7f9036316c40d8c1690363064c0d8c17f036310bc12f419b95ca066e079819b906a1ac20c3caf1030f19940c3c0d7030f034c1bf417f840e05fe579817f952e05fe57c817f8a2205fe57b817f88d605fe135817f86fe05fe054817f8bd205fe344817f879a05fe048817f8b9605fe1b0817f82ce05fe069817f8e4605fe49d817f925e12c208dcaf9023700a408dcaf70237046c0bfcae902ff17d4572411b95e2046e332811b81ae046e069837e8117164c045caef01170dcc045c4c901170bcc045c05f0117112c045c5390117128c045c47d011702f4045c37f011712b4045c4a501171b94045c4e501171384045c08b0237029c08dc21502370be408dc3e102370f74141404795ca011e57a804781ca) (q (ReplayFast.packedGroup 6 0x31e10380c784ae031e3b280c795ca031e35c80c680970314025417f8d4e05fe4818688800b2be4002c00502ff2bcc0bfc46515ed05d6084818282e704240f541379d3604de09b821a82673bfc099415f9c561db20abc22b0afd05561158f1282a31b8c2bf41338dc63c4a097cea11d69048e74f857082373a7c75a400b80161552089c5ab09d1043e7a88426821b3d440ba41099ea20bba018c46b10e100be017803081f3062440a405181260142038c4a900e103ce0d98ae680a7014c57440cd8f622baa006c0df0019023e041808e816b020c26740478c32011a059c48d15d502a62898298814f0bf4575408b83f610aa042c527191101fe30a815e800b001457b4067860615ba002c00515f1016635a8aec800b243c0024051815e0c2a027c62b009f033c3c9403d8dba174a002caf7000b2be4002c005007b227c57a4005809e00165728005800a00f601e805181162be2027c04f00a306bc028caf100a317d4572404f800a013e572804f807a013e577804f95f2013e42b8ae8800b2b94002caf9000b11c4002c005009f2bb4027caf1009f00a4027c8af009f279c027c04f00a31e1c028c78900a31fe4028ca7709e5013e002804f95da013e578804f8052013e457804f93ce013e028804f8b26013e576804f95e2013e57c804f80b2013e578804f95f2013e576804f8b26013e35c804f852a013e027806795f2215a027caef009f2a5c027405995d201663c680598ff201660b5837e80a329dc279404f9196013e41a804f88d6013e1bf804f82d6013e3fc804f8b62013e257804f8d96013e0c0804f88fa013e1bf804f8b32013e052804f811a013e111804f89c614ca025c0dd092d012671f804995da012664f8049816a0b0201dcae10077274429b402995ee00a6014803b88e22be2016c2d303e100a6014802d95ee00b657c802d88fe00b623e802d807600b606a802d8cca00b6014802d95ee00b657c802d88fa00b623f802d807600b606a802d805a01265748049840a01265728049850a01260d7804984ba0126288804988ca0126579804995ea012623580498092012e014804b8076012e57b804b95f2012e016804b95d2012e042804b86fe164a024caef00932a5c024c03d00931224024c41100932bb4024c04b009318ac024c049009f05ac027c265009f02a4027c181009f17a4027c74d009f1fe4027c04f00a305ac028c5b100a31904028c76500a30244028c08d00a3213c028c7b900a315f4344404f871a0d82025c02900972bdc025caf9009711f4025c47f00970354025cae900970814025cae500971194025c03d00972bb4025caf300971224025c285009706bc025c25d00971904025c76500971444025c5930097031c025c0ab00971e0c025c25f00971e1c025c7890097204c025c81700971ee4025c66700971fe4025c193009711440bf404995ee01261bf859280772be401dc02d00772ba401dc511007700a401dc20500772bdc01dcaf50077119401dcaf3007711ac01dcae1007720dc01dcae500771ae401dc03b00932bdc024caf900931194024caf300932b94024c6b900932b84024c83700932bd4024c059009300a4024c6e700930124025caf700972be4025c46500972bcc025cae5009711ac025c02900972bd4025c0b3009700b4025cae900970814025c51100970dcc025c86300970c34025cae100971ae4025c83700970a14025c04b009f2bb4027c9ef009f013c028c16b00a30994028c0a900a30d84028c18100a317a4028c09100a30e94028c3a100a31d34028c1b300a3121c028c24d00a30f34028c36500a31a0c028c81300a31fb4028c7f700a30a8c028c10900a304cc028c12f00a30ff4028ca7300a32c14028c16700a3297c19d404f95f2013e016804f95d2013e014804f840a013e57b804f861a013e0d7804f850a013e12e804f89da013e275804f88fe013e1bf804f84e6013e027805186e6014657480518a2201461028051835e014605e8051815601463c180518bd20146152805180c6014636a8051887601461cd805080b32bbc02cca9700b3122402cc9d100b3173402cc07f00b31ee402cc1bb00b3168c0b1403b95e200ee1c2803b8076016643180598c1e016602c80678052019e57b806788fe019e23e806795e2019e393810e80b32bbc02cc41100b3173402cc67d00b30f3402cc7a100b302ac2f44051897a128a025caf700971194025caf3009700a4025cae900970814025c51100970dcc025c86300971ae4025c83700970a14025c1af009711f4025c47f009711ac025c2f300971c24025c0a300971274025ca5100970ae4025c78300970594025c00300970144025c5a100970584025c5c7009702a4243404995ee012657c804988ca0126579804995ca01260148049835e012657a804981660126016804995d2012610280498a2201261b98049861a0126276804989d6012635c804995c2012641b8049850a012623e804988fe0126053804981d2012646d8049817a012605580498bd20126031804984e2012613b80498096012616d804990f201262288049887601261cd80499606012625e80498946012617f804986020126139804985460126483804986d201261d280498756012618e804984960122016c029005b2be4016c84b005b2bdc016caf9005b2b94016c465005b2bcc016c6b9005b) (ReplayFast.packedGroup 6 0x136127804d809a0aee15d83c38c1a19da117cae7045f2bbc117ca97045f2b94117cae1045f211c117c5cd045f07b4117cae9045f0814117c511045f35dc117ce93045f2bdc117c0ab045f0a1c117c783045f08a4117c0f3045f0de4117c465045f39f4117cc87045f153c117cd5f045f04a4117c1c5045f0a24117cae7045f2b84117c847045f2bbc117c2c5045f0c3c117caed045f1bec117c7b9045f368c117c331045f0fe4117c5cd045f2a5c117c0f3045f05b4117ce3f045f0c2c117c349045f182c117caf7045f3bec117ce2b045f0894117c639045f085c117c215045f1d4c117c64b045f086c117ce9b045f08fc117c151045f043c117c1eb045f0424117c343045f1fec117c52f1e1506fe57b81bf801e046203ac13d037d01b621081a280d32bdc034c46500d311c4034c47f00d311f4034c51100d30bec034c90d00d31e44034c4f500d30464034c06d00d301d4034c069045f106c1174277874609da1cfc1cf02e715d40b9c73102e50db642e869682e71fec0b9c15102e507b657881ed95ee07b617d81ed88fa07b623f81ec801327a400441e78c3a079e2e081e79242079a182c30515dd027604a809d88c60272178caf105e30e1417840db88c6202a062cc87018b0714062cd77018b182c062c75306d902ee05d80c58986031606280da854f0a9c2f0425395de094e54b8253900609f206fcaeb01bf083c06fc0df04a50d4e576835393ce157a0eec28703b90d3e30d82e6842338fc108c33b042338ac32541858b42010a09ac185026b084409a42f985f204f2158cae905630814158c37305631444158417f812e05fa0c6c7e703190d36570834d8c220fea19cc339069b1e8c19e41bf9d2606fe34981bf869a06fe75381bf9d5206fe1f581bf8a7e06fe4c381bf8b0606fa029cae900a702ac029c51100a500de5768037990e00de0d18037806e086a15dcae10577274415dc61705770aec1a941a39c7e068a0f2cae103cb27440f2c1e5073d0bc657882f185e21b1a0cbc583032d04b609682ce80f31fec03cc58500f3043c03cc18300f3042403cc34300f30d3c03ccf1b00f3192403cc0790c8d05d600f817580361a62086c343021b04340ba4173868605ce086817286c31cc41b0c36103d50ede57083b7908e19f21d0caf107431fec1d0c4051df50dc6189833886d31cc41b4c24106d315ec1b4c10f06d30d840f542c185822b821b1c2f106c70e1c1b1c43d06c70794207427795de09de0b38277912a09da1b0c7fb06c30d0c084434f9e4224d2086cf1f02190d0e78f8934867f38d43de410f9e4e043a091c91f02450cf62b2812286070c0c091433b8aca15b219cc5650add0c7643d843e81ff03fc57042b185622ba2151c2a315e90aa63bf82a884cb0c7457841b1897e099200ac1b115f1003600a800c82bf08840af433191120cc608f815e865b2b94196c6eb065b2754196c9cd065b2c14196c2dd065b297418b431d8e060c764f3831d8ff212aa18dc9110c510b9e1738ae086332bbc18cca970d8908ae1158aee861f2bbc187ca97061f2464204427795de09de4e882778ce209de13b86be85eb211c17ac9d105e90c2e57a830b95f20c2e2388af6809335dc024cae90093321c024c13d00910c261038416860b224441e4073906201ca03fc7f900fd0836577820d8b9a083641b820d862e083633f820d8686083652e820d86ea083610682ee85fb1bbc34642f99c7e0be621482f9910e06fa17acaef05eb173417ac1c705eb0ef413e41f795c207de57281f7908e07de35c81f7880207de0d281f7866e07de1ae81f78ee207de41d81f7868607da009caf1002703ac00942ef8be6135a09ac1350a3d0b9e2b4860285c71d7c171c76308cd0b6e2e6837c85a71f243aa41cf9d26073e189863881531314054402d993e00b66bb802d990e00b6211802d9abe00b643a802d95d200b6570802d805a073a160c5cd0ec1084664f8211827a0842045c08b1afd09e62e082788573211c15cc6b90f490ac622582b18f060f1a154caa505531b34154c8590e1d0a8e53b82a388d6200a14ccd5f0511063e749818f8626063a14ac4eb052b14141e0429395d60a4e42c86ba8523150432d42838626203213bc65915dd09c657a8271949e13ba0f7c29703dd072672081c994ee0722132c3f710050946575825181d20b3a126c2a911a1006674d80198032086a0eec0e303b905660948112827f015409fc159027d092e073888a842b349410a41c98406072614581c8845720740b342259c7e08965768225911208963e1822581e2089646a82258eaa0896010816c844727cc004421595ca0856688821588e6113a0d1c1a31d0d066e53b819b8d9a0b2a0cbce93032f38fc0cbcaed032f15140cbc19b032d084e3ee81628423228c0c241fd993e077e30781df90be077a0f0c3710b2d077e2ed81df8cf61ed20aacf0102a9036e06d8278837f38ac0df41db82a2076e2c281db86923c320eccaf103b30bec20541d38d9a074e53b81d38b22074e43382ca8397161c16541c58a9e14520ddc6fb0c4506e634b868a81c3160c07041879222061a0d9caf7036712940ec4187954a061a0d8c4ed0781066e1f883d0832720a41f24187915e061e4f38502818f2bdc063c0c7030f119457940c795ee031e00280c795d6031e06580c7851a031e31a80c7835e))) (q (q (ReplayFast.packedGroup 6 0x2bbc032c239009b2bac026c1af009b2ba4026c315009b0a14026c0e3009b037c46340158c720da2001caf70007000c00ac46515e5000e64380038a9e000e6af80038252000e0e280038512000e0ac800395ce000e001801588b2005600a804d9aea0136305804d924e0136110804d95ca0136570804d84720136577804d8626013673f804d861601361a4804d83da01362fa804d9d26013657b804d88ca013677d804d83c2013675d804d8e260136785804d842a0136715804d916601363b6804d89e201361fc804d839e0da200ac003002b2b9400acae1002b08e400acaef002b0dcc00acae7002b1ae400ac1ed002b17d400ac847002b2bdc00ac511002b081400ac863002b1c1c00ac091002b171c00ac5c1002b013400ac79f002b0054032c4eb00cb11f4032c47f00cb112c032c0a900cb02ac032c28700cb1b84032c6ef00cb03a4032c55300cb0f74032c39900cb0e74032c68d00cb0974032c05b00cb0524032c06504850136185804d88d60136366804d95ee0136570804d95da013653b804d83760136455804d8d5e01363e5804d839600c2001caf7000702d4001cc870007153c001cd5f000704a4001c1c500070a24001c04d00073684001c8890007047c001cae500072bac001cae100072b9c001c1ed00072ba4001c84700073a4c001caf700070c2c001c349000703cc001c37300070c4c001c53100073bec001c0690007000c035c20700d70824035c2c500d739fc035c01700d70b44035c86b00d73c2c035cebb00d70314035c55d00d70fe4035c57500d715ec035c10f00d707ac035c10900d70d0c035c7fb00d71cc4035c0f10c71000e574800383da000e5728003809a000e575800381e6000e1b980038a22000e03480038146000e57b800395c2000e57380038d72000e1858003861a000e431800388d6000e276800389d6000e05480038156000e370800387ba000e1cc8003873a000e08c80038b8e000e03580038b42000e001813983e604e61218139846208ea035caf700d70bcc035cae900d717dc035c24300d70c9c035c28100d50466574811995ce04665708119908e046657b8119879a046612181198502046611a8228816b1194579406b80d608a2034c04d00d33684034cc8700d3153c034cd5f00d304a4034c1c500d30a24034c33100d33a4c034c1ed00d32b94034caeb00d303cc034c31300d32b84034cae700d3211c034c069016b081c05ac2c5016b39fc05ac3f9016b2bdc05acae9016b14c405acefb016b082405ac20b016b09cc05ac30b016b049405acaed016b1bec05ac889016b38fc05ac61d016b200405acab5016b2adc05ac759016b214c05ac0b50233170408cc1630233000408cc11902733aec09cc57502730d2409cc47102733c2c09cc57b0273031409cc10f027303c409cc1eb0273073c09cc10902731cc409cc7fb068502d657080b595ce02d642380b5858a02d673f80b595ee02d60f680b581e602d629880b59df602d635c80b5861602d61a480b5891602d60c880b59c5602d609c80b58e7202d623e80b58f8602d62fd80b59e1602d608c80b591aa02d675d839e80d32b84034cae500d307b4034caed00d31bec034c30b00d30134034cda100d3321c034c54f00d3357c034c12900d30714034c28900d30cc4034caf700d32b9c034cae900d31444034caeb00d303cc034c53100d33bec034c31300d30dcc034c12500d30d24034c88900d335dc034c60b00d33a4c034c6af00d30c34034c86300d33c2c034c0b500d3058c034c29700d338ac034ce7f00d301a4112c3f9044b3aec112c575044b15ec112c10f044b07ac112c109044b0d0c112c7fb044b1cc4112c639033b03c40cec2d3044903ce57380f395c203ce42380f395de03ce18780f393a203ce2e6819c809b2bdc026c277009b2ba4026c205009b1444026cae7009b2b84026cae5009b211c026caf7009b0c2c026c04d01e70dcc079c7f301e703cc152c2f3054b02ac152c287054b0ac4152c6e1054b08a4152c035054b0a9415dc09105771bbc1bf42a580060a9610282a595ce0a9628882a586e60a9643182a588d60a9635c82a5879a0a9634482a58fa60a9609382a5857a0a962d682a587321e7a13bc46515e503ce18580f395d203ce02680f386e603ce23580f3840a03ce28880f395ca03ce57380f395ee03ce57080f395da03ce53b80f3815603ce14380f38f0603ce11480f384de03ce0798277812209de2e382778dde09de463827788fa09de23f8277836e09de01a827784a209de15282778dd609de1b282778b6600c2079c28701e70c2c079caed01e729dc079c20501e72b9c079c86301e71ae4079cae101e7211c079caf701e7122c079c3cd01e703cc13bc7f504ef1abc13bc47d04ef11fc13bc68104ef03a413bc7410e3908be570822f8df608be102822f95ce08be1b9822f861608be57b822f908e08be162822f852e08be3dc822f8f3e08be23e822f88fe08be1d8822f85fa0942026cae5009b2b9c026c6b9009b2ba4026c205009b1444026cae1009b211c026c1ed009b2bbc026c30f009b1734026ca97009b0f34026c22f009b02ac026c287009b08a4026c0f3009b1fd4026caef009b1444026c1ed009b2b84026c04d04ef246c13bc3bb04ef183413bc3c104ef1b8413bc67704ed0136570804d95de01364e8804d86fa) (ReplayFast.packedGroup 6 0x276135809d801a02761d7809d87520276392809d86521cea04bcaf3012f2b8404bcae5012f08e404bcae9012f00ec04bc013012f08bc576404d95ce0136579804d952e0136026809795c2025e00980978b9a025e01d809795ee025e5728097908e025e0cf80978472025e20b8097879a025e5748097840e025e1438097904a025e1168097812e0276573809d80260276579809d95ca027600f809d95c202762e6809d84720276574809d908e027657b809d86160276143809d882e027614b809d8f720276167809d81be0276071837e812f2bb404bc0ab012f112c04bc511012f04fc04bc01d012f1ff4114404d809a025e57080978026025e308809793a2025e57380978b9a025e57b80978616025e04b809d835e02760c4809d95ca02761c3809d8e2a02760cf809d8cc60276330809d84da0276135864c812f2b9c04bcaf3012f2b8404bc003012f004c04bc911012f2bdc04bc9d1012f0f3c04bc611012f27ac04bc5cd012f00ec04bcae5012f211c04bc603012f08e404bc417012f025c04ec375013b2ba404ec24b013b0a1c04ec367013b206404ec12d013b037c04ec6ff06fd025e009809795c2025e00180979222025e57b809793a2025e1e78097809a025e57380978b9a025e423809795e6025e35780978c22025e1db80978616025e1c380978b42025e54b8097833e025e5768097915e025e235809784d6025e2fb8097869a025e2f7810a809b119457b401395f2004e01d801395ee004e578801385f6004e009804d88160136076837e80772be401dc03b009b2bdc026caef009b2b84026cae5009b212c026c413009b2bcc026c239009b03cc026403b95ee00ee570803b95de00ee572803b813a00ee57b803b81b600ee073803b95e200ee573803b95de00ee01d8097812e045e54b811788ca2bca04ecae9013b08e404ec46515e5025e001809795de025e073809795e2025e488809795c2025e4e8809795ce025e5728097908e025e2e6809795ee025e185809789a6025e1c0809784fa025e4b8809792da025e3598097879a025e3f4809788d6025e238809788ca025e0568097822e025e579809794ba025e52f82ac80770a1c01dcae10077274401dcae50077211c01dcaf70077173401dc0950077024c01dc097007715ac01dc09d0077030401dc34d007700ec098c0cf02632094098c2a10263050c098c189026306dc098c0a502631004098c16102631ab445f40db95ee036e06d813188ca2bca06dcae101b72b9c06dcaef01b7173406dcae501b7211c06dc0e701b72bc406dc9d101b70c2c06dcaed01b729dc06dc00301b722bc06dc9e701b7036c098c91102632bdc098ca9702630cac098c22b02630e04098c6c30061039e57080e795ca039e57b80e795de039e0ce80e78006039e57780e781ce04c657b813185f604c60dd8131888a04c618d813183ca04c609881cb88ca2bca0cecae9033b08e40cec46515e504c6143813181ce04c6573813195c204c65728131908e04c657781318b9a04c60018131861604c654b8131865604c61be81318d7204c620b8131833a04c61c081318c9a04c61e681318e8204c609881cb94ea072e24981cb8cee072e52f81cb8d4608aa0ddc0e70377000c0ddcaef037706ec0e5c911071106ee57b81bb95c206ee57281bb95de06ee0dd81cb8616072e57681cb94ee072e57b81cb839607b607381ed95ee07b617d81ed95de07b657081ed93b207b64eb81ed904207b61c881ed871e07b634681ed8d8207b60f681f395ca07ce37581f395ce07ce57081f3908e07ce57781f38b9a07ce00181f3861607ce54b81f3865607ce35c81f3882e07ce26e81f3879a07ce40481f3903207ce14d81f3844607ce33981f385ba08320f6c46515e5072e0ce81cb88ca2bca0ddcae9037708e40ddc46515e50676143819d81ce0676573819d95c20676572819d908e0676577819d8b9a0676001819d95ee067654b819d8656067635c819d882e06761b7819d87020676326819d8e820676249819d8cee0676297819d942a094a0cbcaef032f000c0cbcae1032f0e9c0cbc637032f09ec177413985c61f72001c00315f104d675381359d5204d61c18135907204d621c8135931a04d64c3813594de1d5a08fce3f023f242c108411995de04662e68119819e046630a811990360c62070c13d0169007e570801f93a20d3a00dc1a30037086c00dc01f0037006c07040c59c560be205acc9f016b357c05acae7016b321c05ac13515c1028e2c1877280eb22240ce406b8a8a01ae753806b9d5201ae1f5806b931a01ae4c3819680d3357c034c07515cd0196570806593a2019657580658c3a01961738065861e20fa02ac13300ab055c086402995da00a602a892c80072bdc001c46500070194001caf700072b9c001c003005300a4034caeb00d30784034cebb00d32b84034cae500d32bcc034c84700d301a4035c20700d70b14035ce7f00d73a4c035c31300d7368c035cc8700d7153c035cd5f00d704a4035cd1100d707ec035c11f00d70a24035c88900d712dc035c55d00d70fe4035c30b00d70d24035cefb00d703c4035c1cf00d7227c035cf0b06d101a6001806995ce01a6014806995d601a6146806995ee01a60d7806981be01a631a806981c60dfa032cae500cb2b9c032caf300cb2b84032caf700cb000c032c02900cb)) (q (ReplayFast.packedGroup 6 0x9e016802788fa009e574802788fe009e143802781d2009e1028027804e00be579802f95ce00be570802f9c5600be643802f8a9e00be6af802f825200be688802f83f600be144802f82b200be2ad802f9aee00be305802f842a00be3d3802f8eda00be01d802f95ee00be016802f85e600be001802f95ca00be23e802f95d200be23f802f84a200be375802f83ee00be185802f812e00be423802f808e00be074802f840a00be238802f9e1600be235802f88b600be174802f8fc600be025802f916600be6c5802f9b1a00be449802f878a00be374802f888e00be3f6802f914e00be3f5802f806a00be126802f865a00be3bc802f848e00be006802f8a2e00be017805790c6015e1ba80578bee0c8a025c28700970814025c30b0097004c025ce7f009700ec025c4f10097019c025c0770097086c025c64b009702ac025c51100973904025c26f0dbd009e05580278896009e2888027804e012e04f801c808f1374023c677008f0624128401d95d20076102801d88960076288801d8f06007600e81648087293c021402d95e600b6001802d95ee00b6576802d805a011e574804788e208f2016c097005b2bcc016c03b005b2b9c016caf7005b2b84016c47d005b11fc016cae5005b211c016c19f005b00b4023c301008f1284023c273008f091c023c287008f0944023c0a5008f0034023c091008f0c2c023cae7008f000c023caf7008f11fc023c273008f05ac023c03b008f0c04023c247008f0bfc023c471008f11ac023c205008f2bb4023c353008f29dc023c803008f08f4023c125008f0704023c201008f059c023c487008f14441e0402d807600b6573802d95ee00b6572802d95c200b6423802d88e200b6785802d88fa00b6235802d861600b6001802d95da00b6457802d812e00b6579802d802600b673f802d990e00b62a7802d9abe00b60ac802d825200b6688802d83f600b6144802d808e00b60d7802d831200b6346802d9a4a00b60b5802d88e600b61a9802d94ee00b6401802d847a00b633b802d884600b6715802d866600b63e6802d866e00b66bb802d80ae00b60af802d80ce00b603b802d817600b66d1802d824a00b602c802d8ff200b62c8802d840200b664f802d805a012e374804b881a01b2023cae7008f2bdc023cae5008f067c023c47f008f11f4023c471008f11ac023caed008f025c023caf3008f000c023c30b008f2b84023c825008f0204023c251008f0094023c09d008f0fdc023c529008f012c023c063008f2a94023c6fd008f09c4023c711008f1e34023406395ce018e102806395ee018e23f806395ca018e0cf80638102018e5708063812e018e412806388fa018e1288063813a018e1fb80638a52018e2388063804a018e02580638bde018e0d9806391b6018e57b80638076018e5738063833e018e23580638616018e579806380c602f652780bd893a02f61d9879e817738fc05dc5c30177192c00d4077861601de5798077869201de77d807795ee01de141807781be0da2023c167008f1fe4023c0470401018e57b8063895a018e14280638076018e5738063833e018e5708063908e018e2358063840a018e18580638156018e05e806386e6018e18680638a22018e2f480638766018e031807780ee02ee03880bb824e02ee08e80bb884a02ee15e80bb82ce02ee0ca848680972b84025c8470097000c025caed0097279c025c30b009722bc025c56b0097030c025c04b0177125c05dc6f10177132c05dc0d9017709e43fc409d95ce027657b809d88e20276570809d804a027604b809d95da0276185809d95ca0276579809d80060276142809d833e0276235809d840a02764f3809d915e0276072809d85b20276279809d919602763dc809d813a02ee57080bb908e02ee2b580bb8176037606e80e38de2143a04ec1c3013b0274071c5b101c70164071c72101c706041a540578c16015e71f805795da015e43a805786b2015e3e1805781e2015e46a805780ae22ca06dc76d01b704f43e6408195c2020604b8081990e02062a780819abe020609480819a2202060fd80818512020601d808195ce020657b808195ca020623880819e16020623f808188fa02062358081840a020671f808195da0206185808195e602061a480819df6020600980819cfe02060ac808180060206692808188e602061a9808194ee02064018081847a020621180819c5602066bb8081866602061ac808190ea02060af80818f860206143808184a20206092808189ba020604e80818ff2020644e80818402020664f808183e2020604080db8dd2036e20680db8842036e06d80df83c23aea04ec003013b0c2c04ec8af013b2b9c04ec5110139036e71f80db8346036e29d80db8506036e1b883688177000c05dcaed0177279c05dc30b017722bc05dcae1017702fc05dc0bb01b717043fc409d8006027657b809d86160276570809d83ce02761f3809d8bae00c204bc03b012f2bdc04bc1d9012f2bc404bc0ed012f03ac1bf401380262be2026c003009b0c2c026cae1009b224447c401395ee004e232801395ee004e04b801385e6004e01d801395ce004e570801395e6004e57b8013809a004e0c4801395ca004e11c801395d2004e2e68013908e004e54b8013833e004e1e68013802602760db809d836a0276123809d93a2027624d809d86fe) (ReplayFast.packedGroup 6 0x1c5c025c64b0097249c025c21b009713c4025401d9aea007604e801d88b6007657c801d88e2007657a801d88ca0076579801d80560076021801d88b2007673e801d9df60076715801d802200766d1801d9d760076749801d9a2200760cc801d9046007634b801d8e2e0076444801d8eda007600e808b83a6022e720808b8f86022e46a808b8606022e02f808b8102022e3aa808b9abe182a00ecda3003b00ac00ecaf9003b11c400ecaf5003b027400ec47d003b11fc00ec0d5003b2bbc00ec465003b2bcc00ec043003b344400ec199003b208c00ec697003b1c5c00ec889003b3a4c00ecd75003b1b3400ec459003b0d2400ecf0b003b3bec00ece2b003b004400ecebb003b2bc400ecc9f003b022c00ec0c7003b390400ec297003b007406cc18901b31bb406cc60d01b3095406cc30702050276015809d95f20276238809d95ea0276232809d95e60276021809d88b20276577809d86920276785809d88fa027623f809d9df60276715809d8022027675d809d95e20276576809d9c7e027604e80d983a6036674980d9993e0366063809181aa024612c8091859e024638c8091836e024604887d4818f00ac063c36d018f39f4063cda3018f35d4063c717018f0164063c889018f1ea4063c64b018f13c4063c76d018f0204063c33d06d1030e57780c392220bd205ecaef017b2a5c05ec02b017b344405ec199017b208c05ecae9017b11cc05ecd25017b05ec05ec755017b108c05ecd8b017b363405ec021017b322405ec7f5017b032c05ec287017b173405ec32b017b211c05ec2b9017b059c05ec7410ced027e6bb809e814b327c052c3b909a9027e6af860a813b2bb404ec353013b00ac04ec0cb013b1b3404eca77013b061c04ecaa5013b2bcc04ec6b9013b010c04eca97013b0a5c04ec46b013b0c1c04ec263013b188c04ec167013b178c04ec5c5013b096c04ec73d013b09a404ec18904ad007673e801d95de0076166801d8b66007664f801d8406007602c801c812f00cc27c408b83ea022e1da8032811323c42e7406f819601ba040ce7d010313c4040c64b010339f4040caef010318e4040c11b010304dc101406d838a01b6692806d831601b203bcc9f00ef1d6c03bcd2500ef05e4036c08b00db19744344063824a07ba02fcaf500bf3c2c02fc34906d1017631687d880b3368c02cc7550059002e00580598ab601663ad80598626016672080598ac201661fc805986d2016631c805991aa01663e18059924e01666af860a80af002c02bc55b00af216402bcda300af00b402bc88900af1d5400e404b80ce012e4068368802f077400bc0cb002f0a1c00bc259002f005c025c2a100970b54025c1010fa900763b6801c802b0cec00ac76f0029011e749804786260f6201dc21b007705d40c64035819600d60ee821e805f06dc017c1b509f100b63ad802d9a4a00b6572802d9a2200b6239802d91ae21a2015c0c715f1009e406802790e604ba009c6c30027293c009c75d0ef5003657c800d95ee0036232800d80060036185800d801a004e552801388d6004e57b801388e2004e5798013805a004e00980278d9a009e38f802795ca009e0d780278e12009e02f802795ce009e0cf802795c2009e423802788fe009e23e802785e6009e15b8027804e00ae1ba802b8dfe117a009cc870027153c009cd5f002704a4009cae7002700ac009c71700270564009c00d00271164009cd7500273444009c1fb0027182c009c92700270884009c03b00272bdc009c02d0027092c009cebb0027000c009c30b002711c4009cf0b0027116c009caf300270d24009cefb0027004c017ce7f005f0854017c23d005f22cc017ce41005f0f6c017ce2b005f03c4017c90b005f192c017c371005f086c017c28306d100ae57b802b88fa00ae23f802b81d200ae001802b861600ae006802b954a00ae238802b88d600ae579802b840a00ae366802b8e3e00ae015802f8c6a009e572802795c2009e26e80268057000c015c30b00570034015caa5005711ac015caf7005711c4015caf3005700b4015c6cd00571c7c015c47d005711fc015cae100572b9c015c45900573c2c015c45b0057004c015ce7f005700ec015cc870057153c015cd5f00570564015c12900573494015c1c5005708f4015c28900573904015cae500573444015c847005711cc015c423005738ac015c04700570ccc015c55b0057249c015c56100571f0c015c8d50057009c015cda300571d54015c64b00570dc4015c21b00ed009e57380278006009e185802795c2009e3888027830a0aa200ec3f9003b13c400a400d80760036016800d95d2003657b800d88fa003623f800d81d20036102800d85e60036013800d836e003624d800d8d1a0036123800d814a0036044800d801a0076574801d840a0076186801d803a00ae1d5802b874a00aa013cae9004f0a1c013caf7004f11f4013c47f004f03a4013c03b004f2b9c013cae5004f067c013cae1004f211c013c205004f11c4013c46b004f00b4013c2f3004f2bcc013c003004f0c2c013c251004f0494013c6eb004f009c017c709005f0adc017c66f005f124c017c375005f1cdc017c72d005f06b4017c05d005f13ec017c247005f05ac017c0a5005f0034017c7eb005f0454017c163005f0244017c8ad005f121c017c4cd09fd009e01d802795ee)))) (q (q (q (ReplayFast.packedGroup 6 0x15e48880578bca015e21b8057954a015e17b80579c56015e3ef80578fca015e3e1805791aa015e033805780f6015e77d805780b2015e02f80578ba6015e4068057956e015e10d805792b6015e4b380578c96015e27f80579166015e5378057814a015e147805785b63222003cae9000f1164003cd75000f00ac003cae5000f3444003c199000f208c003c697000f0f54003caf1000f2be4003c011000f012c003caf7000f2bd4003c063000f249c003c835000f2bbc003ca97000f1ae4003c051000f010c003c377000f158c003c03d000f3904003c561000f1bac003c859000f1dfc003ce7d000f3aec003ce93000f015c003cefb000f0164003ce2b000f174c003c7c3000f2ad4003cab7000f2354003c06f000f1b34003c859000f04d4003c203000f0a2c003c71b000d01ee2328af680df0c0c037c63900bd018e57280638086018e41a806395de018e54b80638d72018e02880638dd6018e42c8063805a018e64f80638ae6018e135816680b32b9402cca9700b320d402cc6eb00b318cc02cc63100b3169402cc41100b3059c02cc64d00b302e413a403d95e200f601a803d824a00f6366803d906a00f6577803d952e00f635c803d80a200f6375803d90b200f63bf803d852e00f6031803d8b9e00f653b803d811200f614d803d839a00f636e803d8a5a00f648d803d81de00f6474803d85be00f61a2803d912a00f63b1803d8ba600f641e803d930a0a7201ac125006b20d401ac6eb006b216401ac77f006b2bbc01acaed006b00d401ec2970079015e57c805788ca2bda025caf300972be4025c46515ed00d65ce803595de00d654b803590b200d6576803594ee00d603180358c5a00d62968035923600d63a8803581de00d62dc803582ce00d64528035825600d61278035932600d64cc82d68023004457b402f841e0d1a00ecd77003b349400ecd11003b00b400ec8d70b85006657480198a220066102801983ba006612f806e802b3a4c00ace7d002b2bbc00ac639002b046c00ac019044d004657c801188fa004623f80118022005600a801d95d2007200ac015005f2be4017c011005f11f4017c47f002d00763c78250802f00bc04b401595ca0056008801595f20056232801595e60056015801588e200565768015847a005618980159d26005671f801588b2005657a801586920056785801588fa005623f801581aa005677d80159c5600566d180159d760056021801583a6005664f801589f2005601780158eb600561b68015889a00561288015900a005603080159aea00566af8015911200560cd801580b2005619880158f86005604d801580ae005632580158eca005673f8015802a005e31283768023012c008c45b00230bcc008ce2b0023004400bcda3002f007400bc02b002f349400bcaf9002f11f400bc47f002f035400bcd11002f066400bcae5002f11cc00bc797002f1a5c00bc68b002f222400bc76d002f027c00bc471002f2bd400bcaef002f11ac00bc465002f2bcc00bca97002f104400bce7d002f3bec00bcebb002f2bc400bc017006b115401ac911006b02f401ac4f1006b019c01ac05f006b203401ac21b006b192c01ace41006b00d403dcaf500f729dc03dc80300f72ba403dc51100f7081403dc2ed00f70a1c03dc2cf00f702ac03dc18100f708a403dc18900f722dc03dc71d00f71cac03dc7a100f71a0403dc66900f7198c26c40178096005e22d80179c56005e00880179b46005e00e80178056005e692801795f2005e68880178332005e572801788e6005e3cb80178d2e005e34580179112005e3b68017813e005e238801795ea005e577801788d6005e232801795e6005e54b80178822005e73e80179df6005e75d80179d26005e03d801795f2005e0258017803a005e23e801788fe005e06a801788e2005e57a801794ee005e57480178a22005e00b808b840a022e176808b850e022e167808b8156022e225808b8f06022e0c0808b8452022e07c808b829a014a03dce4100f71f0c03dc8d500f70c0c03dc05f00f718e403dc11b00f70fac03dc0a31d3500d657480358a2200d6102803588fa00d623f803581aa00d601a807b84b201ee143807b8f0601ee24d807b820a0b52029c3bf00f5012e015804b803a012e57c804b9a4a012e688804b8332012e572804b88e6012e3cb804b813e012e238804b95ea012e577804b88d6012e232804b95e6012e54b804b8822012e77d804b9c56012e6d1804b8056012e57a804b95da012e53b804b9a4a012e688804b8332012e572804b88e6012e3cb804b8d2e012e345804b95d2012e73e804b80ea012e71f804b8022012e444804b8eda012e577804b95f2012e75d804b95e2012e025805388aa014e48880539006014e0338053817a014e02f80538c96014e40680538436014e0b6805280973a4c025c3030097017c025c6390097046c025cea700973aa4025c3f100970fac025ce9b00972634025c3d101450076572801d95f20076232801d95e6007623e801d88fe007600e804b95f2012e0488aee803b027400ec45b003b116400ece7d003b2bbc00ecaf9003b11c400ecaf5003b119400ecaf3003b0d2400ecf0b003b3bec00ece2b003b004400ecebb003b00ac00ecd75003b0074025c455009708f4025c5e500973904025cc9f00971584025c36d00970164025c02d0097) (ReplayFast.packedGroup 6 0x22bc015c7f911fd00a63e480298a4a00a601f889a80470ad4576401982fe0fb200bcaed002f27bc00bc591002f29dc00bc08f002f183400bcaed002f29dc00bc675002f28e4395401195de00464e8801188021e72005ce93001739f4005caef001738ac005c0c5001714fc035400795ee001e003800b88e22be2003c00700172bdc005c00b00232be4008c47d002311fc00b400b95ee002e00c800b95e6002e57a800b801600460118aec801700ac005caed0017002c008cae90023074c572400b8016004657c801188e22bda005caf700172be4005c00b0023001c008c0290023034401a400b80160046008802f95d200be015802f95ea00be21b802f8bba00be552802f90b200be303802f95ee00be57c802f92ce00be00c802f95e600be572802f8dd600be41a802f80de00be3f5877880172bdc005c0290017001c005caf9001700bc005c03500170044005caf9001700a4005c00700172b94005c02b00171bac005caf500170064005caf300170d24005cefb00172bdc005cc9f00171d6c005c36d00170a64005ce930017116c005cf0b00173aec005cae9001735d4005c45900172164005c00b007b1b3401ecaf9007b00bc01eca77007b1d3c01ec44d06fd002e03d800b9cfe002e715800a806b0774463402995ee00a65768029803200a65798029804600a60088029800e00a657c8029805e00a657b8029805600a657a802995da00a6574802990b200a65728029833600a60308029889a0dfa011caf90047001c011c02f00470dcc011c02b00472bd4011ca770047032c011c01100470814011c28700471444011c0ab004711ac011c8630047069c011cae5004709bc011c8c700470184011c6eb004716cc011c02300530ffc014c2cb00531214014c68100532024014c269005303dc31f401995f200662328af6800f2b94003caf9000f2bdc003c471000f00ac003caf9000f00d4003c019000f0fdc003caf7000f2bbc003c011000f1b9c003c04b000f001c014caf5005329dc014c07b00530a1c014c2f300530814014c5110053112c014c0ab00531e0c014c029007b0b9401ec267007b059401ec149007b021c01e40438dd6010e42f80438ae6010e09280438b42010e326804382a6010e13f826c807b016c1bf401995ee006657c801988e2006657c8019802200660258019806a0066577801995ee006635c8019906a006654b8019800e006600c803d90be00f6404804280332bd400ccaef00332be400ccaf7003300ac00cc04b0033006401ec46b007b200c01ec6b9007b09ac01ec011007b00d401ec03d00a30bcc028c83500a31bac028c06f00a305bc028c5cb00a30044028c6e700a31bac028caf900a3001c028c20500a32bbc028c51100a3018c02f404388fe010e23e804383ba010e1bf8043811a1f5201ec02b007b1bac01ec77f007b216401ec705007b0cbc01ecaf5007b1b3402e4019806a006600880198dce006657b801985e60066025801980560066577801995f20066003801980b2006657a8019803200f61fb803d94ee00f603d803d88fe014a00ccaf70033001c00cc011003300d400ccaef00330bcc00cc05900332bd400cc04b003300ac00ccaf90033144400cc6e700331ae400cc6eb0033081400cc043003300ac00ccaf90033004400ccaf70033012c00cc0350033001c00cc019007b00f433640198156006628880198dd600661028019850e006657b801984de006643b801988fe0062021c08900871ae4021c835008700ac021c6eb00872a5c021caf900872bdc021c85900870144021c043011718b4045c26b02cd022623f808984d6022600c808990be02261e5808982de017a029c51100a70814029c28700a7112c029c0ab00a71e0c029c02900a708a4029c2e500a70594029c0530113051c050407b8d7201ee41a807b8dd601ee54b807b95ee01ee42c807b80a201ee021807b84d601be0b3806f8c9a114a02fc28700bf112c02fc0ab00bf1e0c02fc26f00bf053402fc74f0555016657c805988e22bda01acaf9006b2bdc01ac471006b2bb401ac04b006b1ae401ac011006b20d401acaef006b2a5c01acaf1006b2bd401ac125006b0a5c01ac03500b30d4c02cc16300b31ee402cc52d00b303bc3d2403595e200d65768035800e00d60158035802200d6055803595f200d6288803580b200d657a80359c5600d653b8035809600d601a805f9df6017e71f805f8dd6017e239805f840a017e2b1805f9d76017e692805f850e017e3c1805f8452017e137805f9a22017e43b805f8332017e64f805f9046017e1b6805f91ae017e345805f8f9a017e06d805f8f86017e02f806f8eba01be348806f8d6e238a02fce9300bf39f402fcaef00bf0de402fc16d00bf0fe402fc8df00bd018e41a8063952e018e20b80638d9e018e40c80638f12018e40b80f480b32bdc02cc46515f1015e329816280972be4025caf700971194579400795f2001e57b800788e2001e57c800795ee001e008800795ca001e41a800795de001e0258007952e001e57480078d72001e028800788b2001e6ba80078056001e69280079a22001e0cc80079046001e34b800787aa001e239800790b2001e3bf80079cfa001e2b180079d76001e578800795ea001e36680078086001e1bb8007807a001e72080078ac2001e0318007924e001e003805788aa)) (q (ReplayFast.packedGroup 6 0x14627686a08097016c025c16900970ee4025c00700973684025caeb00970014025cd2500973444025c1990097208c025c69700972204025c88900973bec025caf3009717d4025cd77009720d4025c6eb009711cc025c2af0097327c025c01d009713c4025c7a900970144025c789009711bc025ce410097192c025c21b00970dc4025c283009715d4025c7310097012c02ac66b00ab357c02ac54300ab03346444051800e01462a38047800e011e575804780b6011e064866a80772bd401dc47115f1006e57b801b95de006e00d803b95e200ee124803b81a600ee06b803b86fe2be200dc03b0037001c00dcaeb0037001400dcaed0037016400dc8c500372bcc00dc3490037006c023c051008f26e4023c8cd008f232c023cebb008f1ee4023cae5008f3684023caeb008f20d4023c5f5008f1ac4023cc9f008d014657280518036014602c805195de0146003805195d60146462805195e601461a4805195f20146002805195da01466d08051906a01462fa805181a2014648780519d7601460238051993e01464f780518d6201463868051843a1ee2023cd77008f3494023caef008f357c023c5bb008f0c4c023ce93008f2314023cefb008f2be4023ce7f008f38ac023c403008f1d6c023c193008f182c023c331008f01d4023c3f9008f073c023c575008f1cc4023c151008f043c023c1eb008f0424023c343008f1fec023c4711e15006e572801b800e006e575801b8076006e5ce801b800a006e02c801b86a6006e462801b95e6006e092801b8e06006e576801b8036011e3fc80478466011e46580478f72011e4dc80479d76011e1a4804794ee011e2b180479c56011e69280479b42011e41a80478bea011e3588047993e011e20180478326011e44480478eda011e71f80479a4a011e20180478326011e44480478f86011e5778047918a011e77d804795e6011e73f8047803a011e325804781e2011e1b880478aea011e57c80479cfe011e577804788d6011e23880479006011e785804786ee00fe2bd803f843600fa00dc00700372bac00dcaef0037001400dc0590037231400dcaf300370d2400dcefb003738fc00dce7f0037158c00dce2b0037349400dcda10037227400dcc9f0037100c00dc75b0037017400dcebb00372b9400dcd11003711cc00dc5f50037064c00dc8d7003705ec00dcd770037222400dc0db0037192c00dc0f100371f0c00dc6af00370dc400dcf0b003715d400dcd5f003715ec00dc01b007f043c01fc28306c100ee57b803b95de00ee57c803b807e00ee01d804788ca2be201fcaf1007f248c124403b800e00ee575803b80b200ee577803b95e600ee77d803b883200ee75d803b807e00ee3bf803b976600ee023803b800e00ee575803b80b200ee002803b95e600ee092803b95da00ee01f803b8f1200ee3fc803b8efe00ee6bb803b95de00ee20c803b9d7600ee1a4803b9df600ee53b803b9c7e00ee73f803b9c5600ee6d0803b915e00ee4f3803b80a200ee1a9803b8e0600ee05f803b993e00ee1dc803b8f7200ee2d2803b8b6a00ee260803b8eb600ee1b6803b8dd200ee644803b837200ee03b803b9abe00ee444803b866200ee03a803b8eaa00ee42a803b8f8600ee325803b86e200ee01d80558aea015614180558e6201560a880558692015657c8055821e01560c18055821201561a180558ff601562388f0a808f2b94023c007008f2bac023c005008f3494023caef008f357c023c5bb008f2be4023c313008f3a4c023cd77008f0d24023ce7f008f38ac023cda1008f0abc023cc9f008f100c023c75b008f064c023c60b008f0cc4023c075008f0fe4023c1cf008f15d4023c731008f0544023c10f008f060c023c109008f0d0c023c7fb008f11c4785403f80b200fe579803f9df600fe577803f883200fe75d803f807e011e6af804795ca011e003804795d6011e00280479a4a011e57780478626011e74980478692011e73f80478ac6011e71580479b42011e23980478dd6011e41a8047814e011e3588047816e011e6bb8047993e011e64480478772011e20180478eb6011e0bc804780ee011e0c9804790fa011e03a804786b2011e05d804781b6011e08f8047839e011e0c78047808e01562ba8054807f2b9401fc007007f2bac01fc005007f349401fcaef007f2bb401fc059007f2bcc01fc419007f014401fcc9f007f1d6c01fc403007f0ee401fcebb007f0d2401fcefb007f38fc01fce7f007f158c01fce2b007f368401fc6eb007f029c01fc0b7007f064c01fcd77007f322401fc889007f05e401fc03f00bf1db402fc7c300bf21f402fc64b00bf357c02fc37100bf006c02fc57500bf0a0c02fc73100bf054402fc10f00bf060c02fc10900bf0d0c02fc13300bf0a4402fc0c51a21017657c890e80b32bdc02cc6af15e90146575805190da014637b80518df20146315805190be0142029c61d00a71bec132405184ca01463c480518352137a025c07900971fec025cf190097076c086403f9c5600fe0e2803f837200fe6bb803f95d200fe03a803f877201b201ecaf3007b2b9401ec099007b02c401ec46b0085001e57b800795f2001e003803d85f6210201ac29515f1004657780119222004654b801195ca004635c8011908e0042017c46515ed00560408015812a0052015c9eb00571644015ca770057) (ReplayFast.packedGroup 6 0x2adc021cab500872e74021c02d00871804021cebb008717d4021c6b900870014021c6eb00870494021ca9700872444021c4550087116c021c0290087158c021ce2b00873684021cd1100870664021c823008706e4021c88900871db4021c46b008711c4021c26b008700e4021c85f008727ac021c54d008700f4021c5730087010c025c27b0097172c025c5db009722ec025c37d00970c14025c6710097272c025c99900971784025c2bd009707a4025c58900971724025c6790097057431740399e1600e65798039869200e677d80399cfa00e669280399b4200e664f8039803a00e6278803980ce00e62ba80398af600e6087803983d600e60848039868600e63fd80398e6200e64068039843600e60c680398c9600e63ca80399c8200e6008803994ee200a01ac02d006b00cc01ac01b006b001c01acaeb006b2bcc01acaf9006b180401acebb006b3bec01ac029006b39f401ac005006b349401ace2b006b244401ac45b006b1bac01ac86d006b327c01ac3b9006b1d6c01ac039006b115401ac563006b368401ac5f5006b100c01ac193006b222401ac76d006b019c01ac575006b0d2401ac471006b3c2c01ac57b006b043c01ac183006b042401ac343006b1fec01ac731006b203401ac21b006b327c01acd25006b368401ac01d006900b6016804b88ca2be2023c05715d500b657c802d800e00b6575802d800a00b600d802d806600b6579802d95ca00b601d802d8a2200b6576802d815600b6715802d8ac600b66d0802d9a4a00b6688802d833200b6239802d8f2e00b62fa802d837200b6444802d8eda00b641a802d8dd600b614b802d919200b61a4802d824a00b677d802d94ee00b6014802d877200b6487802d9d7600b60168047993e011e42f804793de011e2c880478e66011e43b80478bce011e2838047840e011e1378047837a011e039804782760862016ce93005b38fc016cd25005b3444016c199005b2b94016c473005b1e5c016c1b9005b2224016c7c3005b35dc016caed005b39f4016c01d005b235c016c02d008f192c023c0f1008f0054023c339008f085c023c731008f0544023c10f008f357c023c057008f07ac023c0bb008f1bec023c109008f3a6c023cc89008f0d0c023c069026500ee575803b95da00ee14b803b824a00ee1a980568073368401cc36d0073220401cc88900732bac01cc8d5007313c401cc7c3007321f401cce410073062c01cc481191100d657580358c9600d63f380359c8200d6240879480672bdc019caf5006711c457c40158c960056749801480532bdc014cae50053001c014caeb00530014014c01b005300ec014c83500532be4014c19f00531bac014c02900670344019c033006b231401acaf3006b2a5c01ac039006b081c01ac807006b00d4023c911008f11ac023c26b008f0dfc023c169008f1ee4023c891008f0b1c023c723008f26640284039800e00e6575803995ca00e60198039973a00e657c803981a200e601480398eb200e6023837e8067006c019cae500672be4019c0d1006700a4019c2f3006710b4019c47d00670dfc019c039006700cc025c3570097126c025c31f00970eb4025c04b00a7081c186403595f200d605580358a2200d601a86d880a31824037403b95ea00ee2388af880532bdc014caf900530344014c00700532bac014c01b005300a401dc8c500772be401dcae500772bb401dcaf300770a5c01dc1250077015c01dc16906fd00d61d183c080532bdc014caf5005311c457c401b95ee006e00d802995de00a62ab8029806a00a6577802995ca00a657c80298a2200a600d80298dc200a61f0802987ba00a648780299d7600a60208029859200a616880299e1600a6003802995d600a600280298bea00a66bb80299a4a00a66888029833200a623980298f2e00a66af80298c1600a618980299d2600a673f80299c5600a62b180299b4200a60dc8029911200a63b6802987f200a601d8029885a00a64628029815200a657980299df600a61a480298aea00a62bd8029821e00a60f58029821200a61a180298ff600a639880298c7200a627880298eaa00a61598029873600a2027c8d5009f086c027c371009f0a0c0b94035806a2b92025c5110097001c025caeb009720d4025c2af0097112c025c6eb0097151c025c4830097136c025c1f90097011c025c6d30097013c025c16100971664025c165009705dc355403f95d600fe10d803f831a00fe325803f8f2a00fe0298e40806b001c01acaeb006b2bbc01ac42d006b006c01ac2f3006b00ec01acaf9006b11c401acf0b006b11fc01ac47d006b11ac01ace2b006b158c01acda1006b001401acd11006b066401ac823006b1a5c01ac881006b222401ac76d006b231401acaf3006b049401ac349006b3bec01ac5f5006b35dc01ac6eb006b116c01ace7f006b180401ac0d1006b1b9401acebb006b0dfc01ac169006b00e401ac033006b016c01ac703006b0d5c01ac49b006b041c01ac029006b0c8401ac2bd006b0d7401ac35b006b012c01acb9d006b357c01ac035007f182c01fc85f007f1d5401fc573007f179c01fc4f1007f069401fc5eb007f019c01fce41007f15d401fc64b007d00d6003803595d600d65778035906a00d6375803595f200d62258035815200d63358035828a00d60598035840e00d601a8051861a))) (q (q (ReplayFast.packedGroup 6 0x4655b8011956a004642f801183a2004675d80119c5600462b180119b42004669280119a2200460cc801188e600463cb80118372004644480118eda004637580118016004601c80118ae6004601a80119e160046008803d809600f643e803d884600f6644803d8b9a00f64e8803d861e00f61be803d849e00f609c8046807319b457b401788ca2bca008c34900233bec008caef00232a5c008cae500231ae4008c00700232bac008c83500230014008c6b100231e24008c787002318ac008c01b00230744008ce7d002338ac008c56300233684008cd2500233444008c199002311cc008c797002306e4008c88900231db4008c6eb00232bdc008c2f30023116c008c455002300f4008c011002f27ac00bcc89002f108c00bc17b002f13c400bc067002f15d400bc57b002f043c00bc1eb002f042400bc343002f1fec00bc731002f203400bc21b002f192c00bce41002f0a5c00bc02b002f010c00bc7f9002f212400bc35f002f01c400bc54b002f0114192401595ee005601f801595ee00562328015803600560058015808200561a48015800e00565758015800a00565728015870a0056578801586e6005657780159cfa00566d080159a4a005668880158332005623980158f2e00560dc8015911200567158015993e005600e801589e2005675d80158ac600563b6801588b6005677d8015806a00567858015802a005e78580179df6005e1a4801795d6005e09280179cfa005e6d080179a4a005e68880178332005e572801788e6005e3cb80178372005e4448017993e005e00e801789e2005e57780179d76005e57880178dd6005e22a80178072005e0338017941e005e2ba80178dba005e2bd8017821e005e0f580178212005e1a180178ff6005e3988017901a005e10d8017831a005e00b80518c9601463ca8051956a01460288e40802b3a4c00ac303002b15d400ac57b002b043c00ac1eb002b042400ac343002b1fec00ac731002b0054029c11b00a73904029ce9b00a7014c02ac795031901063368af6807f1194579403588e22bda00bcaeb002f2b9400bc6eb002f063400bc03f002f1e5400bc083002f1e240f1400b8036002e0058017870a2bc2005c00b002f001c00bc5f515c9002e57b800b8016005e2328af28017001c005caeb00170014005cae5001720d4005c03500170154005caed001729dc005ce2b0017158c005cda100173494005cd1100170664005c47300171e5c005c1b900172224005c76d00171bac005c041001739f4005cd7700172ba4005ce3f0017006c005c03b00170494005c34900170a5c005ce9300170e14005c38d00170e2c005cb6d00173aec005c0530017011c005cc89001701f4005c16900171e64005c8cd0017163c005c42300170584005c59900170ffc005c87d001721a4005c3b900170204005c2030017047c005c73100170904005cd5f001702ec005ce9b00171a4c005c1570017043c005c1eb00170424005c34300172234005c15500173c2c005c00b002f05f400bc017193d00b62bd802d847e00b202acaf500ab11c457b40538d72014e54b805395d6014e41a80538b9a014e18780538df6014e3dc87a480a32a5c028caeb00a32b94028c6eb00a31734028c0c300a30c3c028c6fb00a3134c028ca5d00a30cd42f3404186e6006a01ac01b006b0dcc5774009956e002200dcaf7003700d400dc0070037006c020cae9008317d4572403595e200d620e803585f600d6170803581a600d606b803586fe2be2019c57500671cc4019c57b005b1fec014c10f00a1006e57b801b95f2006e00d802995e200a617d8029883a00a6170802981a600a606b837e80372bdc00dc01b0053119457c401b805a006e003801b95d6006e002801b9c56006e2b1801b803600a60148033806600d601a8041815601063d580419e160106020805395f2014e30080539d76014e22580538a22014e1df805395f2014e575805390be014e57980539a4a014e6d0805395ca014e68880538bea014e23980538dd6014e2b980538d72014e0cc80539aee014e3cb805390da014e13580538d2e014e4408053956a014e55b80538b06014e44480538eda014e02580538eaa014e6af860a80972bcc025c34900973bec025ce93009739f4025c4f100970c0c025c575009715ec025c10f009707ac025c10900970d0c025c7fb00971cc4025c6390097072400a4041806a010657c8041805a010600d80418052010601980418156010622580418f56010678580418082012e36a804b8c02012e75d804b800e012e575804b800a012e64f804b86da012e3ad804b95e6012e1a4804b9df6012e749804b88b6012e73e804b8ac6012e715804b9b42012e572804b8bea012e375804b9102012e00e804b9112012e278804b8f52012e3b6804b8246012e2ba804b8af6012e087804b8096014e39880538ff601461a18051821207aa025ce7d009713c4025ce9300970054025c63900973904025c34100973aa4025c6db00972634025c987105500d601a804b88ca2be201ac03515c9010e003804395d6010e2a68043852e010e2df8043800e010e57580438a9a010e4f580438c56010e0028043824a010e488804394ee010e4578043852e010e3fc80438b22010e15380438a96143201ac033006b006c01ac007006b2bac01acaf3006b2be401ac0350087) (ReplayFast.packedGroup 6 0x56127801585c60832008c02f15e5000600680019b4200065728001990e00062a780019a2200060fd80018c4e00064408001911200062fa800185d60006570800195ee0006179800195f200065758001805a000671580018eda00061858001869200060cf8001908e00063758001880200066bb8001956e000655a8001973a000622d8001802a00061978001805e000678580019df600066af80018022000625980018cde00060108001815e000601580018dd200063dc80018002006632f80199cfe006601f8019837e3aea008cd5f00232bdc008c2f300232be4008c02f00233bec008c32f00233c2c008cda100232b94008cc870023153c008cd11002307ec008c62700232204008c889002317d4008c2eb00232b84008c02d002338ac008c76d00232bac008c30b00230494008c3490023067c008c84700231bac008c401002335dc008c45b0023000c008c4a3002311ac008c4c9002306c4008c47d002311fc008cd2500230854008c03500233aec008c011003302bc00cc6e9003300fc00cce7f00332a5c00cc9d10033007c00cc9110033015c00cc89101f9004657080119c5600466bb8011990e0046688801183f600466af80118c1600463a980118f52004677d80119e1600462a7801185d600463b6801186160046092801186920046574801195ca004600180118b42004600d8011807a004673f80118022006602780198a3e006607080198c9600664b480199b1600666c680199c8200660f3801880672b94019c00300670c2c019cae10067006c019c6d700671d74019c8ad04250086570802195d6008657280218dd600863378021908e008624c8021862e008620080218006008618580218b420086235802182ce00862478021911e00862f380218e5e008639484fa802f0e5c00b4015801a00566d0801595ca005664380158a9e0056688801583f6005631380159102005644480158bea0056175801595c2005657b801595f200565758015805a005671580158eda00563758015800600561858015824a00561a48015833e00564238015880200566bb8015956e005655a8015973a005622d801591720056785801588d600566af8015802a008605780218dd2008623e802188fe00862328021806a008677d80219d76008601f80219cfe008654b802193a2008600f80219222008602b8021809a00f200acd5f002b11ac00acaf9002b2bdc00ac8b9002b3c2c00acda1002b2b9400acc87002b153c00acd11002b07ec00ac627002b220400ac889002b17d400ac2eb002b2b8400acae9002b00b400ace2b002b1db400acaeb002b0c2c00ac125002b0d2400ac19f002b211c00ac6eb002b100400acd77002b116c00ac5a1002b11f400ac47f002b119400ac49f002b3bec00ac035002b3aec00ac03d002b39fc00ac021002b081c00ac20b002b13f400ac1ab002b349400ac215002b0054019c0e10021008657c8021806a008675d802195ca008657b8021833e00865708021908e008657580218dd600862008021861600862fa8021805a00862d080219aee008664380219a2200860fd80219abe008630580219e1600866d080218a9e0086313802191020086444802185d6008671580218eda00860018021824a00861a4802188b6008601080338a2e00ce0198041835601060eb81d480670854019c75300671ea4019c03900670044019c04f00671ac4019c51f0067192c019c7890067362c019cd8d00670064720402195f20086572802195ee00860cf802195c20086423802195d60086375802188020086185802185e600862fa8021805a00862d080219aee008664380219a2200860fd80219abe008630580219e1600866d080218a9e0086313802191020086444802185d6008671580218eda008609280218692008622d80218006008600d80218dae00860b88021804200ce3ae8033854600ce0de8033915a00ce3aa80338fba00ce7208033834200ce0b180338f5200ce02b80338f7200ce2f380338c9600ce122803382d600ce73f80338c0a00ce0fc8033828200ca01fcc87007f07ec01fc60b007f1d5401fc7a9007f2b8401fc099007f02bc01fc40d007f000c01fc011007f013c01fc51f007f192c01fc443007f07f4720402b95c200ae2e3802b95d600ae572802b908e00ae3bb802b8bfa00ae0c8802b90a600ae546802b81f600ae196829e80330064015403d803e00f60a980568073357c01ccf0b0073321c01ccd11007307ec01cc54f00730bac01cc76d007335dc01ccae900732b9401cc4730073000c01cc30b00731ea401cc0110073013c01cc64b0073390401cca77007313ec01cc18100730d2c01ccd250073085405a403586f621aa019cebb009d00b657b802d88ca2bca00dc00300371654185401795c2005e423801795ee005e1608017872a172200acae5002b344400ac199002b208c00acaeb002b1bac00ac473002b349400acda1002b007400ac17b002b327c00ac0850845004619f801191aa00463f38011831a00461b88011850600ca005c14b15d5001e10b802c800b2be4002c007000b0014005caf70017002c008cae5002317d411b400595ee001600b800595ee00162328005803600161b9800595de001654b8005800e0016575800595ca001641a8005800a00461c2801195e2004600a80118d6200463c38011855e)) (q (ReplayFast.packedGroup 6 0x67c004caeb00131bac004c009002f2b8400bc001002f2bb400bca77002f0d4c00bc8af002f008c00bc0e5002f0ffc00bc83f002f179c00bc3fd002f059c00bcab5002f214c00bc121002f240c00bc46b0aed00562a080159abe0122009c30b00270004009caed002729dc009c003002722bc009caf70027179c009c74300610046185801194ee00460018011941e00462da84a68017000c005c30b00170004005c35300172bac005c12500171c0c005cae500172b84005c84700172bdc005caf90017067c005c6eb00171004005caed001729dc005c00b0023008c008c07f00230044009c30b00272b94009c00300272be4009c00100272bb4009ca7700270d4c009c8af00272bdc009c0230027179c009c745006100463dc814e80172b84005c89f00490006000800b801a2baa000caf900032bdc000c001001711945794001800600065708001802a0006577800195ee000657c8001801600065788001906e0006179800186160006092800180260006000801192e6004654b80118b9a004657280118022005e3ba82f080270b0c009c3930027111408c400195c2000641b8001802a0006577800195ee000657c8001801600065788001801a00060008013952e004e1858013824a004e2e6801385e6004e001801395ca004e26e80138dd6004e1f480138022004e222801383fe004e19580138052004e43080138c9a004e1068012802b155c005c00b002b2b8400ac015002f171c00bcaf9002f2bdc00bc003002f2bbc00bc973002f274400bc911002f0df400bc46515e5002e006800b802a002e572800b95f2002e57b800b833e002e570800b8c3a002e2e3800b906e002e000800b8016005e14980178dd6005e0ff801783f2005e5748017840e005e0558017890e0c3200acae5002b000400acaf9002b005c00ac00d0029005e5778017801a005e0328017805e2bca00acae5002b2bdc00ac015002f2be400bcae1002f187400bc837002f000400bc6eb002f230c00bcae9002f200400bc30b002f000c00bc009002f173400bc9d1002f030400bc01f002f067c00bc00b002f0d5400bc787002f1e2400bc02d002f1abc00bca0f002f224400bc019002f2a5c00bc3e9002f0d4400bc033002f005c00dc61f0a150056006801595f2005657080158c3a005641b80158002005657280158dd60056461801595d2005640080158616005657b8015833e005620080158622005673f80159b42005621a801583fe005601680158d5e005664f80158b42005671580158036005600180158e8a00563a580148037007400dcc870037344400dc1fb0037153c00dcda10037189c00dc68b0037222400dcaf700371abc00dc45b003711ac00dc47d003711fc00dc465003700d400dcefb00373aec01c401588d613ea008caf100232bdc008c2f30023000c008cae100230e4c008c261002315a407f400195f20006008800195e60006000801580562bda008caf900232bdc008c2f300232b94008c011002b000400acaef002b005400dc00d00372bac00dc02100372bc400dc445003700f400dc8b900373c2c00dcc870037153c00dcd11003707ec00dc6270037349400dc423003711cc00dc31d0037044c00dcda10037222400dc2210037000c00dc09300370c2c00dc099003702bc00dc2a9003705ec00dc55d003735dc00dcae900372b8400dc40d003725cc00dc5cd0037115400dce7d00373af400dc84700370d2400dca9700370c2400dce2b00370afc00dc4f10037033c00dc067003700fc00dcc9f003710a400dc18d0037009c00dc7310037090400d403f815e00fe049803f813200fe577803f95e200fe57b803f85e600fe0cb803f87260d8a01ec6eb007b2bbc01ecae1007b211c01ec003007b2bdc01ec30b007b12cc01ec4a9007b1a7c01ecaf3007b15a401ec6b9007b049401ec261007b197c01ec119007b08cc0b1402180020086008802195de0086006802195f2008657b802185e60086575802195ca008657080218b9a00865788021908e0086010803d8ad600f61c280fe80430004010caf100431114010caf90043008401ecaf3007b2bdc015c46d0057003c2d4402180220086000802195de008600a8021801a00865758021804200ae572802b8dd600ae570802b8b9a00ae423802b95ee00ae179802b800600ae185802b824a00ae54b802b805200ae0e3802b8eba00ae009802b86d600ae0ad802b94ba00ae3ee802b86ea00ae130802b85de00ae106802b866a00ae53a846880532bbc014ca9700532bc4014caf900532bdc014c2f30053000c014cae10053059c014c27b00530cac014c89500530e4c1eb402195ca0086375802195de00865708021908e0086001802195ee008618580218966008625480218d3e00860e38021877a008657980218ad200860b38021824a008654b802184c20caa00dc3a1003715ec014401995c20066423801995ee006618580198966006625480198d3e00665798019926202b200ac479002b003457540118aae0006570800195ca000657c800195ee00061798001801a00065758001973a000655a8001956e0006000801195de00462e6801193a200462bc80118022005657280158dd60056001801595de00564888015803e0056570801593a200562e68015908e005635c8015861e005654b801586fa00563dc80158f5e) (ReplayFast.packedGroup 4 0x2b9c000c00500032be4000c00100072bdc001c00f000711f42d4400195f2000657b80018002000e2328af280030004001c00d15d500060018001800e0006577800195c200064888001952e0006187800180020026185800986a600263dc8110800f001c004cae100131874004c00d15d5001e006800795ca001e18580078006001e57c80078002001e00380099cfe002601d802c800f2bdc003c8c5000f321c003c54f000f3444003c1fb000f189c003c113000f2b94003c881000f0004003cda1000f2224003c15f000f2b84003c847000f2bdc003c30b000f000c003caf9000f067c003caeb000f1bac003c401000f17d4003cd77000f11cc003ce3f000f2bb4003caf3000f3bec003c349000f38ac003c7c3000f002c003cd25000f108c003c87d000f192c003c0f1000f0dc4003c009000f0264003c0af000f077c003c40d000f0cdc003cc9f000f10a4003c037000f0a0c003c015000f001c008c6af1e150026572800995c200265798009801600265758009908e002657b800995f200260cf80098dd600262008009801200462388011800600461858011800200461a9801195d600465798011824a0046381801195f20046576801180260046465801080130c2c004caf70013000c004caf90013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000000080000000000004000008008020000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000000080000000000004000008008020000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000000080000000000004000008008020000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 77, 87, 99, 122, 175, 204, 234, 242] 0x4040000001000000080000000000004000008008020000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
