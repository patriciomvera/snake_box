import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239471865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21e434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f861) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x104a07) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1181dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1722a453889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10f18d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b44682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x73066)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16a2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x10e195) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x1161a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15422815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc59897) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4f01e)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x11719b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x420740c815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2d459895) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6b056)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744c821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102159) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x1622a453889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d459895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x20220430841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10416f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1171a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1d239c728e3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6604c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c63847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e29c4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x79072)) (.fork (leaf 0x1da2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x105147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1de3ac678cb)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197a1e7cb0d0b3e29dc394409d813a17fc58c408988721104044846303dd0b0616482c0877b132c266874a876b05ec2284225962605bc11243998f820e2e47b88f103e10e263318b088707101c1bac52f0a190dce2988ae516250d9e4af836686e30f0c1d4836f86a60d540f0436d869e24f41b3c96303e10d963338b0886c729443a742c1858207821afcb130a5e02a410d435d825a04bc0f7435b95962afc28a43599216243c0f5434f963224e40e6893c85530b0c154434b86520cbc0f743459f9a3f7214ac2951c250d0e14a8e10866b0a54707431f852a383218ec2951c1509061208d288633090469343178482349218ac2411a450c061208d20849f093c68d42ff849e346217ec24f1a2d0bee1278d1485d3093c689425984b233f2173c25919f50b9612c8cf885c7096467b42e184b233d216dc00b19d90b661368c94857b09b464942b584da3242159c26d191d0ac612d8c7284c7098c63142af84c63182132c26518a909ce1328c5284af31141398257186d0ab61398c3285572c1c37e429b960a0a6a037cb0500dd01b6582806c85530eec1d442a78eaa2ebc3a942a58eae1b6c39742a3800e1f9c3e288148533048c58542959c0e0004704427d99fe1b8c68040499616047c024812484e327dc4fc81ea836306c43984057962e0bb402b82f484d331ac63682618bfa2c4212fc61116350966678820519e5093e6878d1103031bdc58981811639090e67f8b651a01090668e82151a3d08c631d8b14820f337466d8caf16be32c2078ccc5020e331a005c00b19ae3314663810d001609ac1368cd701e2321464a8ca7001609b412d8cd701e2336465e8cbf195e32c46518c9304fa320a086cc9916ba326a078ccc7198a31ec5a98c7c80170a54078826d192e09ac644826918f2098c634810d0482090c12782590462002c7ed8fd917f1002e0058c06846308c460a425984be307a127c2591859090e1278c3c84830904626410d84c2316a078c26d04d6096c1318265195632b464c8c9b192a32146438c7b18fa31d46318c55021a095c1218c35186e30c461280f1184504366228c3f18820434138429584da09ac12d8cc1198632bc6588277194e3254643827d98e631ac5a78c6c84ef32c46578c9916b2326a139c273184207cc611427384863092138c67f161509b6645820b191909ae12d826918ed096e135826d04b6095c1218c471892310461a8c37186230940778c2284db099462b426b84c63192134c26904ca098462c426984c6319a132cc4f00063142131cc5d03ea317a130c24104b6312a120c24f048230ea127c259049e30aa12cc25f04b2307212fc25f04c23f647eb8bf684c3002c602425f8462304a12dc24104ae30e2120c24f048230a2127c259049e306a12cc25904b63f5c7ea8bf484b7002c60142598462304212bc2410486309a120c24f04823062127c24f04ae3f547e98bf284af002c600424f8462303a121c241182e090c1278fd11f9e2fba127c00b17f9090e1188c0a848309041218fd31fa22fc2121c00b17fd09066068231960a3022005cb0117f500260048ba3001508b60048ba10015089e0048b9f001508660048b9d0015085e0048b930015001e0048b79001500160028b3b000d08560028b39000d082e0028b37000d000e0028b35000d00060008b33000508160008b31000507d60008b2f000507ce0008b2d000507c65838b03164d07be5828b01164907ae5818b07164507865808b051641077e577800a83bb2abc00541db955a002a0ecc9d50015075e4e9800a83ab274400541d190ce001a0e6c863000d07264308006838f216c00341c590b2001a0e1c8250005070640f8002837f206c00141bd9032000a0d6c817000506ae3898006834f1c3400341a58e16001a0cac709000d064e383800683231c14003418f8da6000a0c6c6d10005062e366800283131b2c00141878c52001a0c2c627000d060e312800682ff188c003417d8c42001a0bbc61f000d059630e800682b7186c00341598bce000a0abc5e3000505562ef80028257176c003411b8bb2001a08bc5d7000d04562e980068223173c003410f8b96001a07bc5c9000d03d62c4800281e7161400140f18b06000a077c581000503b6003857f000903ae003857d0009039e003857b0009039600385790009038e00385770009038600385750009032600185710001031e001856d00010316001856b0001030e0018569000103060048563001502fe2ab8008817b154c00440bb8a7a002205cc53b001102de2788008816b13bc00440b387de0022058c3ed001102be1568004815b0aac00240a18552001204fc2a50009025e134800081230994004408f84c20022046c195000902260c78004810f062c002408582b20002041c0c500090206060800480ff02fc002407d8176001203dc0b9000901e605b800480ef02440004073811a0002035c0870009015e041800480ab01fc002405380fa0012024c079000900ce03b8004806300cc000402f80620002016c02f000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25e44be81f0823312e453c8b16807b059c223403b88ca059c21e403988ca059c21f403788b62da422a402b9b6208d46d94025806e00e45848b0d08fe00f40158039006e2c2401d81f3004a2c7c2a68b17161a29dc58a87e3100a0fb43e9818b0c6607ac43d8a9d14b900965858055004a009c14c81190251055e43c81ea807b00e45868037161200f458a87e302ad048e7cd8f9d09522b0458c403d804e009402a803d024e2c2c0918b5108fa2c4a01ec039161a00ec58b8a77007906f63a98bab0ea100f601c803716122c3401e87e3162900f601e80371612055e58a862f10021f4a01ec03d007200dc5848b0d02ae1d5c58a87e30e55055e01d8b1700722c340f98003007a00dc58484eb16162c543f184290e561d643ae849510de0f7458d884f1242128c479838b02ae2c6c015803b162e00dc58489ab089a112c1eb415782ae06f432e43d782fa256212fc953163505566b28d78805700dc01e8027004a015412f8155024e00ac584803b162e11c401c8b0d0a1211dc00181f314ee0f9c58c83d709161282216c9bf1311094e416893e824f049c585415580722c3401d8b17006e2c2401e80030056009c0f9825314ee13cc2458154837b10b458d8b17093e271441481bd02b607c20abcb1b162e127c22789c50961055658d89c5162e2c3458f8a77161210d424f84f308ba2c54282815702b605540f8882908a607aa282c44f093e2c5c584865f0cba18cc25881eb0dae2c42267c6d7162112ce4a08b18896320a428281bc895f0fd426744a1962e2c244388631117a1984352838a890325645dc8956837b2c6c42781bd12ad113e584842d089e1972129cb1504a61e54589442987b22c2a10ccf8704323e22129c027006e2c2401c8b0d0a12097c01d8055007a00ac01281f30902000c1298b15161a2c5c5848a77161a122c39587590eba2c5c2de84d1100218bc25781f1163621242508aa90966267c4d584b108962cac492850684a72c245868b17161604a41298b150fa618cc53b84288903120458a45098fc62c52283c96b12b112862de84d1100218bc25084af82b605fc35144a183e20e2c424887311dd120601c8b0d00762c5c01b8b09007a000c01580270fc6141c2688481095e2004317899f134626ac1b28b1916361aa4352834d14ee122c39581f10eba2124225895912d62cac00484a08a0f00dc01d803900aa009c012825f03e62c2c0948253161a2c243f187d3162e18cc53b84288a0b05940f844f7961613d6125812888d704a4585425f80722c3401d8b1714ee2c5401381190056097c01b8b09007600e4586803d000607cc3f1846b162113ce3f18b1489e307c4419894087cf127c5868b170bee20cc1f381f10eae1cb21f3c49f162e17dc1f344ef96162d4409143e78be20f9c41981eb0daa07c2235cb1708e217ec2fa8b1908d60f5e1d58b8d074d097e1eb8b14815702ac12f8b0a89db3a7475944eb953a21cc52e44e99e2a085c78b44e7953a299226acfa709a90f5e013802b006e00f401d8039023207cc58b8b0d07ae0e9c1d58b8d16322c2423887e30cbe18cc53b845d07ce062c0f544e5880e1432271cb8f0a2913861fd850e854313ac150449b89363ec226ac49b1f5d13464e48b1a899f148c28b446b8bde11aa25fcb0d0fc6122a259cb17071621cc45e448b961a1cac0d38728885b060c26781f0823310b408c825f1636272401b8b0909162c52258c9ad132a0ea2257cb0907ae12044d683a8885b00e401d8037007a00ac013800303e62c2c05584af096610b45868b17153a12fa216cb1f0a9a2c7c58b8b09086a2c540abcb17161a29dc58487e308ba1cac0d38b091636271424f842d02ae127c2168b1b096221240f885f51621133e58b842d03a222e20abcb1b0bd6055c0f884c19092255a25fca7710e62972259c4af161602ac01c8b0d00762c5c259803d0076009c015803716122c5c58f8039161a153421a8a77000607cc58a849f163627145868b090fc6197c32e845d0e5618cc0d3844f0962213c0f586d7162112ce53b8873153a2972258cb1b12ae06f40f586d7162112be01d8b1700722c3458a879d03e629dc214442d830610b2255ca9d14b911360f98b1b138a00dc01e803b162e00e4586854d16122c543ce8a77161a2c543f1872b0eb21d7422644679eae119c7ac44a99f36149c7ce44a391da2ebc47544a195522bda24fcb1711762f6c45c449b9f56089c7d6449797220eba245cb0b0b7a122a24ac79d0f3607aa245cb0b100218bc34b447788ee2c22244c84f03d5120658487e30c5e197a23fcb150fc6200431787d288fb1e5458a447b963626e44ab4435932a10d20c4c1890e5111e647988f516550f9e1f38b1688ef197c5dd865c88e326b44ca83aa88d72c3458b845d0dae1b6c0f581f110f220a445d445d8e522c32229c6d71621113e58b8187071607c40e688b8889b2c7c58d899f1356112c226884f0f3607aa226cb1b129e24843cd81ea88972b3c56b8b2a8893213c4714447887a2dfc21f4435934626b458c8349075110b60e681f088532a74439827114c9105e6d8822b1b65104e4728bdb11c50f5e58487e307ad0db61b68b18882320043e9440194ee0ffe54e83fd90e629721f7c2270a8102ae0558b130c262c6a1f6cb0d0fc60f3a1f4c511163d0f9e437882d11750f5e58489950c72) (ReplayFast.packedGroup 6 0xbf418a85391c590c5629f8e3a85fb14f472442fb85f60bf429c8e2a85fb14fc71c42fb8a7a391a14ac29505f6154c6fb42fb8a823812171c34305c6154c6fa42e38a82380a159c3350566154c6f942b38a823802157c31f055e154c6f842af8a8237fa156c2ad062e034468382fc855b34ac698427384e60c5417d82e31a0909ce6958d2e84d30acc2988269055e09cc15685428b4316840268b0885d73be41e28ef681f7271458d40f9962e2c2402580fb01f20bac5a5849e8bab14bc58e415d840a06840ba815c8ac70efc2b143ed94ee0ff21eec5d507ba0fb22eac9810759174e10283f902c60572283cb0d0eb6141a049c1f5019602a404944f383e613ca01ec465007909be000827907ee09ba2e8c54d14b90a961528b0c87070e0c58f45cf8eca07dc66e8cdb0d5e1ab42ac814916111456584866117660d92288cb1f0a2a2e44288418983122c32277c4ef024d173628a8b1e8a1b143458f45178a2e2c7a228c4511639172e3988b0c86d70dac58c45c98002209a2aac00510d908b6116855481fb03f458445c78cbe2c222e2c65d1611170e105862a8b7f24fc58c45ad92ae2c6a2d4c9511635169e4ac8b1a8b4b24ec58c4591800209ba2c6c93d1631162e4618b1687e308140ae4217842e0fc22c4c1f5012504060808b088b0f03e4584458581f62c2207fc0ff16110bb61768b16806b07cc01a445b85d62c5a22cc45b1639115e22c8b1c84cf115c58e41b7836e2c32045c003011506ce0d98b0c837306e458641bb83762c3210fc21f162508861108b12843b08745894007800e099a111c22316250bd617a8b1685e70bcc58b42ef85de2c5a2c1c72d161916063978b0c8aff1ca4586457d91762c5a2bdc22d15e115ae45f8b168abf255458d450f929e2c6a090c1211615047e08f8b0a88df143c58f44698d3a2c2a172c69716150b4e34c8b0a856b1a6c58542658fa62c52004c0090abd0436234846f1651013e5868a770e590136027804d162e169458640d185ca03446728ce719ba336c083810d01a233940838cdb19ba339c3568cc7199632d41328c990462326a086cb09026a33146658cb504ca326406b8c9a81a315ac15a8cc7198a043415a8cc505a615ac0688265196e3274159853104d20abc1398543055a30bc5a08c3085a70ad4662856b161232c465a80d104c904366578cb5021a0992068cc9901a2326a0dac1b516190b3616682d303c115e606d80d903c115de1e4898d075515d66af875f1ac104960928b0a8ae707cc43a85bb0b1515c603581ee8adf29845ee8a588a87150c62142b5856a333a091c1231f4115b60918f9e8ad70ad4668426984d231ba298c53118fd15a658c8837134a24e22b3c8bd162d159626b84c31651158e58c83c307922c5c41b8940866339e41988e7a8ac336c43df8db28abb3b344b28ece8ab72c5c17680ad05dd15663b681fb03e2155e00281ee8aa737b41218dea8aa336fc6e08db11b6636945bb8d9c8a8f39e447c8e7a8a0b0e9c5ab83b085e30bc458b44cd899a2c7222ac17b08b10dd658b82f5167e0bc216dcb130446086c22c807d08510af61c5850503e10ac654e844b14b109de4b0895d165509b658d895710ae0412135c90d1222096e1ba8b1e84b309fc231843c849f17ec2ff8b0902022cfc07e4243962a2012120c60f0d2d041622a8b1c81e307cc2c540dd96362c7422c84510142215c14d400b8486151c120824f04c6343412c82bd0562002c12d826b04da33b466d8cef193209dc0788c9b1932337466d8c6b18da03743268b0881e331cc64380f11936326466e8cdb18f631f4082866b161503c664a8c83192632a465e80f119a50ac61588ca305b6041c65c42bd85b6041c15e8cbd19aa002c67745479a5634d2121cd491a8e151c69b82431a71151e1318d0905fe0c64173cd2b1a65098e1738547056a335413182bd197d151e67582b5199e33146638ce919ba2d8466d42b584c632ec65c827704cb095c64f426384ae0ac46524257856a151c2a8826304ca150c12b455184d231c22a3c5311901150e61f85c1188115066fc80071bf514fe71980051c6914f6720853d1c820b1c721453d962e21dc72144d189a22c2c78383dd1e11134678384d11e1114967b981191ee9048e0918f9d0a4a3e6a091c123163d14ee7de822d1f7d0b667e280091f8d0af61588ca905b214c41358c8485630af429d8269056114ee2988c8284d331ac5888c6d04d2027458445399636389442b8e268437086c589453198f602ac63e452d99b6337436086bb03e114867398e871d1239e473d8e6d17163992289c5930cbd14260f8820b03dd141e2cc87308a0b20cc46144f38c5a164c2c544eb90e629bc52f433f867e23e458b446d9eae11b47ac41878e9e064c09581f082fb2c2c0be81870d3112e625087c308f112c649b8b1889531ec458841fd83fa2ca20c9c74b03261d3a250c7c70f960e2a24fc341067207ba24ac80b0de21d2a245cb170976015a155c74b0e9e06040c982aa88fb144c58f447790021a5a238c9e313ca07aa229c72b1619069e43983c3162d06460c881a70e99113e585869b02ca113635381f08897221444581ea888f033c585442988c611940f743ed89a22c2a1f3cb19127a2f4c49f416596161a6c0b2869687af24e458c42358a460fec28c418b94ee29ec14182ec8253))) (q (ReplayFast.packedGroup 6 0x35a42ba410784ae041c139442b8856115a38bc345009a09a238ace591cd91c4e6af87751ac107b66af81ed1ac11c46369870f91ee1ac2386cb1d020a2e0422b470b8b7a2c6c4e1868b0e13258c303855e8e0f3ce47a5428996320a1458082888e0b0b9c18c47039abe1db46b047019b0e363a354c8f70d511bfe4fb86fe82533b340948ece830712cc0c183d68dff20b42e446fd85a20b2c0f046fb91ce2f5447446f98b66239a37bcd5f0eca358237acb1d1e8e119c3208f4f1ebe1b0a379ce15050e385a304c60916351bc677b83d11df11bbe70a82851c2d1afe23086be8ddb36c43e48db28b1720b42c546e786ba1612372c5bd1615053e04e85fb0b0d052666e8cdb0292053c0f746df88e213aa2c4cec51db5025604a85888db33b6c77746d581ca0384088818680cf019c33946098c120d9c2af40b5816a2ca2369c38b03e21b4642488ec8c132c6c5dc86090b4d1b3e1df83a8822b15fc08a85808d9b29ac53a8b2a809f013c365cbbd08a51b2679e86c79e9e3d7a362c3d90a091b0e2fe85f5093615b417384d506311afe22f8b288d7b213c41789e30b911ae60c084508d431a8458e46b7875a2e1c1d446b39b1e3692358c6a717aa1aaa354cb170b3a1aa2355c5b5153a23a2354ca770ad7159c5e8856a8d4f16d454e88e68b2f165c0f546a188be131422b469f9616270c34f45a796360d9c0f888490b4d1a7e585860f0b7a0b9234ec59d0ace04ac22944f196320db41b385f909e11a6e1b381f1106616fa234cb0b0d4a181c2344699963220dc56483d68a4f2b2c2938b188d2f2c6456485688d2b034c06a81e08d27020c04080fe8d232c5c256804b05d9077610f8b670441076e07881ea83b308040ff865c82a7076459581db03ba29720a8c15302a22ca2347c59501e11a360ce81e08d17238c47381c7030d1a262cb80f087f30fe41fb81e0881f27ec58f840f16391a0e54e8a588cfb0bbc5be82f28c972c642f98ac9163220dc32542bd857a2c5a130c261161119de122824d165119ce01f80d5033200d2257c4af163d19c6100866f83fe07820bac17507e119ae206840b03c1199e0d98b6d036919960f281e903dd198e58b8283096e0bb2330c4050cbf148c28c4037806e2c721e8c3d1134a2c6232ec2d505ae078232cc84f0b910a161428839162d192e58c898d07ad180e5848101169a16122f8c17908a117be04d80fc8bd73cd47a6431f9e523bf418f45e99da63b9a29cc5391d85179e7538ec28bcb3a9c75e45e39cfe3a52157c2af1cd1178672a8e688a833954737453d8a8214f22efcdb71b9517766db8dd08bb7362c6d045d99b16369a284c5091af10b861708d568baf34f46ab455985c235422a9cd3d1aa113a627485530be23caa274c4e91e6d154e2a9831f0bde3bfa2a9c5530bd63ba22a9c53f0bd23b5229fc5390bce3afa29cc5390bca3aa229cc31d0bc63a5a18ec2fb0aa63a0217dc2af0a7e39aa157c539055e0bec18e8e1c8a7314e472b42af8a9e0abc2f08de28a9f150c2ef8dcc8a8714ec2ee8db88a7714dc2ed8da28a6f14dc2ec8d8c8a6f14242eb8d7a8a130c042a18d6686030b841808d5285c308641708d3e87c303ec1f04341868223ec48283390a1114963b281f70ab10dee406864a84bb2bb4380407584ba01d214fc537053d0ba62a7837a8517153c14542398a9e08e212bc2570c0509ce12b8ccb04e614ec671421984ae0ba42928ccc8247086409145ff843217fa2fec5fd0bfd19467aa8f648c9f3d4c7b2464d9eaa3d8a320cf531ec518ee7988f428c6f3cc47a0462b9de60d0a314cecb1dc1189e7648ee08c4b3b2c76f46239d923b7a310ce9d1d69187e73a8e8a8c3b39dc745461b9cee3a3230cc3171cc10a566eb82948c2f376414a46159b5e370a309cdaf1b8918466c08d968c1b360c6cc400b801635ca302c00b1ae1180e66582e884af180c12b8ca08c07327465b42d99f6a0b6218ccfb305b10bfe7da8fb885cf3ecc7dc40d181a2356a156c0d11ab1002e068800b1ab9098e1568d4081a3180c173831905fe03441318d0a8c070ab46a24601855a350a16ccfb705b1126e7d4849a82473e6409145ff9f2e048a2b6cf930ad908667b882188bfb3dbc10c45319eda14c22facf6b0a6113a62f88f2686873c141a143359e060cd2268cf0109d2134478744e989d23c722f8c5ef0be23bec2688f0a8be313a478c45ef9dca17ae76885e99d76179e75285e59d26178e73e85539cce14fe29c8e52862f388c18b43159c420c5217ece1f05f914f670d82fa8a730c7429e853f1c3214e4714453f8a7e38da29ec53d1c890a566f4829485c7379c17142b39bca0aca2a0cde1055d0c762f0831d0a82377c2a98dee8a8315046fe45e19b92177e6da85dd9b3e176e6c485d99aee175e6b185439a9e0c061708d3a85d3338413942e18a76150c18082e91a06337c17045439a5634b229dccc90a4b32746594269986209a21a2cc2f04d10b661a282d90a763f0a16cc2d91f950d161a285250a763f02292c2d91f91086610c8f850a4a3dea10cc2191f1d14c62988f830a4a3de2298c2191f190d0e1a184d11e250d0e2748f20866b0cd42688f10866b13a478f431f863e1344786431f89d23c6a18bc317063e14e4718431f8a7e38fa18bc53d1c990c5618a83170a7238ba18bc53f1c790c5629e8e4a85fb) (q (ReplayFast.packedGroup 6 0x152e18a8e5c89a313442a543359de20cd20d8c5a1036114d658d8ae50a6a2c4a11fc5c916221fbc11f8b088b932c343f68b10802b005442240c9819217221a3c2cb068e1cc23a1c0cd0e851bfe43d86fe8d7b21ec35e4455963a14bc22a47a791021e9a2acc063104511ce47d849f120a1562236cf571eb211b4239479f8f3e2c622b5c56b162d19f633e8b1684af095c2ebc6010bad17be2f78b0890b32c2c053812490ab224444781ea839329dc0e4485393862c2a1f5c59103c101d603a83ea90a3101c58e448189022c6a426c1f303d5212e7778334908f16f43a548458cd61cba420c7fb0d1520fe2cf85a105d920f658685930de11e9e2db87a690770cb417a483980ca049a417cac70af5100e201840503c1198632f8661080607823fcc7f9162108c61ec83b281af035c1188b0890532c2c0928b45024d209e1758636904b394472c4823819a066439f48219022204c594481f86021ec40aa81ed1a950dde1bb8b1b0aba2c6240ec9911631206e5858125168e11aa40cced70d5b152c77584d0827304e43568b0a83bb077458942d38eb60b4a1bbcecd06ee3b3a40bc021003e337466d814902722c243bd8b0a902b113435146d99d8a1b6419a48139cf20cfc73d45c988e220c42e448119cf639e419e880f8a8e2c5a2f4ce79171639ea18fc5e9063d203648f8b1a90132c541328243179a08820abc87f02ad1b464dc86d0900f2c2c4df82e4900b26fc4c889888d7704d435d8b088a4f149c58847ff963a11940b9870c81fb03f458447f9978e12a2163c2c710ee2c5a0a3c6bf028e053421447f79626366c2b087f39b4a36ea3bccb0d0b3e1de2361cb0919621b0a364c5f50a661b223f5c9b91635105e01584171651028622880a108ad1f9648c891d03d504360988133021a0d722a8cdc10aa2366c6d247e18b761f662c980f088e711cc594441188222c52371cdb10f4636ca0b4c1690dc62c323ebcedb1ebe3bbc7a783350fab14cc79e47d382f21c323e7c5f703e11f2e58e84cb08ad1f1e323864503d51f1608f8b550241017e02f84ee84c31f742fd85c6813b027413041b5961a12b402581b484a72c644c682528f87000c0f847bd9626088c5a8821e8f770f2c38b47398f122c52154c54d055107ee7328e831d0a151c72885e080ff161c03f858483ef357c6b081f703f607ba226c6a508991c5e58b8283094a0bb2043c1b5010e06da15ac5bd05691bd6098813316511bc658686e114e215fa270cb1f0a461382361c10704321d24662462b8c7e16e434444118c8610422acc21503e1142658c87390b4909f613e8d4b16121c5c658855902aa1d7c2844345868a1bd2274c3450d850bae175862a863f1bc4175831e84d309f437882eb04d21bbc2748f4c89a30bac268460184fa180229ec6ef0a790bf637782fc8a8709f413485431ba10c5637783148c331bbc30c42ad84fa0ab2131c27d04c50b86134827d05c1034613e80d085f709f4377826905f50abe134827d0dde0aba29dc27d04d214ea29fc2690dde09f429f431d84d209f4377831d1d291ed6134827d0ab1153e13e82690a9d1ece134827d0a86372a3d8c27d04d21422180c27d04d20c0210cc27d04d20862083c27d04d2041a29bc27d04d214dc6d3461180161842306c00b0c1914e613e86ef04d214e22fec3450bf9048e1a281228bff0d142ff4531868a14c22fac3450be918ee378863a8c6f1bc431b433585d60cd21a1c2eb1dea0d0a2a5c6f11e5914ce3788f2e850f18cc31a81ea850b0a141438b1884a314cc26383db04a2152c00447af82f20fc23d5c17b04451ea641683d68f4f18b4347479b8aa236146c74507961a141c2cc875b0f351e8e3e687c903e11e861968217165103f607f8b3d01f91e7e2d28bd10b191e7658580cf02491e6e5df84528f3339e41a08e7a8f2f2c5c020867c813b02745884795857e0b140f046d5953a1b543554781962217e43e584a88ef733743568cda8ef31fa42bf475d9eae1d747ac477584d209f418081550ae90cb6195832d16511c264dc89888b571c2458d458f8b56163c0784651866239b47278e5882ff0d147a8817f0ca217fc2fa8773893615b426a87748c0b21bc43a81ea801709f430287791a961bcc3b9800a8ef30ab400546f383da34da378cf23081e3c9213eccff1a021bc413e8b108de305a458643459efe2a72134c6f104d216841a246f1961a1bc413487171612168c1a246f1962e0d1402882688ddf1bbc3798b1885d73be477b877705d61bc458b4777879a2c223bacfbb05b11dce13180d08d371a6c58c4771899212723afc5751a7107462648450839b1bac3b28752838f071c0e885ac838b07340e285ac8ebb293c52681f089bb13742658a5c8e9b23a40c9838a8e93337409a8cda809f2c343ad804e8e87019439f474195ba2b9428b42978b221cbc14b8a9d11c51cfe01f80348e772c6414285fb07ad1ce65d984b2889f2c2c0f885b3089d1cde54e85bd0d15016e012805b00691cd6265849c8e6309ec3974567953a16f447141c98ace07242be472f852616421e6c72f135a0f3458b472f93522c62396c04300691cae0ca874c8e531d5c37582a68e4f1334473471b8a5e146238ccb0d0eae1b6c1528ba90b950296052809485a71d5c0f8417f9ebe3d842338f451e95056e0bf815b05a509ce7a58f5a84af) (ReplayFast.packedGroup 6 0x9f646d891d04f913a648e88db0ee90d164938344869b249c2744269869a247446d863b04d1178e1a685e28a87236c48e85428c430d3431044ed869a13b2170c8db05c10abe46d891d055d14ee46d891d0a7514fe1a6891d11b618ec29f47b591b61ed22a7c8db123a153a3d9c8db123a1eca3d8c8db123a1ec2180c8db0601041e46d810682ab24740aa4537923a236c29b4611923a1842005c91d001636046cc4539869a247446d863b0a71126e493849a89ab249c26a4935869a3a62499c91d1afd23d648e8d7c914f0d3474d483b8b8213ba2b9c5950ae5139e53789e110e6139a34cc699162e23d417a46999346168c2e3467993461a6205cc0b9097a2c72227c887089d19d633a867911c502e605c8b130efe2c42226c38b0df502e658f848f01720d5c4318383163903264e185b911c502e641d80c901721134588483b96261dfc58847a9840a0dba25cc4410886145a1ccc4b9073211e230ac059006911be58f851716ea11ba226c78511a20a1c2ca857282d718bc226866881731ea458d80c9163e2c5c41d8b11091a121c24884931556218c3c3878511a20a1c45381f306de248c0b183f1030205ac48980b90b761f841a086150ea21d940dc4309861213ba41dc83b163924c61d48b5b076123d61e688f4914f0c2c05c483b891e1234431825a8f53032444588d1162110d61e0883a8243029c090437d879a0bb2031c04300c5032658e8b1b098e13244318885018e123424384910926123c555884f019200ec234837d16261dfc588437d961624640008b1f070614bc58885cd06b617ec28d86e706de15e41be84350f510df65858b1700861cb417682f1114e0df41e0849f026f091c09b88588d231e8c0b484a888d3270c2b3444f932218e438440ef961618bc4e18469089d02e60f582870b7603bc0ed40b5887a02d421c80b908790c7658b83c30d210bee48e834d11b60bec2f1892906391dce49385ff0ee524b62de8a9d0e9d17762ee82b2913b2c2c55584c9099626fc2de8887100205b60b2889c82bf05b40af83f092572c5c25b845a88a3103c22849298bd23992493cb1d1f4614d47d2434d9d1e0d347478b1b12223a421a6cb19069a3a42306c91d1afe1832492cdab0aa11efe1c48ba706c903ce3df8233162503be2ca80f301de2c5c30a84b705e1248e0b1817492432c6448489910b19247e58c883311a524764318d748f372c4c6ce8da90f35246658f8523069211ba489c0c50b761b0a23ecb1f08fa1432483c3c311bd240e2bc8b0a92031f547a748ff94ee297a346c19f0d1923f62ef853c80a316840288b0c91eb01442e348f391b615d458681f7102e207a477cdb1045e36ca472c2331b0a36cc6c787f291c30f6406783aa91bf0f6406783ae91bb236c5858cc70e920c02464c63911911b0e22586fa874f0d5c1d3421991b6086436148db9932035c64d48d99b2236943f3486390c62c5246bc5bd138623ba46ac54b1ce1234e58c89a30bf612c2270c52307f613845ba851690f721ec44081ea88fb2e5c23e48d18f0a1e1c0f542198432041c3bd8cc6919b2c644c684b291931f8c13248c38682128a460c1a103460dba45fc19f033a0dba02ac05500d60bc2019c05300660bc21e0c3b7078122f63c48b14917739e424f8e7a91733a1c2908e791cf6222472c88fb0dc622c61598dbb1b9d22ae73c84731cf522a6189830b05e10c362e0830d11c5229e2e0806511d1228658c85fb11411b9e0bc85d2856718ec159453d8c7614f2171c63b05c5185e31d8616852b18ec14a42fb8c760bea157c63b055d0c7631d831c810f2c2404386e691432c6455f83d6900b18c4402472789921c9a031c0db00c600d244ec9bf0d15226e58480450c05225e2ae8eb88e0336fc2a885610e0119be58b838b057a16742b540778a5e145c2e680770cdd22563d18b108efb357c3be8d6091232c6c424895f0901223e3768b10911b16f44008192911339e44828e7a8fcf36f46c285da8d3f1a7c4058b0a82d305a458845ab81ca03ac34d45a78b56169a3e7c5b50eb61d3a3acc75916311ad63ab8b190eb61ad4169421f8156087a305c60b05c91d663e7836c8ddf2c644af86ee83a3074458e41b182d21f9c3ac81b09037029c40d478f8f1a1e3c0f5487f9e7209ca43ccb1d09b60ed231dcddd047e376a068c63b01a221dc6aa40d181a235b243bcd5f1ac22dcc6a5486f8c6a1a3a436c789162121ae2a686cf86921b3a35ac5f706d91abe35786b503e121a642785b903d513963bf87890f162c4c58f852f069215342724867961a1f6c37848658fda0a4c47143b5963a14bc1da4743833e1d0a431c78b1621218631e863f03d516a658d850f17c216a242fc0fb13720ec242ec013001e2c74335852f02f2041242dcec51e9e3b6c42587d490af34e42eb8b0d1ad235ac0f68d4b0aa521162c6879f106b0f1458b48239dae3b642ae8eb90bc91b7654e8a648b032c343ab86dd0b011fbe4278b1a8fdb215c58d461581e21a3c30a4731924a2c6a377c8350a1118de22587e087830f04594461580a22c5a309c6150c2636c46d98da91b3a2ddc6cd453395922c4216dc2db16390bae175853286870d0c29942fd868618da159c2b305f90ab61568d6c8c7703446b745338a6618ea268c5331e7d0c5e2688ed31dd90c5618a86ef062e398a2e4c3151cbd)))) (q (q (ReplayFast.packedGroup 6 0x35840fb820b0ec90d363eb834c888b1f547c884448a033ce4249cec1103112166e782b2890705546c88da4888b3d3c7af85f50ee50bce1798b16886b2c5c15c843485e70bd45a182f28873153c29e43f18c821f54363834c8713120c24281ee857b0e2c15e41c586ce1b4c0f8838b17aa20cc2aa40778ff61ca200bc0271612124400b831d1619005e58a80271612121c248861507120c7403b8b110fb6005c0e2804d09c1005e58e84c9004e2c24243849106ea221c58d89b902c22c543fd8b13091a124c2478b1106ea2c5c270804110c61e241f8801706dd058648286a680ef009c5848b15163a132c1c48887163626e458887db15561f3c30a848709220dd458b848d0926123c27085a1008207143c48077163626e44318b110992005c3bf8b1280ef0dbc43183f0802f005c03b872b0846058446187ed10b90fc628683830a6a18245894389891e12442438027161218541c480cf0d6a2c5c1e1893109c2168418e8b1d162a1234249843914aa2c443ed88670afe05a41f84439963a132458a8b17004e2c241e18491091e0e2406783ab01f6121c30a86b5126213842d0831d16360dd4246849316221f6c43381c507e205841a088c30e4e213c2dd88d087e310e421e8501088a0fc230acb15163e1e245884389962e009c5848491090e2c7458a878309c201042658b0b1002132455587cf111a12342478b1b02ee1f1455c87e1110a1f0443183890f5218523f0cb0b138616f440085670d16213c3e081648f8b2c5412b8b108f83035c43082050d691e0e585864311391b4647d86d08f03190c4df86d4836f08ec0db40f190c207ac2dc80f0894307fc491439989420e6236ac98d10fa2622366cac715862caa074c0e906dd1ad658b84e100820dc231bc8610c1518363c381ea8c1720045e482648b9708141c445c5855e0bec2f185a78662393a1c4cb0b071216f44e1860a8b3317842f1456d92c61e7a270cb1707860bb21b2c7c5161503a603284ef01d200d212bc789163d05661ae84ee817303ec41d4027804e2c4458a8635163602e448588d08173218c58a8b110efe12341b280b9161a009c2478b1f162a18bc58d8b1d0992056448c8487162224742338f33198e041c69b84cb1a96154c2ba815504c6034430689331b0a364c309825711ea363c49286171f22367446c85db1baa0b8c18a8ea11cca2c6c31c8ee30c6618d458887d10f0a23446e3844b109e373c36a82b30b923d1c738861b09da0a9c29e85df0dda1b8c1b3882b0a11117658f834909c1110e1e183aa81e736c40798db282b3056458843c181f616b21b2cb110f122c52153cb1b1d6e15742b6426d82821712013c027162206c63c48b14830b2c34538858082ef2c6c4e185a6804f02e458680270fc62c52013c863004d046e0618636804f2c7458885fb163e02e4586848d090e1244249848f0992009c4a9891d12321fe40b486db0dae10f4232844508860fc4286836f06ae07cc58d811b0f060f344d1895503d6112c17a845d162d009e05c84c916222c7c24684870922123c589852f070617341ad8357171e2c6c08d83cd13460bd40138951120a2954358402781722c445868491090e253c2478b1307062c7c246852f06b60d5c2e68b8f1636046c1e6883f038a268c58b805705da269c4ce89570bf6124c0138a5514d61f841b38509054e07c41058429087a05a40d884a90f0205dc0c28b2b06ca270402083c104d9117642788c2878305e41b742a79056087e4688b14838b2c343ab86db0b95009e4d18b17079a015c17a82ed161a20fc58f8b130a5e173428f852b07062c6c5c7835706b6131c25e82a508a611741b381690a1210f43d7872b088a10a44aa802704160f041698229043e071208dc0b9161a132c2648b110bf60d3c2c686b512ba258408d8b0d16220a9436d84a9032a1f0415386cd10062c5208dc36d0b3225443348a5502361ac24abcb0d0bf629c42c085070de20d9c422883e92ab0f3407d89c310be250c58580db06dd254e5888ac90dc21fe24a7c94f16292546586875b0b32114a4a7c44f1635253631188268edb352c3b6494b87aa0edc1d5494786ce16b22e3c9910b8d1db63da876c82b3056431a878508e223442258658928b16ec0784943879a26441d54659906219624a0c5310ee519e62fd86788adb188c2b6893f904e190249ec0f303dd1efe537887314c91db60aa875f0c75113e484844e8adb399472d85211cda229c0fd8eaf0ad91d963b2876d03e10df61be87bf162d24ee42a89bd131106362de880113861d2c345818d089515b676289351db63aac2b6438988960e2230ac25b0c2920166d88dba822f043c08b874e8e572c7c1c187af06dd185658d856b8d3e2c4a15ec56b0b360af228ac20b03e106ae44388048323064425481ab0e550df628a805106f90e262de89c302ca1cda1bec7bf06fa0e22012c0250c2924e615785e2926f043c2e2492791d22eb4476468f8b721a3a48ec52706b6110c22048f391f607c205cc0b9162914a658f851b0a52145a355c11b0d551c1622587368adb3b044258ed70faa1ab47a78f391ebe3d2c2ff8f5b093614c438284d58ada13521e0c3c1165202c41d5452b963e146c29585cc91b7146c28f8b28903f149c564843881732c443c480b880df17040374775923a23ca31dc91d11b6207a0bfc92702fd) (q (ReplayFast.packedGroup 6 0x1c0c73c8e7b104204dc24f413f962225fc5558b15127e04fc445888511a104fe3418863117a2c3458b84b70fc22c741fa8b110bf62c543ee8875162614bc28885270a4622a41e283d7037e0e245868b17096e1f846578b91162a2c6c22783b7198e2c2c43a8d9d1a72098c0688b1d1b0a364c6d48b131b8e151472880bf082e36fc415854b04da0c0466e8cdb027e0502136cb1d07ea21d4589852f0a22148c7508e511b8e34e413180d100162c3458d8b15162236146c9861309361f742fd8b17096e2e4422783b70a3609b47328e710c3613b43f08cc7020e175c7718d9d0aba3d9c42987751b1e23642ed8da5090a22e472c837e91532c3458e887516262c5458887dd0bf62c5c25b8b911636113c1db83f50a5e144428d826d1cca148c75087e1195e34e466381070bae2c2c7718e511b8e098c068800b1b0a364c309849b1b3a36a42a2855d1ece02fc1798057016e050420b863b060236fc2ed88531056363c46c854b1b4a12147388e590c3622e4276837e8f072c4c125835e8e0739946c28d9d10a61e6c6c7882b1b4a152c7388e870e0636746c28d8f1b4a399428084851cb239b4394868f1e8d1c0e6d88dbb090a3d1c72c883f0d1d14066ce8b130e0623943f3437f9f222c5c25b87e107ea3ccc2fd87dd162614bc6e385451ca21444293851b0a463a8447a8625104e09b47328e6d0f063ccc72880bf06fe0bcc75b80b71d8a105c76d88fd109617843ea89350a011e0e24b83d7037e15941c4c0b707121e141434565962602fc20b88fd0bc224d43478f4684db1f845858545162e1e0c19288a90aca125c277805104d924fe3e0888b110a23421dbcb17076e0ebc05882f2914f039c070875890eb2c543bf8b108f072c5c15c830506fe0bca0a1c7831abd050666e8cdb102e050c0a0896e8d1f119c79989330d1e189449f472f9abe1d946b0468f88ce3e442fe82ff05b213542fa8f5f1e9e1f544258edb1d6e3b12316c3530e5d125e4c884968c2f21d4316868e862b185c18a4295852a0c5230cc6170c31126e14a861885ff126c17f42e789360b9a310c8a70c4124ce4538eb091eb229c75742ad855a24ca068c0d112650b8e6ea82e290a735ac47a437d86fa2c2215ec2bd162d18de31b8b14875b263407d89a513460eb458480cf10a526de3bf8b1492ff25fc58a472b90e61caa489c77f1629182e3058b148cb3242c32c411b818a046a061c0c3122516ae07685aa802b004400a498f87e6066c2538734922f103c4fe44a18efe2c52202c405094108b62a2822c8cf319e458c43f78efe2c521a3c3f7068d18ae43a862a8dff245c37f406d8b8201b214dc7ed053514f6022812f03d201740454311931e14f205acb0b07b22aac16383110dfa29742778163023204c409980b4936b0efc34b49ad9616270c2de88d7111a05941c549ab819218324d4c98d0e111e7658586f50f39017e585812f00bd04d658589a3135204d249eccdd19b624f40a441358b2a21bc33485c1026a13ba4d4c5fb16211ade1a483bf0d6d0ce658489a304c21654468428d9db63adc76241b3851a164207ccb0d12562c5c19c84b700fe03e433281670365269e1118063858a018a4b6c1ff04021e52483c199032e07823d9c7b30a791a6615c83c3120e100e5c888e080c7066403143898d322c2209cc3891ead048658581390241088e1aa840280fb086c03e8222892f0f1424b894288070dbc20184a08d331a6417845439b76177209bc137161501564b688d8806700cc02a84ee8567150c159426184c22c224cfc5270881215e10c885711ea34e458688d91b7618ec20b8cdd0286336a4cec9bd0da9266e4b185be932f05542ec49938bb614d40aa498f9b0a1eca49dc9650f3d18c64c886311275262e586841b084606ee0dd8b3d0371261642b88f4926b3a1449a49839e7213440bf4981911a16f431b8341038223a24bfc62f0c150d163ea834492fb027407e49598d7e25624bcc3f504ad25c6099896f87ea236c044496d929e36ea4b5c3c305ed25a63ca872c92cf0f0c02588ad1166053c1eb495b866e0cec0f7495991b61102472c155000a23940fb495799ba04fc66d45cf82aa173c6b0444188822d8c21d44b58a4e148c1eb422d896a147c1e3823d0459248e0cb892292ab012c25b83c30f2a0bda4a9cabf163d253e2b08d9c8b9f34e42e78b0c927b00143574195832a12a2479cdb11b6608bc49e44a1832e1282461c24b023d1c0e6ce8dbb0fce1c0c37145df8a7a177c119cdb11b661b8c119822f0aad1b1e53086c70f81079e44387c0836f079c0db47a989a23d3a21ec5350a7510de21e8b97086d1dd66578d390f5205540028774913b1bdc3cc485d9cf239ec44488f28e071c0c0aa45e99e9e0cd43ea41fb926a17a40fd483f9cda1ca2280ceab0a0205fa41dc5270a21074e0e98d4a8297052c0a345cf82aa18ec2e78d5e9057374c17147f98c5e09923f0cb17009613823e2cd6911e90be617c82ec8f8329745f48a588f5332bc5848d39161a055431d86f70a591e0e2928d608e570b1c27047299d0624d217cc2f908b51b1e163811909c11ad62a981548afb0134025857c857b268c15e438987123d621a6ce870c46229c4138eaf0c823b141a646a782aa364230ac801108d18260aa85da8b43178445585e28aab396c736454f9d0624d475545359abe) (ReplayFast.packedGroup 6 0x7dc6638525000a16f44e186070c5e200440a415199ba054466d430b8f0a2c42179ced70bd23d7a0dac729126a22242f086e311f9063658a8aab16221f04442888b11a100ee247803a82ff04042c28603013a1a5a090cb0906c20da428e86f501f902fe11d81b480772c545888789007502d642786fe80cb3b1c76d403b807601942a38e650242393c6e38d3904c603440058b1d031a02d45898d851b26184c24d861f0a5e36744398b1107ea2c5458d855d15563d9c58683390a463a84276837d03da02fc3c089c31dc63d1c0bf8b91134617ec30b82f282ff32c410c85d70f8a1e6c6c7882b1b4a152c7388e870d1e1ca47368e59090a36ec6d88db30dda1f3438840bf816a2c4c0c68b0d162a00ec0908e4f1622019458e833909fa0df420284c503da2da42a38e651b8e34e413180d1001636146c986130936187c2918ea109da146c4398aab1f2236745c8854508ce0fd47998b1b0aba3d9c05f8b0b198e092c3c181071d6e175c31187c50f36363c4158da50a9639c474388f51d8a3b6c17e817f1f223ccc2278ee310961f5432685fd05fe0b6426a85f51ebe3d3c7a3417f961232c406786f510ae121472c8e6d0e523aac7608ed7066a1f540bf8f390d5a3b8c1cb83a313720a642ac830b0b8221940f0437d8a8e39946e38d3904c603440058d851b26184c24d861f0a463a84276852710e62aac2b78f911b3a2c747998b1b0aba3d9c5868d4b066e1c3c6aa8b0b198e041c2a988530f3620ac2a58e711d0e23d4312837d0aba113c771870286fb2c2465887490eda23642428e591cda1ca47558ec71db60bf41bf86f70dda14e429f837c86ff13c44c68ee30d1e3d1a1beced7062e0cd44c14339963a0fd405a8b130a5e2e4443183e8866f200423485bd109e1d2c0c78636861715641f541358f8e26a2086c7ed006d02d658a877f162101965888b150f1204847278dc71a72098c0688b1d09b6352c6aa8b0d16362c5401d818d162204d465882190aa6214c6ca83370f3620ac2a58b130a5e3674005861309362c242618b910a8a119c799855d1ece02fc7c88d851b1e3694032860b0c86035c7718f47016a13f4291810d1d423d1c3218ee309b6200455586850e9606043de8501090a396473985210c36188447a8625104e19042fe82ff05b213542fa8f5f1e9e1f544258edb1d6e3b12086ccc50b9e1f9c2ed84851cb239cc290861b0c421a3c18588fd082e0f4c1dc8313075d02d62978b9107ea218c1f44065866e2c745868b1500760634588813516262c242618545017e2c2c1ec80cf00ca146c37a832509dd019658580cf07b214bc5c08b910a8a0fd405f844107d2119408681ff040213bc05a806507d50cde58a877f162107e66af81f91ac10c2e2a085470e5104d65c883f513461f742fd897f0efe2c2c58983d90a5e1e2443982f3061618d40678134861717ec4d182f3018e18d419c418d831a00ea184c6451351063655588730f81048601d8b1516362c74586812100762aac537887314b904865888aab02420fd45888aab134621b42fd887314ba22b40c68b130a5e12d44318510824321cc52e88a302421bec184877f16210c2658983090f0e249c3c2886886132e442a280bf16162c24067852f115a22cc1e18b11096e0fd4431878907d2149c29184b512ce027411d80fd0126051c07c8437016e058c4aa43059626018c0f082f984021e0a179c86311a20fa441684b482432c241e1804b162212dc5c880bf05720bdc182877f16260484305864301ae0eba0e9cb0b01ae182a0c6c77f16210506293808882432c2c1ec82b9098612dc02583c301f2033c18482f681f304b4098812f12e102ce4c688cd01032ed42df403b96222c3458b81211612012c58a8aab163a2c6c05f854517220f0c0a080f9161a2c7458a812116122c440a08b1707862e440258aab163602fc067803b02422c245868b1700962aac3e084b70e5500ee1fa84b7125600ec3f0872b016e0e44059858501fe08ec43187890f0e1dfc589852f07d2236c19e833706761bec0f785c10416020403c84ef03ba063207ccb0b0f0e074c1fa84b7125600ec3f0872b016e0e8452c877f162614bc4b68b0d162e2c2402584b70e5624ac1fa87890f0a0fa44c082f9109e249c07c833d05e50be63c28b0d162e2c2402584b70e5624ac46889ab0b721fb437d803701f20cf413642f38476236a136c23b0d7d074e3e086c7111611c20a0cb170786012c25b82f8816704b403580b3026225ba09fc9630b59048658a8b1d163604fc5888b0d07420e1c17983a51dc60e542a285fb0fba371c06b8b170aba2aac7b382650f121e143c3877f0616112c3e08a5d14b212ec245840f00761f84176837d195e01440e98d390432175c728826301a2002c6c28d930c26126c7328d9d1626090c05b8b17155602fc58681410cf6331c180863b10a623642ed879b05c612142a58e591ce21484736861b0c42159419e83370d8607bc2e0812083a72c2c078884f0ce904fe5558b1516222c3458d8b1d10ea24fc2278ee31ca2371c69c826301a2002c6c28d930c26126c5898b170aba3d9c4bf8b0b198e041c2eb813f05720e444b68e6504da2c4c4b68d4b03a62da4202835f0f2909b62a988530f3620ac2a58e710c3622f41fa8b17096e00ec589852f1b8e151472880bf0a22146c2918ea109da))) (q (ReplayFast.packedGroup 6 0x20cc284417d8dca201a0a0c9a31141048e17f82d8824321f452e40758abe2f5412f40178c862672003c00709962c72003c017162a001c5868b1b02fa01d409184cd073622fc1cf8027163a21f458480ef06de26a439f85c10fa2064a03ac17d161a01d40038b1b02460fec2538b11099a21c44dc839b117e0e7c1a48027163a1e0458484c9097a131c0778b0b01f216541b78121041600940a0417d80762c741fd8b11024614bc0aac8630f121432091cb110efe2c4a077c1ff0dcd001e0038b1c810b149c55f846e800f05f458a80ef019e2c6c2648b0d00ea0fec2538b11099a00ec00388bf06aa21cc0918527158e2b0c48e881f0882021432e836f0e7e00942e084290df6082c47882e5030d048e00383491d4200ec03a8b0d094e132443984c7097a03bc07c80cf0e922c6c2ae8eb70a8e39942338ee31a72098c6a58d5501a2002c6c28d930c262c442668f33075a19d466381070aa6214c6c78dab0aa2048437b86ed02aa176402a82e3062a187c2768623104e371c24285c91ce23a1c47a8ec51db6212c3ea864d004e32c429d81230efe2c42091c8fd1b3a396c1578e6d0bc61ca42f28ead063e3b0476b86ad1e723d442f58f5f1eb614c409182e7063213543c48f9082fb009c58441518efe2c4a090c3ad07161bec2da81f106ce13c448f879f07a225f2003c87300ea3ccc7718b1b0aba3adc01d80ef019e133458683fb094e2c446c284c9031a048466382350a5e054475085471cca34e413180d11b26352c6aa81070aa6214c6c78dab0aa2002c3098dc710560c5430f84ed0c46209c1d684c7097a03e4116846702fa1bdc44781550bb2015424285c91ce23a1c47a8ec51db6212c3ea864d0922141449880fb07aa0f0c4ac8e4f0476091c72c8e6d0e523aac7608ed70d5a3ce47a88f5f04fa1fec0e68841000e1704106846a84fb36742ed88fd0bc2178c2f2831f0bd63d6c298812305ce0c6426a87891f2108d63bf8b1282fb0eb41c5817c8243033c1168b1b0992131c25e83fb099a270c44681210a5e05441d688730b29048658d87870b7a270c209884f10022c4c32284950cea1c2c24f83ad02421d020a8c3fb0d9e076432f40ef962a34e413180d1161a01d41fd8d851b26352c6aa8cc5020e154c4298d8f1b56154458d84c9161616f426689c30826213c42487ed1e8e08b42a38e6508ce131c25e8ee30016184c5888f330076200444683bd01de060465885cf0bb2015417183150c3e09a45898d9d0a5e0414230846302a214d415985c91ce23a1c310823506923a84439867501c2056c3718abf08723e44153423589922c2c2de84cd1386104c400884f07f609a4589852f094e2c440c6827d161616f44e18413109e09a45898801058e076433a823502b509f62be868484d32c2c2de869f092a21820c6c527157e12e203ac18d00ea132c58e4075831a12340c68075004e2c2203ac0751639069e56483ac82ff12b423c41358bba253c1594075807606342b68135162a2c6c2b2853300ea258c2b1817f0a662c6c29781d9034e0d2432f41a7875a2c420bfc17f06921b3c498885f01ae2c2c400856882ff0eb45884075831a01d458a84e5162101d601d818d099a159409a856d099205fc7718b1b1d6e124403a8b0d117e3a8458a855d1a72098c6a58d551622361433c85f3196208642a988531b1e069c5858cc70e92033c13e8dc70bb2015424282690b8216ec39f836f040a1af40f542699b0a2c4413484e71f2109a673284cd0cf6151c69c826301a2364c6a58d550432154c4298d8f1b56154441585c91ce23a1c47a8ec51db6002c30983150c3e13b4311884b0686133458688f711e223e41c5875d0dc61cbc29d88fd1cb639b43948eab1d823b5c35684d10c9a121c0c987fb1b3a0abc2f185e5063e3cec7a88f5f0bfe0b9c18c84d50a623d6c28b82688cf721cc37d45698b7a059228bce4f08f3012c4b541a790e619d203ac533163620dc2b483d70f3e258458688bf162a2c6c0d38b0b019e0eac07d8b1b134201d42e0873f06de07fc373407590e6165437d82e5032501b6036807507c10b9640187f508f1069e439867482ff063426481350ada131c25e803b0aca13342488533162a2c6c588867905ca027427385050a5e2c3458a8b1b0a2e19ec585893107aa0f1c41b8a6f034e14a446d823b02fd0b9628280fb136a1e7c49883a91616035c40085bd05ca25242094685962a19ee43986759002270c2de868a8cb316ec437456d8ada2c422bec15b02ca035c367456d962a1dfc58943ad8bf215b20bec5950df60eb42be415b82fa056c3cf45ed92c617b43cf464596261e44302442d8c8610b230bced7066905b65858801137e05b2118c0cf0461180e2e48e708bd3080404941358aca063458a84cd026916561c586d30b6a1bea2bec5b509e104d64388a6f14ca278c4f28135163515ce2fb899a8acb005c0c645398bb20152290c5b5120a1bea28ec20107050c7658b82c306391406173831889fb1e2458a44c58a0220120bfcb090dea033c0bf80fd07a215f208bc11703e112ee426836e893f1e4c143857303d5123e66e86af19b5122e3b0876316550fae58489a30b2a09821e2c78516210ede33983708743278c32c4395820e154a1c4ce7106ff3a1c47a437d9d6e17921b4c349077624c21b0c36f04b50ce66af8d610dee) (q (ReplayFast.packedGroup 6 0x2c423fdcb1302f60b6a3dfc4070f7d045e446811682fb2c2c400864302f919660f586050cb114966b08d5f1b6236cc07987cd0a490436475810c8fef05cc22b47f38ae223f2396ce6d036b1ca40da8e7a89432c446d284a11b3915c607985708d5f3d7c2f289410c5b0c5c316409b9e9e1934357403d807a0a04010809a84832c2c4e182408593067c164872c8f9f0fd435f843e8cbf0d2432f45718ac21b8c589800311de07ba10ec77f162901ee03d808304391456389851503ed01fe03f85710cf916a6431878904b502f658d88490b5101d603a8b1a81772a743e7408f811e02ec05e8b288f7f12b415d877088e32a7423887be8fe30efc04d4281807a0a0233dc2c30cf5156616b85588fcf12b4160863a8fa72c5c256804b0ab51be647b86f88f972c7c29183f50ce9161e2d28509013a161a3ddcb1d0a5e0fd43ff47b18ec21e623d7c07b03b906d639481b511f639e21bec37d1db11a762a682cf0d390a263c48b10812f025c144829a874322141d047ab87ea0a060f7842905011e9e41988c48023004400785c10b7a240c396469d86921a7204dcb0906ba026c0f7468b962e0b0c345479380a22c5a0f2cb0d02ce07940dd463b83361cd223bc21908ed13a6274863b16191e4626386be8f07211414282ec8f0303ac0738749091e2c2a2fbc62f0bee268c352859f0fc619a22dbc1eb0b6e076a156c2ad1abe03441318d391a6e2dc46b0437996322c6c4b283788ef32c2458b83c3135d192606b8648866f0cdc58a426d88ca09b220ec41d163d04d609a8b10830f2c644d181868103020458c4309921e0c22159c055056518c6484863080ab1ec402a46ff8f621bfa0b5c0e302d5160e2c18b0c8eef0fd458e47758f122c522a8c9090aa110e621c8b0884830904585417f858605fa2b9c573163117b62f68b18875b0eb458c414182822c620d3c1a716311dce3c48b148edb1dfc58a475981d6229a2f4c40d03fe1eba271cb1f09c614321a8c75916290ade1a885e884df0adc137409581960252033c2d100cd0636205818c87bb081c1ee4327864e26123b5c54d05860da23b1c01d003207da3b0c023003e07da36bcb1d07ea115235ace511146393a333c2430ffa086a1a2cf33068902ce0598b188bdf199c586457b894a015a25fc8d1162911de3b686b488b31fc42bd444d8f122c52133cb1d08b22dac133426d9612118c1ae85ef047a09b21f1cb0d14ee167c25f429f961a29dc2264281850211020a5cb0b0b6e18fc23b4147853e0f8a0a2c1470296051421445ef913617bc214444d8dae1de21b5ca9d0899026658c83bf01320daa3aec88110dd005e48480168e571cac58e4759979209923a1c3bf11bd141e58687e30a0d17a604c85e884df0a4c1374741963a19ac395c29110f11c463e2857513091ad66a58b0d1a6e15d435a450f88d60a6458d80ab01f62b7448d850e8e172c7429787d286e70dcc56e850c8c8b2c7432281ee8e0707bc13f80888e031e2458a46ff80aa1212356c9b90891173e76c86ac8137026c07e42cd859a173a051c68d0dcd025605180948ddb1fd440182768ceb19d458f46e5962e21c433746c79b1e1e6c6d587008d8b269441a46bd889603c229bcec110963b5c3ea86ad1e9e3ce47af82730a621dca02ac2190c0235543e28d910a6e015458841b7836e2c32357cf5f0d3f17d43b9469d877e08c22cdc09d01321e7a0b5c0e50b3605aa09ac53b02691a5e6ce87b28d1f2c2c05488c2837706ec586464b9616331c3a487b48793393c16c420996322454325420787921dda0fbc1f7161a15d208fc209040e047a345cb1707761c5a342c0fb11c509263dd8b1682772c2c21486bf00ba092409d82988cf71a34256849c802b0b3c00a46758a5e0fa200ac015163e06c4588464588520a4422c455190e226a2269c54d0aa1005600a886307f6134c2a6849d16221dfc3c48b13083b2c7422a852f0836173200acb110efe15344608789083a2c4c00a8b1c8c5b3ce4139437386e62c6a01ac0cd00690bce76082f30be917ae27686228bc719940f145cf8e8607822dac6950751160e34e8b168afb1d6c2c1451d957e13c20d0c62f1961005600a851d034115b63c48b1e8ad31e2458f4565963a05ec3e5428b8f122c7a144c28b0511158e34a83ae883b107458f87891621107616783fb0a9a1072139cb1d1e8e119c139408189e20d9c040455f8842116220ec4d30abe230424e841d162211543bf8b128abf2c442af88630f12096c58e455f96221dfc58941a18346068228bcb130496145a2a8c2cf0d8914e6564873a85170a2c14e453390aa26220a6c14d0115145e589852f02f6086a273cb130a5e1eaa268cd8f099b1fcc24243278bae1f142ba42418ffa0902056cb0b02b2027c056832689732c2c096881a82e32c740b884650e1906860d081e0893f36146c7853916211256585812d10b112366dd82e2890f103c52c4235846a32c21c4c54b07110fae584863507d50b9610c82e48873012c1e1858487a32c2465888dc877b2f8446943199d0e188217fc8fd0ac22c42173c5471ca10b962eb87c485b339942a38598859708ec2c242bd878624c2157c3b90d7d0a9e070812884fb154c0838219198e1e9c658425f890a363c3fb4235962e21cc15e420d909e11a20c3c1870eb107361b3876b04ed0636165862c830f) (ReplayFast.packedGroup 6 0xe4381425d85862c541638683153a1f041bd85bb018a245c4ff825d0fa22c443bf82aa86f7234458841df83be195c3bc864906f626c23f7ca9d066e2c6a3f2cd85162222c424285611b3a18223c6cb1d0a5e25b4162836f08fa2c443c48b148efb1e3455d82b08e8f0a1c08d409996320a0c29180988e8b0d2c399c0470cf91c463e286f3020d1c2630486f30bad1026204829303a1099e58e84c904cd04fe58d8607027d1b6658c8ac90b49122e034874a839b258424581cc8a270a1c3f18512848f176c3cd4229848e08a405382208b23154c304443f9372164221dc43f16fa10ea266ce51162e0dfc31987991cda1d844778e590d4e13320abcb0b0c86055a083c1070f8a214c43b83948d5b22e46aa8853109a1a0669c83948cab195458c42e5961a34dc2ba82e48cb316dc3538d390ae9195641b8ac9077a19e2308c6111185194e2ec85db0c261e6c462463b8ff62c72170c8b905c118ce74488f48c433a24499461b9d1218822e4c5c90c3518162e48e728a97152c30d42e39b7a0b8a242cdbd09090ab61568d928c030ab46ca400b855a002a068c0d11b25176e0688d948bb3034400544e989d217622ebc4e90bb516de2748d90843308642eb459584321802083c1070bad14ce073853288b320fc58f4011858a004209ac8610b6d015602a8134861321c41844231857208c2193caab10810a5653a899908b1025e04f809682db038c4374165963e088c41f411782ca045a0abc16d161500060008cb1043218040688dc702ae16540008cb10432233458f877d1ca20a544c287870f0a10044c284ad0a9a0b0c53b887b163a1eac31d4295800232c410c860101a236546e388a1052a20ac6c286c682af34dc193877f02ad16ae6e382190c02034436c87110efe055a2cac0011962086430080d11a96355438888a11b2a371c14a882b1b0a1b1a2b9c59d116a22bc040453b90e21c221efcaab08a9076e1ad84f080031e140008639119a2c7c3178b0b0d32331c08386550c6a195c319865301ae1f743be8e51050e18140ed88cd163e1f940e1868283b714ec3b5854d16320f7c58d882d0fde16ac2b98a9d0946165435a853303b514ee0ed84008a670b4c36d873283b718040688dc7130a1db40ab40019b8e233458f877d1ca200044bf8cc7020e1804068877f02af228445340018fba25fc66381070c022614193884d0efe34dc13288630f0e1e1458987450e8e2c2c29980fb019e14ec58580cf0b3e055c0ed80010cb22c2c031868114ee07843d5812102c6057232cc6ad163514ee200854d04a914ce2cf86590d3229dc43d853b132a076c0e185328cb3104c32c884f16351f961ab82c30a9a1f9415e41a18342331a46ccd55093e1f12469cd850d6523363c48b149187184c46148a7852a229c41548c590560a52461c847052913ae54e84ea914f36543cd477d8efa229a279c88b09e522e6083860089e716e427948a79b8e229c24d477d962a034413186011a72041c10c8cc71962200431787e304c9127e07987630efa127a454c27f06e9229e00586131b0a364a450c00b1b2a184a36ccb0b198e1d241704291963a0fcc148453b90aa299217fc53b05fd0f261e48b16868b3ccc31288270db20d12260c4c116351a0658583d90d01223e3c48b108d2f03dc49b43df81f6261c12ac3c305860eaa004c25507be002217fc2ff0d2d1a3e16183708d032c2c034868e8cff1a0433f88e29047179c41144f780ba13da02ccb0b03de0d7402c84ee903b0134025857e89c7138c58f47b38e3202022abc8fd0f66223c2ab437d9d46179c1be41118222238a2c8c8710b29157e2af859083f707ec394406b80a601ac27747318e622c7a406c887101a0d2440e89888bc31ca449a89290bc108c61e1823091372c7414988789127234458a488591a22c42440c2c30a9a127243ac893113e239a35dccdd19b6205c35d88aa90df03b444a41c9962e268c0e4486d962a1f7458844e3880e138a04dc7d50135217e58c885f000d219635e844b04191a8e2de86a290bf0a141eb485987860ae44704857962e012c25683c30586156a426cd4b0aea206a423c6c710550f1e5848639078d10ce217843309c121062e08325082520fe338825a897b12f42638b2888ef11dc2ed461d8f0e2c42148cb1d0522118c133461b8c3618744948e70856b0ad458545538432154a351c9c30d451f963f28b1a906b15142a48b2890671e1c2258448904321cc2ca481f869212ba1a6c54b0c3e39c4276834c89a336746c28dc709a113162628484903735543e247ab881e296c2038b1c8b0f2c6425986c50b0d1d0e37e87428b8f0084011801d0a461eaa03fc5850ab601fa1e3c5c716110abe1e382ae900f159413381050302201a40ac5bd13962aa4209457b8af62c5a403caab108d11264e184490c19072658b859f03910f2e54e888714b90aee15d83ca83cf2a740f3476f9b5236fa3b4ce650a8e20fa334cd5f1ac21da43b78b2a8cc72a7442345158efa14520f4c5fb0cd1078e03081e903c5044608888ec89c72c7c29784e289bf1e24588436186c22c7a004c4df0011177644386828aaf23bc49e449f91de155c371416d8b7a05b21e5c4a50ee109d658b83cb0096198a013c4a5004e12720d9c27503650ace2748d850bb60864193849f1622177415980f30dc600140fb48058f0a))))) (q (q (q (ReplayFast.packedGroup 6 0xca6353899685d315042f0413d8ce6078209dcb0b085204f409d42df8c0a032216ecd850d6607a216ccd9d1b4a2c4c24682e3093e0b066c2860883d31f9424f88b0821f2a2c5358a5c819739644258605019503de08780f703d101460258051078d00c6320837f00610ad63fe807c85670b0424e429d998e041c6c28d8f1b4a2c4458582b30a860a464ab823282e72c7423283f502e614bc082401d803a006c585835d019e13da129c7eb1019092625b811907fa2c5a063c5d711fa394458b85990f620bea062c0c5018e144a110cb09195e1dec17041b59b661e9458841a38b3223bc079816882af153422e40ad86fe1944319402f8aea1a9c017402985220ad40148b190a9a117458983f7162100c676287d70d3d00be2ba8dc716220fdc6ce802d9b4a1f92014c499033e068c11082b5052200b40148031015a00bc58983f7162102b658d8d37161a055c58b8b1d0992129458484e1036a1eec588824f16160f6406780ac836b2c4c1fb8b1082af2c5c54e855d04c621342ed85751a9632c42a986a7124a002c3098dc710560c54728854b1612092475084ed1d6e188c7c88b1d08ce3d1c7998b151cca23541e1867d02ae0fdc58841579b3a36945888d850fca1f6c3048e591cda18cc0da8ec51d563b6c76082fd1dae221c32083350822055c29086d10faa331c3a486e31e9e0bec357409b9d8a189476d88271096026a0eaca9d087d00be0cf8221056a0a44017802d08ba07545868b11162a1f6c584841104a62c2c3dd827106ba0f642774253953a2c6c0ef8b0d0fb6263448485730aa210fc07085f912c61ecc12988ad0f8e133c2bf41d5805e067c586829104422c4458a87db161200b42088b0b03aa1eec138835d07b213ba0eac1a3033e2c342ba82b5163a371c69b8d4b044232c42a98263109a1a9c6c289970fca176c492882b1c9e3964302845d1d422c5458887db0016184c18a85c90182104410b85410c6617847558ec70c522c245858749198e0fdc6ce81df131a3e442338f471e66399416c88710a8e179c0ea8edd066a0bf453b87d50c820a742c18f4f01d604a47af86e3128214fc316404f8b3a013a15ec90909e1088658d8863162a18e415a8291005200c40f989b904420af458b83bb0e2d0af658c890913222624441888484430fec2a8854d04410ad658a878916210a7658b8a770dc90a4658f8b150f122c42138cb1d09920a4212ec55d1d723b02127cb150c86182a066c51d1631016658580cd00b1020e04187ae84730ae42214237961a29dc4a841e98fba07a2115c52308dd088648c8b1884331704245421796122c2c3a48cb1198e371c58685751a6e2c4418881f587ee36720efcb0d0fb61c620aec2070755003e007867102b9075e72d854083ab208c1be41cb8bae182440b8142822f2c2c2de8117056906ee16182bc836f12b444041699176203a060c3190182186a0a6cb1703de0d2c092412b80de213469c412587861cca086c575072a1822081cd4b0d59037628a860881973b6c76280c986fe18cc060c9291cd9017e58583d900bd026658580a900d20d7406584f481272c5c19488a881232c2c06d8838811f09c434140718b461e4a037c2190f8a214c43b855280930b1c4b682b90f2a0b141b782bf0d2a029458e852f162a1e34024817b0a9215141c8806f00e22c6c2078b110786026435080930fb608743ba85110f96149c28d808f163a103c29780910a4e1e14214841b028a1084023833b042e116c4b2862b11a20d640df859b0a1203fa048c0370fda11a2047c8db0cee086c2738073011e02441158103049e12a402382df05ba05a437080c8812725b415c8795058a0dbc15f8695014a2c742978b150f1a01240bd85490a8a0e44038840f16220f0c586804b01262db408680c1024a118c21481450676022c10b81cb0f121f2c06e837905d20a72092c40f08aa073a086c09300e2103c58e852f009225b458a878d1622043458684b7009615142a486bf047617bc3c484230a21043622a81ce819310a421b4093961a12dc0258071081e2c74297804902f61a8458d82c712da0ae43ca82c506de2c543c685490a8a01bc0fa81b701922c3425b804903ca1e544b682bf0d2a0b141b780a512b62c3425b804903ca012c163896d05721e54162836f057e1a540528b1d0a5e2c540bd806f00e22c6c4e1840f16220f0c0928665012606ec2e087890a22262c2188455021a116c45184dc81931afc46d803708aa19d43f68aab019209c2092cb1d0142118c13f8aab09ba00dc22d87ed1146249a049c665029a07ba038c2c3058e1a0a037cb11163a2c2c054877f0a2d012658882c3163a1e544b682c506de07d41638683081e01bc024807112da0b141b78795058e0ae41618b1d0f1a2c443418a9d14ba1fbc5858093013a0e8c29781f5024a103c06389f7038606fc28884b503aa22cc0ef41258efa0972038c96d058a0dbc3ca82c705720b0c3c68b110d062a7452e87ef1616024c04e82b7074607d429384ff04ba031c0e181c1037e128c25a85a51146075c0ef406f8efa19d2024c795058e25b415c82c3058a0dbc15f8695163a1e341c88b110d062a7452e87c10fde2c2c0548119081e14bc05289b706a2090c1108049024a0d941af80910b8201bc0c0817300e21d441ae8b1b0e0608e400286fb0a3608dc09588948557) (q (ReplayFast.packedGroup 6 0x2c6c284855d1b8e07a20b4c7891cca151c66388b90bb2041c2ed861316161d2465885b7124a393c30c861f07a22c7400783f50456361475084e902d20e242898dc706f5108e10584f682eb108c39a81750cb9109603881ba83d3331c45c81070bb62c2c3a48cb10b6e249441583d1163a033c7718f91084a04ec7508d8500e213a47b381e905e1144e58e84671e8e3ccc771822b1d4213b431288270c823e4472c87691d563b1c76d8eb70a6d14363bf8b1282e32c7426d81708a132c6410e8b13163a13fe291834907ea09b63ba88630ce900f658e817b0a5e0fd44398523077e2c2c0678a9d049200f429e88f900d602c407d826d09461fb4082440387da2a72170cb17080a0c0c0f042b585c21f120eec40311bd04ee1e1813b075225b412d408384860ad203cc0830d2603f403c81dc839f09dc2c3400f9636073c1d0800f11162342007c00f06d101d63dc87b700e9109636782bf084913de439838b095d13862768624839f073c2708b1d16320d2443187890f9513863bf8b1289970c6c18783ae88172c74205889a884b0d241df82c502761162007c00f0a9a073a20fc6f90da5104e03384e085eb270c20941d99d42026a007c1cf07f613dc58e84cb0dae003c0ec88c1083e1cd20ecc5a91639003e58e84cb0a5e05ec0ec82d705aa10941b782f5001d109658e84cb0dae14bc212851889ef1dfc58944f58efe2c4a0cbc64301ae12e2034c0691626092c58e819705f32c4c0bd82f8832f1d045898b1d09c205ec29784db032e07fc28444e1963a19ac44d81e0818f1c4c06344cf89da3e441c48eb7068912d635d8300895f1bec54e422b963e0d24115429d878a0a7209ccf330c32152c46a84ed129a04e20b4c48d0ac20b6209ccf3302d204e4018445d83f63aaa0b5c7dd0bf6268c0b5442f8016184c6c282ac8713393c58b8e650a8e0e2206ec0dd11f910ae46d87ce883323c442188e8882b22c43da83f192ae00861e28232803f10bc20a85108033008400f80191612033c3f843c599ba1b0466d409b8b920cd4276809a8037006c01188f31161057e206815e86d32a743e0435f847617ba1a5c2bf06050bc62e482f1066b399430181ec8607012c25b827909c10bd620c842a833736942db819b0d4d07ee72d8e6d03f50bc62768344850f0b9c49c416d9b6605b46d84023804600840b440e381c2038c42e422181d603b442e401b8032006c0b440f796320d9c07b41ed86fe0b9c1bc41cf8f122c7a0dbc84b1f220fc20cdc761127904ee205840d09ed01ee265840700f503de2f9890f0f3d01ee0cd81b680e30fd4460830280131dfc4318b1d07ea00240388b130a5e2c6c31a865f163217ec4d1835b04d60f5c41688d0801301c458d8b1701ee2c6400483a1078a0a1a004c8631e662c7423383f5162605ec038862f16362c5c07b8b190aba17ec75087dd01ae18e458585c10a5e092c03d8e511d6e331c45c8ee31e8e145c1ad826b01561e247c8847d0a22269c267851f1a6e0bd408380091cca073c1818f671b8e0d32004cb0b02f60f64004870d027613ba07bcb1d162601c431c862f161605ec297824b06920da4162896d06be1982038c0711626218c58e81ed134603dc4d185fb0f1214bc1fa847d0a222c6c1ab84b509ea20b40f988d083db1e245898b1d0a5e2c641a484ae80e32c741fa851309fe17ec3c287890fba2c4c4318b1d02f614bc1ad850d16360d541a9835700e20e8437788d1069607cc2d7883d16160dbc48387bd0d2217a2038c4ff16261e244318b1b0aba2c74297850d06ae0d4c1aa8eb70a22145477185131d42394458b8f910f0e1e140bd8f470b823ccc23386a10a56147c0388e65066a07b420287e7060a088c4838f67161633144b480d5175a21a409f88b90442371c3e282f106990cd658e8b130fba218c3c484ff00e2399428a85131d4217ec19a8b130a5e2c6c2ae835b0bf6073c2de43358b7a2c5c1818b130a5e1e24233850d06ae0d6c0bd8b0b0a2e133c05582f51a6e331c08382631e661e2458d855d1d6e3b8c7508e511f223d1c7b3845c8607132c252888085eb2c6c73d8889118e232c4a342f1902222ac33b807c839f2c4c297850d1b8e23047b38d3704c6119c7998eb71dc6394458b8f9102f63d1c5858cc7099e041c0e7834d08ae11943cc40718a5e144458b817b09b60ae43868879083a108418182f105ea0dd403883348a2b113c58d45138f122c4c58e852f069212ba284c07d0bc513fe3c48b13163a14bc58c8349095d13de3c685b489eb268c29785fb07ea246423e822304d60d6c1f1836c899f2c4c4d387bd161a12663e486db0951122e4cb87e488df178475542b7856e1d0a231cd550e2111766e3834c88b71e2458f402d9b3a00b2092cb1705720cbc092444380ce088a1a6c2470ca620ac1a6443f8d4e0b0221bcb1f080e15341b04411837e14221decb1913460a141de873a84c322dc13043fd8e521882066cb19121a03320b8c1710c890f1e6c286c6877739641b2407b96162c4c053807b08d50df64b6847c858336746d282c105c502b630180ac86f722c424f87e485bb367416e8b1286cb39441b243799cb20b7a064cd9d1626394446a84cd01921c4c3f28e5886cb0d9439687130c110d967288b171cda1cb439487b10c110d2e2dc860c86771e341b84335879a0982016c6a70059) (ReplayFast.packedGroup 6 0x13b41a2837905ba22c4180816d0469026e00480a1163a0fd443c840b0eea026c00480a108862c6c2848911011a2c5c53b8b1d07ea21e43f6802b13860c6c1878873027e15dc33781de81371164168831b0a09023658e800909b60284205817b07ea14bc386850916360f0c15c808d01aa1dfc3ba867108b208ac135835b0a2210741c6851f0842016c1ba82f714ee1f6c58e817b0e1a118426d86a11636011c06f881d0c76091412687a10f5a24ea046c00905720f0c0508b1d07ea21e418d83aa80b72c740bd870d08c2136c350832b065e00c633b863a8013002401580d70c1500267328eb701422c74297800f08ce0fd47a38b1b0a1200ac2ae877f001215347b38dc7006234e4131808d014200c45868405001215245c885450efe3adc58e817b0a5e0fd41e1804b096e01241d781410f122e44050800f1b0a000469c8dc70a9a3d9c58e84671e8e00ac58d85090aba3ccc7c8886317921f2c750805b00de200465887f91629016e13180d11b3a3b8c3cd8d8f1056369402d809a82831f84181867d0ab60c1405883e107ca0a8414d8037084e0d7c35f408d962e151c09d85db0f36194c415861f0f12023209dcd3900de25fc658405b916236c46d9816d0f9a13dc2de40318012153402d800f001202840158b1d09fe3a845c883f504da149c3ba8f910f0a371c2a68f670a921dfc0bd852f0a123b8c1e18001006200242a68400806339440188d37080a012c25b8049075e1f84181867d0ab6108418280b1006e0f840a3829a8063361458d87870896218c3ed8eb7163a05ec297846707ea3d1c2ae8f3304c60344018806f020e32c4662862f0bf613cc12587bd0a2e05041ac8499015603c202dcb17080100c66ce8e650f36363c4158da511aa152c04d84ed1162188c0b688ef104e1e64018400981422c6c0158009162e21cc02d8009162e21cc58d802b138618ac468884f0acd016e586813b044607cc02d413b81422c741fa85a880b716f454e87850891006e1aa8b1d0a5e0fd42b288c1083605d2004c77f1d6e028458e8b1b0a121574771800f000207a4750805b1ca2006c02d8e51001e2c7405081e91d4200043bf852f07ea2c6c284802b0f0e3b8c09d891106aa0d4c0388f6710c61e243c285110896002469b8405096e088c483804903e625a43f085c108420f7c224401b961a34e4202807b04c636146e381691ece3314083801b0f123e42004c7891b0a2c6c7c88eb70aba098c0b38b1b0f0e1e142258b1d0a5e0fd4431835b0fb6270c0bd806f020e32c466285fb001213cc12587bd0a2e126425788d1089202ac0e3884f155604fc3e1863a82cf371c00d41419636000c2d9858f0c762aac22440f18fb62c6c4e18b1d0f0e0d9c26085ad03e21e8c3f6884f0bf212a41da80f10e42137200dc0d11b3a1e6c6c78da5003504ee0508b1d0eea04ea02dc77f163600ac75b816710e6003c58e80a103d23a8400083c31b3a2c6c29784671e8e14242ae8ee31e662c3469c840500f6012c25b82631b0a371c0b4804906763d9c0688cc507520edc0cc805b020e24442e081e50f36363c257882b1b4a23c444c88f711f21b8c23c88b104fe026c0f78f910a16050403c416790e6270c31588d1109e159a09cc7df14e620ba054ca9d11ad02863bf8b12811b3e447278b171dc63ccc732854711aa0c6431188270c821a7c7af8f4f0faa212c76d8ec507123a8429188630a2100ae0078b0b019e028458b83c303b2092c0158405009612dc03189a702d201242ad82e1040202a4052801d03de05bc0b3877f044a086c04684f90a0610ea015c1d9163a14bc1fa817b0d42119c7a38cc71172176469b81070bb6184c58580a1162e1a640008e51163614242ae8d850d8e363c14f854d0a8a2e442a48f671b8e1dfc6ce8da51d6e00ac58e878910c61f2a015cea100561e247c8402b9056399458580cf1dc6003c799809b116200ac47780f3082e1bd414c8138853f331c69b81071b0a363c45c85db0d8e076458e800f1616028458b8699000239440678b1b0a121574771842503d23adc7b38ea10efe36746d287891f22371c00d429987aa0174277401b90562c742338f471cca3ccc1a6801b05e107a629783f50d9e25b432f41d98efe2c4a050cb0b0a1a092c0678b1d07ea14bc050805f097205c2050c789001e143458e80a103d2152475b854d1ece2e446e385471cca119c7a38cc711722c2c58d85090aba3b8c7998f911b0a03440ec887314ee174454e41d99a72041c3638d8f0c2220ac30f84a105322c747c88dc7080a08b429783f502f61a842338f47019e3b8c79983c300920ebc1ea841703b22c7443187ca83b322c40ec42999c9e235418c8623104e190434f8f5f1e9e1f544258edb1d8a0e2475088630f9507a63c48b0b0a1a0284007840502d2393c6e385471cca2c741fa8cc71172176458d85090aba3b8c11581e91b0a3a847b380d10c26126c30f8299163a0fd42868b0b014207a420042999a72133c083884683d315644c782d502c905a6067806306750286439850d163a05ec29783f51616142458d8b0d0fb629dc26e8455076a028423287ed06ba05a41f1829f0b3e114c39e8b0b019e092c3ae8359084610a4001805d003a0d9c14c80ab078105a658681690a9a10020b4c50d161a34dc58d85090aba05a43c48b0d001e00042868eb71a6e))) (q (ReplayFast.packedGroup 6 0x2c443b98b1906922c443b68b130f962c7213cc2cf0ee104ae0838d8f195e2c246d288b1090a05b4095426d81a205d2132c3f5163908966a582248317352c6578b0d1a72154c0c5412194d22a34090424d8046264a11ac87306d1062e304875f031508a6317880110da09920f6ce65105623540f6837f116205b43cc4225961a34dc2ba8590844707ec755421d87161e9c0f8418786ce061a109c95705fd06ae31788010355062e6578b09031618220f1c6bb0f6906ae30386a50d45062e37b85d7039603ac296417d953a27844438a7114c904f6732828705f504ae29685d6824b119c58e40ad8b7602b2084c8190b9e0ddc2d085e481ff165409540f18c021e6a06ec9c3083d006e301801a818315c406e40ab9ece088a04fc379036d018603088b0807b2c742338f331e8e08d475c855d0c4a019401e40819212020204cc26d00dd02267b385f48107059c03ccf5f0a6101766ce824711b21dba00bc623002d011e298804680b72c5c43986a8808f05a4126403787ba19ba00dc3190182151c4124017904e00c432085890439003e72883ba80132c740048979163a218c3c4877f163e2c4c2a6852f0b52006c2e640098452002458d800f002e2c5c02e834b009612dc02383c30f0e26f44848b1d12f205ec43187890f0a1dfc4918b1f0c62215434a822d0a5e012403c85110fc219f4210805b006e115c3f68aab027e11cc493405d8452002458d800f002e017409280470c862c744bc817b01062c74145852f02e101760238009163a01744bc83a5073e16a202ecb0d00ba2c743bf80470112029c12b878b0a2d0226023824b163a08a40048b1b121225e40078887085a06ac3bf87db002e2c5c1e18787137a218c3c48785163e14bc04484e70a2e144405581090a4e03c40a2809d125e03fc23d804d109e1af202ec047163a05ec004800f10c61e2458f852f00ba02ac0be408390c61e2458f852f01060d4202ec6430cce0d42023c77f162501163118589007b209c425801c801f2c2c00480cf001e04b401e80a710520e3c1cb8b1d12f216a201ec77f162500767998b1d1e8e119c112400f8ada011c5858b1d12f20a0c125817b0a5e003c26d840b0f761cac3228099120e078a007c00905062c744bc8b0b019e011c007853d00d60e3c1cb85a8801f0024114800f1616011c58e8283080a05ec58d890912f20174443844f1372033c00e818b131a0be411680890a5e1a842148455006e2aac26c87ed007a23b419388f9008a0be44aa82790609011604b84410a4e146c27886f5042a13bc0f78393051e04f200ecb1d0a5e05ec3508b0b013e011429e812f003a01ac109838f072e0f541ed83810e360b2c46d409f845a26e40448b1d0a5e05ec3508b0b049624242148455006e2aac26c87ed0902238c1b385c1042a07bc04f84410076146c37a84ef08d6143c1c7821304b50a0e3bf8b1284ff12dc155405d963a011c585805d080610140bd877f03172c5c1a5830480bb1dfc5894047808e2c744bc805d0f761cac0f7805f9616033c02f405d8efe2c4a023ceb7008e3a8402e827f162e00045868d37163608a4004844f07a2331c45c81070bb62c2c3a48cb1005624943bf82d903d213b42ae86231b3a36940078b1d1ca2119c7a38e651ece3ccc6e3837b019239642c482fd0c821e24233816f1b0a048c1b281671d560bca044cb1d0a5e000c2148455006e2aac3f6811080bb1dfc589404780120efc00785231616221c0678b0d053209fc58b828301120174097804709de0e4c0c583ca85331dfc589427f961a0fb454e42298f1208a2136c6f31035094e0b38122849b059c2804235838e3b0441381c90469022658e83f50852022422a811909b9092676080e30a9d091608386f3056908d6320884b088908a658c8b1f163a1dfc27f8b12836f188c2c48827036d088e0b78f5f0446140210ec16f10960874280422583b21112111c5f502cd087636481668437193c0ec84671e89073679c81cc83d3399430f82e70a95079676b831683b31f5432641cd8faa3d420e4cec71db9071e762862683333b1476e41758bb2184a005c00b0c2505be7c885fc82d33e442ff41679f2213520b2c63904a5055e4ae81cc81db03b42994147903e2c7a0a2c4991621050625382488203232458a40df8b562c52062c3f3057502b631a87d881430314584408d82ae2c7a045c229162501ce2048b1c80cf1dfc58a4061805613a2018c0ad066900ae03785b6801300243c48b1e8013028458e817b07ea14bc350802b00121c34205872b08c20184015803101ae182a018c0a1163a05ec1fa852f00121c340468b9104da108420d8863043a15140188b1701422c741fa852f001202342a28b9100560874431817b0e1a09b420d842100621e1428488790f0e29dc43d85d1099618ac46782070b161832030cb0d045a1014221806708261a5433880a502e2199403080450efe037c2a4814501160ccc41a86770476086c4bf807281bf0fd42d4407380e6040204dc1c9196100c658e817b0e1a118426d86a107860ae402d83af05ee0f4c0238030811b002428480151ece02840078b1d07ea1cac3dd814908163adc2978b1b0aba3b8c0468b171c9e29dc04d80cf01aa371c3bf8775198a19c40b28d9d1f2208ac45c826b06b634dc6c28ea1075a041c068879b1b1e194c4158da50a96) (q (ReplayFast.packedGroup 6 0x91c58480031632113c58e83f5162614bc58887890a22147c00e8eb702aa0d4c1aa852b0f0e1e141ad826b01b212dc7998a9d0bf634e402882c3117e19ec051894b004e03bc42f84bd050a0ef421b83cd01161694021801105de258c23986c280a33a8465780ff1a9603c42178b1d16221e246c28d8f0aa604ac18a81e909da36746d28b091632113c2338ee30aba3d1c7b381b7066a371c26240179b3a363c6d280f11cca2c4c65785950ca620ac14f81e90036005a01ec03d16221e143c3844b06d100f600e8b1d1626091c5888b19080e0e84297878902aa224c45f81f3086e05e42e940338f0a1d1c449401d9d42000c65780ff0b2a091c5848b19089e371c3298d4b01e220ac0f484ed162225fc663854d1ece3b8c7328d9d01b200742268d851b1e0b2c0188033007a10040f14033995e03fc6a580f110563a840188d9d16262c6401e8d85056900762a683a106d2222c4494015961a2c645388ac905b1000e4318b1d1612091c00e80d905722c4c028817b09b62c6400a8b1107ea1154297824b0f7a18ec1ad8003163209ac2fd8b0d0fc600cc08c8a77089a14440a2842106ce0b42019c003163217ec58687e3054a0b641b38187079a1694142844d00ae106c2884015803a0144589824b07b22c4445e8863048e2c3400a8b0908fe2e4458e8b1302f6136c06c82b90a5e01f41fa84550cea05c4210841b080200cc1c3805680a3218c0508f6700a22c745898b19048e018c1fa826b0a5e2c441ad8ea1195e007469b806f161a15d42ca85db0f36352c2a9843f02ea0c546ce86a71b4a371c3f285c909da03642338f3307b20ae45848f4712fe3adc034894301ae22f408d406980d23b8c58c8b0d0fc6157475082d914ee3944380809e8143014458e8b131632091c1fa826b0a5e2c441ad8b090bf6036400e8b0d05721f8c03480a1163a13241fa83d9162614bc4d183cd12860ec406d80d706de0d4445e870b02f2090c2e684210af60b6a050c2d90eb20d3c2c680a114ea29ac16986970dda0d8a050cb190bf62c343f182d90eb20d3c1b6858d14a229d453582d30db61bb40ca875280d32c642fd8b0d0fc6264414a892102020b6453586ec80c700745888b090a0e2c343f18b19030a1bc4160836700c6242c10f4063961a164c58c8ac90bf61694418821e80a332bc00e8d3700de2c342ba8d4b0aa636743538da507b2036415c8247163a2c4c2978b19161215346e3847f0fca018c584801d161a1f8c58c8a710b02141c1b38b110bf60b04468890b00a1018e58883f5117a046c31a80d7092e018c431883a80c72c64402835916122c6458885fb161a02841eb88d1035a06fc341405190621b6200ec24701b200740318068803b091c58e82dd08ce00745888f33195e03fc6a580f116262c642ae852f1d423d1c2ca8b091b8e25fc13086531056331c7b3818b16122c642fd87dd01b212dc1238b1d07ea0ae42978909132213f4028886302aa051c1ad83850e760bb20c5cee31d6e22f46c28d8f05961724276818b036d0b7658c8b1116262c74123801d0a5e09841d083691116224a130c0d9048e2c7420387bf117e055200ec24701b200740318068803b0b7465780ff1a9603c41238b190aba3a842ca8b090a9a371c7b3882b0ca608a466382e11e662c446c28d8f0596172422784ed1dc6062c3128827003a212c75b8588831732bc07f8d4b01e220ac6ce8b1305be0de472d8e510802062a08dcb091632113c7718ea1195e03fc6a580f11b8e20ac2ca86530b9213b45898b1d1b0a2c4412383f51ece14bc6ce886306a21e143c385110562112c29384ab04c239441bc8e59007a3aac174818b0236043c53a821f06b21bb4208426181b22c244d18260859736746d282cb16250b86123854d16322c441b483a11116087a16ec789162107f605783ee83f3357c6b081f903f9091e1238b10818f3994063424784ae2c52064ccaf1a6e01bc2ca82471056394446a8b0d01b20dfc25a80c88347399418881a30279031e063813c85b32c642fd82a512a20db216ac7830b490b46422805680432c4c6578595048e00844ab8244859703942ba829e85832c343f4883c856b062c22e40219b3a32bc2ca8b09048e1dbc01082b483c73aac7288e591cda0d940f1872885770d043614245848a03fa155c7611139006e732801a81b3218c06c4291850a267a109c8ef1161062e663818b1a9634e45868caf1612084c1e2828e8507167c3f48a7701d9084e69c8cc7195e352c0c582130bbd03661418b1f162a1e2458840a381b2028c2bc412b9b3a36942468525058103966ce8caf1a7201bc6c78da516262c3445884c502560c040728290853b32bc0378d8f1b4a2c2424682e307e2175a02accc71b3a32bc2a98d850c122c4c584829d00a9084e6638b0b0ec6084a016c37f06f2008c110853500590a7e6578b09082a122a145cb1904ee0a2a14cc52511f90a3e47e85250621076e58c83f50a5e09ac0ed4061891615d42928d3900c1033658c89a301990a1e58c8367134617ec34d81f106ae021448f4283962a2c443c48b11162e0a0c5848287162a0fac58d89a30bf62c7429783f50a22149c291828f162e2c441418b1507d6242c468428f87ae20b446841478a5e0fd40a3835b07d62c244d185fb04d60f5c41688d085171b342c6428796222c4c3bf8b148507) (ReplayFast.packedGroup 6 0x1e2458a4161937224244438a9d05de0584368836703e217e401940238a9e06dc0118220825739947288b17162a00246a58dc703b204aa110c221087909760678f571eb211d41ae8439047a08ec2364253963a094c58f854d10c60e0a129c7891629093658e873910c61f2a083cd9d020d092e58f837d1261092658e8b190492218c3e541d385521dac0e942498f122c52123c0610b4e153a106ca9d16160834134419390e62a740c9836a848b2c7411483070f2e0fe211bcb1d0a5e0fd4288852b162e0ae41e1832d0f2e0d84385845f0836108421a4229953a0c8c18d86b90c29086e54e8d37161a154c1ca8cb1198e16f410d4223875a20820e4c0fb137209520bbc5bd039205da00ac65b0029086e27988051065084e3c48b1e83e72c7423287f683ab2c642fc8963096105662e0815881c3075407081f283f72c7429783f50ffe1d140f441c990161ee43a5410d961a34dc08641698e0e01c403e8168809f29dc02781c883e72c64484898d0eee04220e5cd9d03962c4c6a582990aad07b66ce8b131a962c3469b81b5072a0dea0e4c1c9163102060408b18833329dc3bb81ed14b9028675083790332017405041999d420de438a8ea1163216240cc824902510736586859d0eb61b2c0e641ed955607a63ff864483c704bc0968280839b073458641d99a96072c1474107820e13120e5cd4b072a11dc3c081ca820f041c37b8482839b16742be41c9931a0af208dc3fd0236010a084c10909e1071e2df82910f3d06f66a582830eae32c40de864a809f013c58641b78a9e046c03041b58206352c5868d370aea0e54241419b80ca09740e44107998a041c0cd8b0a835b0a4c16641959cca0dec38a80c080ab39943018054818305542a7802304420302063ce51018d062e6c28d9d0d6639945898b11098a1c540c541879056061a0c5c54f1022204c110841702aa153c12688fc81070794041407982ce206443f8078830f0cd410981ec80170ab4005417b8c02002a0bac08b0c0105c619487e481cf3a840aa8ec10392039c068c84b0f52034202bc84b00ad039e75080e6819722c406541179b0a09b2056cb0b1386045a02bc34301590156732805500ae0b9c38a40db9cca155406d40ab90963b041a188190c821ea405540a39cca00742a380a282df2404031806f02d3059c09140c78346127c063415380aa015c38a88111026105c458406183ae11ba023c047112e0182084c5d506b5039e0a980e7021102260e6821b00c6022409141578cd225ec39741559cca088a0a9cea11632206415381099cca0422044c16700de02242338f450e0d051e0b3837910b601ba09ec3f506b504ae0d182ab0b31046e01182210fe5044654e888c82030d9c3b3815681cb075c11a8e5080072c44584800312fe2c2a06dc3fd05ce010a068c34301a1020e383808280fb3d6c03e40d99b0a1b1a051c5eb0145034632780aa814701a41bf858910960d0c2aa854f1d8220643d4864f00c6028c28040c98b12212c04f40a1904e212c05040ad8f52193c03181230147059c092806e814324040ec807100de094a041cf5b0105027e480806f02cd02662ca809901fd022e08188b908c502267b0808880fb3d8429840719ebe05a2037cf5f011101a672d860480c73d9c0b740618c36071a02ec4ed038d015e18c862280ab186c311405186321892023c61b0c4900ae0158924808b1a9c49240438bc2188201ec5c502790086010806080671e7c16a403180ba2c4a013c70908ed00861228658803b0c540f4401b905618440f440039622000c3c48b14802f1a343df4003848e000c58e8349002e2c4c43187ca802f2c443bf8b14801f3d1c79d8f4b1ec209cc023400380061db45884003962a2c6c588886316122c6400183a10036091c58e800f0f0e000c06c807b0616112c00b401b8582234200bc7c11539000e00b8247163a0fd4584800316322c4c007824b0f0e139c2fd87dd0a5e2a743c485110a4e0514402844b015a0d640f5884f003615342e882b1021e29d40df83d70b4a25844af896306ce1bb416981110d621aac4e082a302a5006e657859516262c7458480031632113c123800f0496139c3c380170f12361406885750fba17ec1fa852f0a22149c402844b015a07ac4278469198e00840a2826d08ce3ccc7718eb71cca15746ce8ea11e8e036412d8071134e3d9c69b82e5053a363c18a81e91b4a13b40db801b1b8e032200dc0331631005e06c8b0d163a2c240018b19089e003c58982471b0a32bc2ca8d3900de176c3cd807b1ece3ccc7718eb71cca15746ce8ea10f1208a46638dc701ca0a7432985c9003600c4022400f90c6007458480031632113c7718b110fba32bc07f8d4b01e210bc732855d1b3a3a847a38b1d002e2c3469b85750aa610fc18a81e909da1e243c28787004e112c05688d107423ccc2338eb71b0a015431182250062209c2c48641109624047af804704e63ce440c8ec11d5607ec6e388fd001e06d41e74033934608dc0ed40278f0e20040d589c30e09005e1238b1d162614bc00e8b1900062c4401e83f506b609ac7998b09089e3b8c54e855d1d4203643c487850f0e055422583531d6e010c019884f08d2331c00b82c3117e028c01380ef0e7610dc24b80110d09005e2ba8b1d16221e246c28467195e03fc6a58f471ece371c00b4043807a)))) (q (q (ReplayFast.packedGroup 6 0x1f43838f330066219a024c0671625011e0238b0d16362c6458e8a9d100202ec4468f470aba3a8475b8d4b1a6e098c2ba881b1cca39440bb8d9d01e220ac2a588d50bd6119c6c2821b06520654266819b0155011e3bf8b12802b2c5400a8789163d00be58e8f4708ce19046c2806302e2051c09140159b0a041c016802f163615741a48ea11ca22c5458b80011b8e00246a58d3704c62c342ba881b0c02331c1ca80451056152c75b85eb1dc600547998827163a119c7a38641008e05c419483790b12212c48080710246059c03e870710323b043bf8048802b011c083802d005e2c6c2ae83491d42394458a8b170002371c0048d4b1a6e098c5868575103618046638395008a20ac2a58eb70bd62e44771835716161d243ed812510ce29c43708185002a045465880331d42098c40d8601072a01144158e510dfe0de458b8f4701ce361417f403396360d9c02683a115922c5c1e18b15153a129416180330cfa17e40f888fb01862342023c7891629010e58e8f4708ce05a2017c107021e054c7998b150012352c0168165042e39947288dc71a6e098c5868575103618046638395008a20ac46a802f0e2a010c58b80010a96011c65883f71b3a2c4c585874906922c6c75b8ea10aba162403082fd00ba3b04041cb1d1e8e119c48086411b0a01c40d181230bca020a0a9cb15161a0fdc5898887005a219c538804d0f562c74297886302370e6c2198510821f1e2458a4015962a219c58687db0029041e58a81070f122c7a083cb19069200b207ac6570e75025669c8b0d1b0a008a02ec6171d6e3b02024cb131b3a39446c28194805b2c54016877f162500b658a802d0f122c7a016c02d163a14bc7a38b150012041c04a8ee304922c5c0008e511a96371c30589b71616331c34c81031cca03c4415854b11aa046c0248d3908ce08b402e82c712da1dcc1b4847d0f963ccc2a48ea1163605bc0ac80f480bb2c540048e51049202547718107005a2c5c3058b0b0d3200046e389b71a96331c08180f11056152c08d8f47163a012469c822d1cca235406783c3075209d42a48ea116363adc0ac855d00ba162408787891629043e02b881902de3b02024cb170096041c58a80950c162c2c067835110061fd429783c304921ce412588630a8a15243c287870562112c20784ab06d2043c28881190e4a29d42938523128a12fc0e181c1037e054c02486e7163606a40e74153962e012c067869907860ebc33e80fb07aa2c6c2518277067e06bc2c3411b9b8e2c544db8d4b0c16331c08180f11056367458e852f1e8e2c3469b81ed036a1ce41ca88630f0a1e1c158844b081e0da42888f330a46119c7508d8506f206540f0855d163503d62ae81e0805b2c54016863f01ae2c5c04a83c30f0a2c6c04f82b9075e2c540048b1d07ea14bc114809f953a16f4419402d962a2c742978f470012041c58b809507863b8c12480011ca2352c6e38b0b198e1a6408181751cca2a7408d804b005a0b1c4b68049058a0afc20681790ee6116428885450a920e4429384ab06d204647998467078e1f2c373816310563a8412c854b11aa03d469c815902de07842ae8b1a805b046c58b809516161a647328b150012352c6638175020622e47a38b1d020e3b8c12480011ca2371c58d8eb70aba054c04f8d39072a00b458e83f5162e046c0a9804b163a14bc21988630a2100b6799827508ce0f1c750882b0a9623542f588270c82018c091816700de2404425802d0b1107862708065104e212c320818b9202018c03780da82df0e546e3876d031505661ca8dc7005903d65858b1501ae00243ed80670e3e1c8c0d487bd029e12a43e8822f02b21d3a016c76d0059027e124855d012a2c5c58a8f47163a041c77180011ca200246a58dc700ce3674018882b0a96027c1b483a101ea234204fcf3304ea119c7508d850bd61acc41381870c821624031884b013e048a0a9c7891629046e7288b17012a2c2c34c8e65162a00246e38cc7161a09240838b1d02de019c0f687151b3a06d42a485451a9605d40818d37072a15d4022882b11aa00042a58f471dc62c6c75b855d02a61c0408d8b1506d20e8407a88d082373ccc23388270c82361403186090246046c064416f962a14bc1e187890495041e58a816f162e0254083854d0376182c585416f8f122c7a083c2c307862c5406b83a90a9a15a2020c041005200d206dc1670245031e58a80091a9634e4662839502062c346e3810680470e5401087150045025658b80c705722c5406d80c7163a093c0b7897910c62c7c3dd852f1616033c1ec805f162e2c7413783cb0232024c0f7835d014e0254277809103c2075e19083250be105be3c48b1481b72c541278b0b018e2c5c12b854d0461031e58d8b1d162a094c00481e708ce352c1278cc702ea040c58587491e6639947a3824d1d4209247288dc70aba113c658864b036e0f1c6c2882b0036235406380210e2a0cd402380c11a72008c03282fd0c82018c091816700de240430b8eb71d81031e65881e71e66093c6638e511b8e2c3469b821707ee00bc0eb80db02aa36740238065018e0bf42f386410c2e05ba060ce511cca32c46e38b150012093c58587491a96192c66380210e2a2c740f384671e663d1c1fb8d9d0182019417e864100c6048c0b3806f1202185c75b8ec0835f08ec0d7842a836f) (q (ReplayFast.packedGroup 6 0x2c642278cb1049e331c3da8dc7002a24244c688710e1e3614010806b002a2c5458c8b1d08ce3d1c2ae8ea10a8e3994004824f089e32c406f861f0bd63ccc6e389b912121b5432388710052352c66381750206036441583350b120bf4320816d0dee01240aa8ec10c2e240402181e50bca01b458a87db14ee1b7407688d103822294251406d9a7200f43bf8d9c80d7218c08440539c9e1c542a78ec10c2e240402181e50bca0f240268863021101360b680499b8e23f40fa8476808f005458a8041163224244c682090a76191c2384041962a223c0464033962a0054431803303be2c644c68b1d161a15340ed803594ee0732019c69d002a2c5443181df006a00cc58a40358a9a0382019c789011900b66a5810c80472c6c00a8b15163a008c58c87d10aa100a658c80b50f1d008e2728b14802f01c43838032802b2c5400a8789163d005658a80150efe2c4a00ac02d162a2c5c004801716162c74297824f06aa2e4400a82b90786182c06b82450755005e58a8023162e00b45c8801510b2221c54e824f019e0f6415c8b1d0a5e00d458e852f162e00b45c8801510b2093c06783d906a60d5415c83c30992101c12880170e0203140fd8153005204dc33882370a3e144201ac3cb090e04643dd8093029a0d740538091024e075c1b740238efe2c4a00acb15002a2c2c58d85bd153a182c31f87851065005658a80150f122c7a00ac0150efe2c5200acb13005a00541a48b19163615747508eb71dc63d1c58e8023162a002458b80011ca2352c6e38d9d006a25fc663810301e220ac2a585eb089a011c02040359b3a00b400a834916322c6c2ae8ea11d6e3b8c7a38b1d00462c5458b80011ca200246a58dc7196203fc078882b0a9617ac01a8041005a0d2458c8b1b162a008c1d0836911162342023cb1900460e841b4888b043d01067998467104e361432086b300c6061c0648122806b1e2458a4015963600d47508b190046079c7998749036e157458e8467162a00246a5824f005a0594658864b198e05d40818f47004600547328e511b8e036475b8d851056008400d837900aa162406082fd012a190402e818a806b0d240164023962a008c3bf8b1280472c540118789163d00ce03e80da804700cc58b8015095a012c58a8009005a008c1e18b9106a622fc42b831d05860bbc58d8049005a008c58d8b1705860054256804b07860bbc45f835317222c7458a8009153a033c12a8035198e22342de8787023a0b241b88671040a057c15d4035806a1e2458a4035962e00b40118b91019e0b0c4a58b1d080e005425688bf1102131c18e88571dc600d40198b150012040c58c802d1636157475b8f47163a0d5c7508d39162e005473280011ca2352c6e3804d0eda03c4415854b11aa05642f5858910960d0c0208f3308ce08b4480816f0c82011a026cb150012352c0ba8103019e1d240168b1b0aba3adc5c88b1707863d1c58e8d39002a012c73280011ca2371c658808704ba00ac11e882b1b0a05bc2a588d502b2066c02e8ec10bd60d0c40c86410f52003c18f85e502561dfc6ce4049961620040248b0b163a101c2568881098e14bc05883e107ca0a8414d822d100e109c05f87908093095406b85cb0d29011e0388ec100f2048a020cb1915920e8429c80f50cb6087c44589448047008c1cd802c80472c6c58b83c3110e2c54004824f161600b401a8b191d42394458b80011b8e00cc69c8749198e352c0ba8165196200ac415854b002a399446a810302b215742708041095a012c54e87d305de1b4429a8023162e0054256804b05de1f4c58a8009049e2c2c01680351632033c0b28033153a2b240b088bf071e0854043806b06ba08fc0f780fd09de125404e85c104860642011cf331b0a008c0cd805d05fa3adc69c824f198e2c540b28cb11b8e3a8476080830efe3672020c789162900d61a4802c80672c6c58a8b17002a12b40258009005a00cc400824f125a1e1c109871d07862e441aa8353117e0b0c4328b1d05de0814203836f0d2a0acc1648255098e014c08e80b100d900ce58a8257002a2c5c256803316160fec1e1822d063a0b0c067804b05de00b41a98b9106aa19ec05b804112960eac1ed804703623ccc20b8ee31d6e22fc58a80091a96331c0ba810316322c747a3852f08ce036407781af06de053c01a8113021610e458c855d1d42394458a8b170002371c415854b0bd6209c3208d85005a244400a804b1cca019c6ce86b3030e22c42c4871510962404038812302ce01f438388191d82153c071804910c60d6a024c28516322c543ed858701ea0d9c43181451011011e58b82c3002a012c1fd8433008e137c58a4047963a14bc431851080832c5c0168b91019e072400a83fb162a2a74443816500822c5c00a804b005a05f458e852f10c6046a020cb17078612b402582c305de0d4c1fd8b9106aa19ec05b80cf045a22fc58e825101de0dbc0208011061a239c3f6833d02e606bc03f4033962e0054025868a802b2c54004802d162e00046e38015049e1dd47718b1f17220d5c1a4804700922c540048015049e3b8c0168b0d0eea2c7c1a48b191636157475b8ea11ca2352c69b82630aea206c54e888d06ae200405d817701e22c5c6e38d851b3a1acc0c3858910963d1c10d81951d8220643d48601003617ac1a18b1d08ce1904038812302ce) (ReplayFast.packedGroup 6 0x742f58f4702da012400a85471cca05c419a858910960bac38a854f009e1ea4327800f063e17941e488fd00122a7458a8111198e00fc37b860912263672021c3951962028c69c403f8012352c00a8003037a1a0201cc0ed162a054458e840701a1009e17f802700ee34e2012cb1509ea03b407b808706aa22fc58e852f080e01ac58c801510e62c6c38783670006033c04684a701de0dbc32e803f0086009424e85c106d6082c2fc80a1013a10a429380b1017e110401c827f040e268c060809703de0f540858105015e161410183ef047612f207ecb150efe2c4a07cc155009d03de58e80ed080e034207ac467002d01de03b8d9c81db095c58a406b962a01ac22d404980923b8a035c349163a0fd429180ed1626218c03540ed8efe2c52073c015153a1b7a071c55303420e52070c82701c1037e58a8b110efe2c4c06f8b190692148c132886300d62c72070c85b0099037e588845b1629036e00481d9000502d600a82870169035600180090395034e004833681a316a458a40cd934204e2064c0df0005031e00984fd163d03064c6815c8043008458840bf87ce071a05dc5730029010627880148053010401440b7827a254a05ac015019a2c7a059c0f7002902c61ad8952800f001c001404385ae010a055c0c70005029e34e8002814b073400a40a385060052050c3ad002902760d38014812b0e6400a4093848e0552048c6550029023e0ef8014811b08b400140898cf20052000c001000501be3bf8b1480c72404026c64100c601bc0268122810f0d5c398400b9b0a2c440048d4b0015020e6c28b110012352c1564015802a000a026c04d02cd001e0268006802f013400b402980522c7a017c04d005d020602680a080ff01340684057809a015a03ec04d0145003e026800e80c70134031407b809a022200fc04d003d01e6026808c80e3013422c406d809a1f2a035c04d0ce90166026847c809701342884047809a1732008c04d07d100360268382800f001c00a8b10800f2c7c2a682c3162a01b403585271636016458e8071161a011c256804b00f6003403e8b1900fe06ec1ab84fb06a622fc4398a9d0cf6001c1428079163e153458a8071161a011c036806b0a4e2c6c02c8b1d058601f403f81bb019e22fc008868f16221b9c0a8407991c621d4424818301021d9421881b880e32c7458f854d00da2c6c02c806b0a4e2c541618071008e01ec006807d163201fc06781bb06ae13ec1a988bf10e62a74387867b00f216ec0088083162a011c2a680110dce1a3a041c68f1626081403b889103e20d9c2f68489090101e658e852711c61c9c43a88491132060c169808080e32c7458f854d00da2c6c02c806b0a4e2c5403c8b1100e20d240e94071953a002458d8b1900e2242c488826b037609a45894081963a238c39387510fda23e40c0817f0842041203fcb19163e01ec58a854d161620042de807f00f62c54439820c80ff2c4c135815b032501f658f876b10d6138c06b856a80f32c7c0098b1080e32c6c0ef822280db0fec58f406b8a222c7c58a8b1d0a5e054458840599386111c0e4404f809e2c6a029c00308020052027ceb70aba124a026c88f1629004e00c8002801b000c006801301a61a3a024cb15008f011c1448b1e808f000c00c8b108087067c06a873e808321441b9403b9a9609f2011c023007625dc334403b8046055a019c5970269006e363801a80130024001402995ba2c6a011c97312ea1cba004c0091629005e480801680332c5400c877f1625006658d8b150046093c014805f16160f6406780410032005413280331212263409c887d02422c742978047045a010c36a8351137626cc12187f50dda2cac25c828b0166089c0f48429033202742fd82850986135c386803b0dea01241c280fc8093096c294820f04221e72021c043162a00540118033003200a4127805f163a14bc023822d0f762c2c1ec80cf04ca177454e8141009a2c2c1ec80cf014e04b40cb812704860c941908049043101360f4842903de130c192870d09de047c26b8133026203e437a88db03f901260c08450808f24244c6887d161a077c53b8199009e07341058bb50d3501063c48b14805300cc2ae80150a8e399458a80090046093c2278cb101be187c00c8ea11b8e2c2c3a484011a72352c6638175005620ac3258b0d10fa0c242a88647011e010c58e8d8500420cd427084671e8e12ac3878f33131a01047328ea11a96371c0aa8029012901060cd82fd0c82018c091816700de240430b8eb71d8100a60268e4f115a020200cc015004600cc2a884011372035c014804106922c341cb83a30031010e00a8023046900ce0198b19073a010458e88630f9500660118b15002a21f4255811906d20994291824f161618e400c8b1d0f96171c01c81e300b213bc33885c104f60a5a020c789162900ce58c802984ca08ac3c48b148047008c1278b0a80472c6c58e8029099214bc01984a707f6008c58a854d019e0b3c1ec82510ee2093c0ce88bf06a2017c1d981e9032e04dc15782670e1a06b410780a480533adc58e8015162a010458c854d137221c42a38e65008e119c7a383fb1e6624242ae898d1d4200cc3a480091a96371c127870f089e1b546638cb10c8e00a408181750f6a037c06c861f1b0a20ac2f58021066a162417e864100a61d2458a80091a96))) (q (q (ReplayFast.packedGroup 6 0x2f4043802880772c4c0378b10807300e40028b10807309c4589806f162100ce69c8263161a352c07f881b02060ce4658402796222c6c54e8019163215746e380091a96331408180f1105622e4329800516162c54013862f1962190c771863d0c7e035c2de8801162614bc6ce8ea1000622343a581810056007407382290e1a3ccc3dd84291b0a3adc49e87630d661ed43f285c90bd6209c01782391c9d00ae58a8801001216f43a58181111a270c002801500322c6416781d10fda0c6c1d3813f071621cc46b402780562c540138b1080570054588402790e62a74585880100122c6c05688491359006600c8b110012005458a8b1d07ea0014012801d0692000c1df8401046a0ffc58681190a460d1c140802b162601b4013852f00be07fc114856280571dfc58a4019800600ac00c8b10805700ac0538005162100ae2a68003162a2c2c58880050d6e16f406b8b1b048201e45894025804a004c588402783fe080458886fd0009009612b8b10803b0074588401b9e66006a00ec77f0056009c5858003002a2c74589801d1d42009411a8f32804b009c58580030056004c00280090d32393c6e380250936352c663810301e220ac2a58d9d1e8e2c7477180f31d6e0ddc2f5882700590076009801d000900b6233804d1b0a240435980ca8057116c5884027804e2c6c1058b110012200443981110cc61a0c1c5818f0152213c31b4027802a2c42011c55d051900861bc84e0803b0d2415b81ff00d9003e0048b10800b0014007854d08b62c52007c0091a9601ac58c80270c0205ec6e38b15002a39942008235153a21cc0668d391e6629742b7802d1962003c2de8801049e182c088866301a63b8c31e863f031e3ae40f58b1d1e8e10640e080d908ce123c40a89270ace1d3433f882b003a025435a86870cda17e42e18081198a008c37f400f801e361400a8009046a3ccc0098ee30a8e01ac58c8b1b0aba3a846e384011a72000c5858749005a32c46a580270c02331c015882b0aa62c3401083351cca032430f860300a2209c75b89b70b12367442580db01f201ea016cb1b00d63a846e380091a962c64013876d01e220ac00a84011a7225fc6638395161a367411a8b1d018e361435984c5066a3994301854704c6194c30f84671e8e3b8c799855d00a2209c026890110963adc2c440278012352c04c808b1962331c23f813a800b2c540048d4b002a2a744398b1b000a02640458cb1198e04440d580dc800b2c6c0358033012232c40028b1500120054275802d1a9618040078f471d6e2c642ae802500263b8c7508dc70a8e000c7328a01024a0364415801d00fa0cd402a858900fe013c2a787151c9e00e40b686f7022200dc47e8b0b198e1d246c28026807301ac58c8015106e2b24002887316361c3c54e80b3038a039c0ea889f018500ce01680091a9618047a38b1d1d6e01ac58c8b1b0aba0014012800f00263b8c7508dc71e660364233882b003a0cd402a80e0805b371c019802d0aea2c3429288b1162a1dfc6ce88d280670054004800510e62c6c3878b15153a01ac6a58037007216f430a878705ea037442781ab1962154c69c88ff031e00ca01cc037002a21cc58c80091a96000c663864b072a32c469c89a30b3e29dc10e80eb0dc6244c2684037962a00246a580030222331c021864a805b371c6c28170804b00246a5842e8037119c031400f88b62c52002c01510e6002458a80051616200458d89c30e6e181c234814b109e2342003cb1502d60052002c0ed000a218c0034005805a01ac58c8025161a0fec0078009162a2a7430a801514ee21cc58d870f0006033c04780051636006c043806b07f602842938863008e14bc58e400586d620840f8866f0b8203ec00280c109de2c74248835d0a5e07ca016cb150efe2c4a00dc06b1632009458683fb002a00244398b1b162a2a7400780030026033c0dd801b01fa0214050880506b216ec34487d10e95003e0078b1d080e034407e401b802a2c3453b8873153a2c54047806b163200dc410400f804a00fc043806b16322c540478b1b002a21cc38783670006033c3a4803900ea36746c28dc70012352c5868d3704c6213430086c71056021c0358b191636157475086b3116200b419a806500ba004c771806b16322c6c016804f1d423adc2ae80091a962c3469b8263109a18046e3801b0bd63d1c17587a90c9e3d1c0098ee300d62c6458d802d009e1ea458e855d1d6e3a84007831f0bca00f46588089007500f600a8b0d14ee002454e8b150fb615d40478d3700d6371c6a58e65044a00f447e8cc7079216f431580bb031220ca01fc067162500ee79980f480730054439870f153a000c6d88db304661f34097836b1042037405c402d80d63a8400a85470a9e00245868d3704c621343598a77162a1f6c2ba808f1b8e399445881550e2a23f4727802d0c1202ec663803b0312027a012c0030e9201ac7508b191b8e2c540048d4b009203b458d8eb70aba00940b686f702a20444663810302f600e445f8b1d1e8e00fc0d286eb0dd23d646ce80f1105600746c285eb0d6622c419a858910960bac32080451e6603bc1d0861d0975011600b804f02aa23f4304804308ed00fe012803f10c6001a01fcd85162a0024727806b1d423adc58c8b1b0aba352c0888cc7020605ec6e386f702ea2a7401f80451056) (ReplayFast.packedGroup 5 0x371c727800d00162c5458e8015001e352c00e803302f6126c69c82630bb60364415854b01be157400c8ea11e663d1c0128ee3162236140088dc71c9e00340058b15163a00540078d4b003a00cc0bd849b1a72098c2ed80d91056152c06f855d00323a847998f47004a3b8c00383790042209c00d884b1d6e1622008c25f06f20084413801b10963adc2c44007962a36145888015001e352c69c8dc710c6005c0b8800b162a2c741fa80070a5e004428d80590a9200143dd8013011a009400e80030ec607dc0fc864508520ee41e983130e160ebc0d98694802f038c1ca860b198d001e006800b162a2c7400a800f1a9634e4131801300323a841fa8f331e8e393c0128ee3003a037c6e3808717222c6c75b855d0066176c06c817b1056126c2a585eb104e006c425858906f2218c5888d8504be14bc05b80a1028605c401b8553072a32c46638007016900560058b1714ee0ffa009c0191d42002c58b8873001a3ccc58a8f47163a393c0128ee301be371c5868d3700b6098c0098d9d022e126c588808300121f6c6a5884d002e1c6400a40178aea00c475b81291056152c2f58827005a00bc371809b0aa5004e4898b10801b002c11a8b16800b0014588400b80160014588400b8016021c01d8b1d0a9a218c006400b962200ec58e852f080e002c431804a801700ec03c80270a4e005458d801f008200a458d8527003e009c0208b190012004c00a803b163a14bc203800b0a9a2c5400188bf033e134c0388017019a2c2c0398285100216c40c084b30eaa1d2c54d8100805300d45864027963a132401d852f080e0b3c005854d162a023c45f819f00e20a4c2af401f9632004c58e84c9007614bc20382cf0016153400186c5003e22fc0ce85b50526157a00fcb15002a149c58d80a1161a023c53b80a503e2218c58e8b19059e000c00986c503ba2c2c2038b1b0a9a00a40134017807615340c680708017002c0048b108017002c2a68b1d080e2c440028279007614bc431801e8017153458e84071622001413c8119162a0b3c00a803d16322c6c01d8003094e0294047803f16222c542a68b1d080e001413c84a7011e04640528b0d002a00f458c8b1b0076002c65885f70169002e01e8b1916222c6c7a38b1d08ce3ccc0098ee30aba3a8475b8dc7001600142a680c51c9e126c6c28083080e09e42538d3704c6352c586857510361b1c415854b0bd6209c3208003007200ec3dd81490a5e154c0b883790b12212c00b804f00c20bfc6628a9d019e00aa01fcb0b007e033c1ec80c103b500fe58583d90006033c167803b03fe2c4400984d301d2077201ec079007500a630789c31122)) (q (ReplayFast.packedGroup 2 0x2c5458e80111b0a037c0018005000e009434c8b0b00122c6c2ae8eb712fe32c40078ea11b8e33146a58175020603644158f4700020cc47718b0d1a7202ac06a85c900d217ac1bf800d1096015c1a1804f0036039404940118efe2c52007cb15001e1dfc589400f963a0d24431806c801b008c58d40079636) (ReplayFast.packedGroup 0 0x58a8b1108b62c4400580530016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000008000000884000000000000000020084000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000008000000884000000000000000020084000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000008000000884000000000000000020084000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 91, 101, 170, 175, 179, 207, 230, 235, 250] 0x400084000008000000884000000000000000020084000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
