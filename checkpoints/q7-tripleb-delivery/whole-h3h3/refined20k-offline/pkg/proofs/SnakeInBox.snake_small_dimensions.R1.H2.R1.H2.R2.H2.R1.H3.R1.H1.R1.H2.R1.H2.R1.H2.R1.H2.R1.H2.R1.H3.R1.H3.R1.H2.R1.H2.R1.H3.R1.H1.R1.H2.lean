import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1478de)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc576)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436851) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2b7)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15b6af292)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1816fb2a8)) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1696cb594)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe619431823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x156ea6290)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0x10316d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a6ed2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3584)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x104147) (leaf 0x114a27)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69853)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc78881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1e22c456831)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16f6d729e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1546a128e)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1776e72a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1a432845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63746d89b)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4294)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1857032aa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a452825) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1498e2)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17def42a6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1686c929a)) (leaf 0x17a2d452835)) (.fork (leaf 0xd619431843) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x160eba296)) (leaf 0x1762d459833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11718f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1508f0)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1d432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e195) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x79072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15369f28e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1722d459895)) (.fork (leaf 0x1021842e859) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224446889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3346588d)) (.fork (leaf 0xee1d439863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2bb)) (leaf 0x1161bf)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14a8e4)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15587a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xf21d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0x13224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4f01e)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x157ea8290)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x19222424809))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x153876)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1141df)) (.fork (leaf 0x1722844c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4586)) (leaf 0x1722d44a835)) (.fork (leaf 0xce19431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f636c6989b)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f478881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x11318f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1161a5) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19a32462845)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17e2844f89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x73066)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1488e0)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152874)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x164ec2582)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc31853) (leaf 0x121812))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15e6b5294)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b899)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde19c23827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x10d1ab) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14f86e)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15a6ad292)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x168eca592)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x104169) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109153) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b434865) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152e9e28e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1518f2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd296)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1021842f821) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14224446889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c436831) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2b9)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe21a433865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(start h 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14a864)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x181efc2a8)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14e86c)) (leaf 0x16a2944a835)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1576a7290)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17aeee2a4)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4298)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c698cb)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239471865)) (.fork (leaf 0x17627c4d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16fed829e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x72064)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148860)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1776e75cc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432845) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1422644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10a175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15deb4566)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16ced229c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x159eac292)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x168eca29a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431823) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c631461883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da344668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0x115195) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153ea028e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2744888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x176ee65ca)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be36c6789f)) (.fork (leaf 0x10d197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d42a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c868)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e851) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xd219c32849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 46 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15d6b3294)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x15224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5602c)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149862)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1538f6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14d8ea)) (leaf 0x17a2d452895)) (.fork (leaf 0xe61ac32863) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a625449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b8e6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646a859)) (.fork (leaf 0x11518f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150870)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x13623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1566a5290)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1528f4)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5568)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1887092ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x10f1ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14f8ee)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15aeae292)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1548f8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb29a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xe619431843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23746d89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x161ebc296)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10aa13) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da334658c5)) (.fork (leaf 0x1021c436869) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2b5)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x173ee02a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7821a5c6ed17c50d161a18bf508c50d0e5f48805196a1ffa19fc46317ea115c2398bf317320cd219ec10d021e077a19cc59f014a09e219bcc6910c90cd647b8b0915950cce1db83b503b50cc64c48bec83372fbc4f5819b13dd0cbe3be859d17e90cb61d883af03b50cae85d90ca84cf099c788432784ce3c3a192c2671e190c8e1338f0a8643099c784423b8476387a18fc23b1c390c7611d8e1a863708ec70c43198476385a0b6c16d1c210c5e0b68e0e862b05b4706431382da382a188c16d1c11090e1218df0861f090c6f7430d848637b2185c2431bd50c261218de885fb002c6f042fb84da3622176c26d1b0d0bae1368d8485b309b46c142d78496358a12fc25f1aa50b4e12f8d5084c309846a2427784c2350a123cd3504ee091c69342cb84ee348a164cbe10c610ace5f0862e855f2f8431642ad97ca029c21980fe85531dec40142a797da147c1a48388854b1ccc39a8c04853f2fcc4798b0915990a6e4798b09124d0a560f4866b1372197a148c10317c90a167938f2904e724441a58bec84cf3c140008f0684a326944d48c04849f07ac5f4403197ca03fc018810484932f9c3e98c970fa109166ad8d5d012f19d404b8bee848737941058de682db3814703816b82d61dfc0b68bf482d705ac5f442419be6310c6fa41a39c42388c0cac19503462f9c3cd8be88477384c10a8e1481a31abc0688bea81e737446e78da318763692078cdb901e236ea005c00b1b9636e46dd80f7001609a41368dcb01e635e46c48d9b001609b41258dcb01e637346d88db31b4636946cb8d87050a35d207bcd8d1872363a079cdbb1b7235ac6168d6c80170a44079826d1b1609a46be82671ad2097c6ac80f70482090c12282490476002c86490c719d1002e0058cf6847708ec6824249849e343a122c2491a39090e1228d2c8483090469e40f784a2352a079c26d04d2092c12f82611b3e36846c68d8f1b1235e46bd8d6b1ada35946a98d4501e6091c1218d251a4e348468a80f71a2503ce69a8d2f1a6203cc139429184da09a41258db51b6e368c6d2827b1b3636246bd82859ac6356c6128d5c84f736946d18d8d186a363a13bc2771a22079c689427784863452139c70117c909b66bf82131b0109a612582671acd092e134826d0496091c1218d371a7234c46928d271a42345407a8d1284db09846a3426984be3552133c26704c209446a4426784be355a130cd3f0006350212fcd4d03d2353a128c241049634ea120c245048234aa122c249048a346a124c24f04923432127c24f04a2431c8628ce684a3002c67a424f8476340a125c241048e34a2120c24504823462122c249048a342a124c249049643148618ce48497002c679424984763402123c2410486345a120c24504823422122c245048e430c8608ce2848f002c6784245847633fa121c2411a0e090c12290bf217a337a122c00b19d9090e11d8cfa8483090412190c1217e3382121c00b19dd090667e823b97be33e2005cbdb19d500260048c95001508e60048c93001508de0048c910015089e0048c8f001508660048c830015001e0048c6b001500160028c15000d08560028c13000d084e0028c11000d000e0028c0f000d00060008c0d0005082e0008c0b000507a60008c090005079e0008c07000507865f08bdd1801077e5ef8bdb17fd07765ee8be117f9076e5ed8bdf17f507660058bd30011075e5e7800a83a72f2c00541c7975e002a0e2cbad001506fe5ad800a836f2d6400541b396ae002a0d8cb55001506be4918006835b2484003419f923e001a0cdc91d000d063e48b8006831b245400341839226001a0c0c8e1000505fe46f800282fb236c001417b91b2000a0bcc8d1001505de465800a82eb232400541738f1e001a0b8c78b000d05be3c3800682cb1e0c003415f8f02001a0adc755000505663a9800282a31d44001414f8e9e000a0a5c74d0005052634c8006828b1a5c00341438d26001a0a0c691000d04fe3478006827b1a34003413b8d16001a09cc689000d04de32e8002826b195c00141338caa000a095c651000504a63268006824b192c00341238c92001a090c647000d047e3228006823b190c00341198c82001a08bc63d000d044631d800681f317e400140f78be6000a07ac5f1000503be00385ef0009039e00385ed0009039600385eb0009038e00385e90009038600385e70009037600385e50009036e00185e30001036600185df0001035e00185dd0001035600185db000102ee00185d9000102e600485d7001502de2e48008816b112c00440b3888a0022058c441001102be1ab8004815b0d5400240ab82fa001204cc179000902160bb8004810705cc002407f82e2001203ec16f000901ee05d800480f302dc0024077816a0012039c0b3000901c6058800480df02b4002406d81560012035c07f000101a603e800080cf01ec000406580ee0002031c073000901860388004808f01b4002403780d6001201ac069000900ce03280048063018c002402f806a0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xbc41cb40fd97ca0bfc08440fb807a2f9c07d83bb17f103ee01580fd008e00941bd838317ea03ec09a802700762f8c1cc83cd007a2f9c01a803f000600a40f3810304de009c012803501fa040c015804706f60e0c5fa80fb17da0e345a4813500762f8c1cc83cd007a2f9c01f800303ce22643cb840b072609d4211813f03c2055c5f883cb17f208742ba825704d60ea42ad43cb97de19a44788959125e07740a5815907d909be5f582bf04de098c15e88ad17e20e4c13a86a10dce055c12b813f17f215d42b8857717de2fcc3b388f9154e07840cf8ad0877b22641de437b81f6009c012803501fa040c312802900762f8c05483cb01522f8c053837b07890f2e5f582bf18520bdc1e38a8717e10e561d4855a82072f94614810286f72a1c5f84275873219b41ca8bf0826b009c01d8be301fa0e6401e8be7006a00fc014802506f604d413a43bb87762fda1d3cf9f1f6909d65f58be3185209bc5f283a7057909c68058219201905f684c83e882e723e45f94135807600fc01e8be707162fc207dcbf717f216ec012802b008e03f45f483f717f200f401d8035006e00fc014802703ce106c21a827117ce2fe41dd8be307322264205813f17e224ac4ad8357084621fc5f38bf907762264211879d079605cc495895b150e1a7c05483d3026a03ec1e383d512e62f9c44c8bf917d209d40f88521081211ca09acbe903ea07bc624852d02fa077409a8a58886b2f94614810287f32a1c5f8417d97ea24240be842086ef2f9c44c83d306ee23c4337866907f1106e5f383c306f62f9417c8beb07162fc2204c173079610821fcc1dd03c21e74211427197d62fa417881f504e20aea1fbcbed0a520e321f6c3f9033e108211bc23721450fa611b90a081fb10241af80fd17f216ec5fb43c1960e2c14602435f952210d45f640fd807a2f9c07e8bf707762fe207ecbf706be0f0420480fd015200f45f3803b17c600fc014802717f210fc22183e907261d9c5f9845687d3000c01f803b17c6102405480fd07820d7c1f4844307da0fe40f0813f0dce1a845f843ed86be00ec5f18409015203f4013802907da0094015804708820fdc20d4441807e00f41af803b17c6102405480fd0782110c2098003004e00a41f68bed07d20094015804717f211045f1813f0dce1a845f8444183c2067c1fb838f0a561084239443f916a23041df442195fa2fd21e4c3c90e35104e1e384430825067e0cf81af12ad104e5f387db0fd61f3a1cac66707290afe5f582bf18be0aea205cbe311321a7c37343f9830606344ab43ed878a10845f588c1042e0aea1f4c6c90da2102c1e4cc9d0e390d7e204835f15162fc21afc35f17ed0ca6194843e86bf2fe4231800307920fa41f68bf9007e0094015804707ee2fa4209803b17c6103401e8be707760f4c22283c10882078420480fd01520d7c22382f117d50d7e5fa800307920fa41f68bf9007e0094015804707ee2fa4209802700762f8c2068029007a2f9c1dd83d3088a0f041fc844103c200dc0f381f506be11241df444797ea2f9c44c88bd079605cc1e383d5088e2bf44be897312b511260b58bf517f22f9c44c817308461e742238afd121207743348bef0aea09c42ad444797f211ca220cbf90cde2fbc2ba8440888b23cc47a88f117e62fbc2b783da88871b1c367871a88830f6c22b843f91fa2fca211cbe70f9e05bc3e6417382e62f9a205c6c90da21c6a1e5c3cb17cd0f061e08409007a2f9c01d8be3007e00a4013840b081a2fac1d088ad057a09bc15f4421952218941e3441b97da147c1c743c387862f8a20ac69b0cbd05ce0b981710f95104e5f68529071d10365348bf088170e2c5f843c3875e0f0c1de83a0881330ac5f244078aea0fae10e855a87cf1b9c4ad813f06ad0f96419875887c715d42ad43e197d214a40f743df9016203c60243d7a08e132c82443d592d225dc4ad43d392b233344ab43d1945a301211bd09d046e427a1e6c03b17c6025c0538be5007a2f9c01f8029004e0e641e183a117d622b410b82bc86f70dec5f143c9879200ec5f1809707810f1e1e38be4878300ec01f803d17ce2fe41e08bf68797057c0b287ca878b2f9431283c48793029c5f2803b17c6025c01e8be7007e00a40138bf114d20e2c1d08beb115a085c15e43c78e2a32ac38b43c597ca22d434f871487430e845f143c397c6226434f86e4878316e45f5838b17e10efe5f5823105750ebe5348bf086f70e641d7889906f507d60fa8be8877b2fac456822505790eee59b8bf308ad0ed64c9899518090ebe5f58be3057e0a441d3c8ad07431b9465586e2873b09cc5fa439994d22fc21cbcbeb115a0d921cacbe707261d7c3b281dd03c224bc472895887272f9c3e68cb70f950a4e75682931d5d0e465f68985199a260a1c5cbe311320dca1c3c2bf17d5066e0cd8bee85770aec5f5438397da0dfc638838c86ff0e445f6415782ae1dbc5f942c5858a2faa1bdc37317e10dde49488eb12b10dce5f18a690d5a1b921b8cbed03c20d5c480898a86df2fa40b48521049d0db65f4877d0ff50d9610b82c486c70b1463382be86bb0d744694361881e102c0ef435f968a2d1c0f7c1ef17d10d76434835b90ce0d5a1acc9871992262a1abc997132207821aac6e917c50d4e53b8a8118090d3e50d834e86a3298c52d8c048337066c4f7834f943e)) (q (ReplayFast.packedGroup 6 0x7ce0f98be88523287450c8c0484f7169c13c426d97d6064c16782c284d3180c4ac424b849609a418388b917d109a645e8be484970bdc5f5424597d60b5415e424383260af202bc0570c522fb2120c10902b108ee5f3810905be07220b6c42514422fba0abc38f17d905560f385fa821305540ab8be681e326e44da81dc81db2f941488c2b0211034e7bd83a51ef9002e1208485047605b412f8e0304860b5c122800b049609a41368de11b9e378c6c6827b01da363c6c68dd11b9e356c6ae80d30d8a2f8a076cd631af603c46c78d8d1ba2373c6b58d6d01da1bc45f240f19b1235d46c38d9d1b6203c46e34245848a365c17e80f31b590b5e17e80f305ae36c46e4800b1bc512160cc8e2c8483390c72084851c5e0904718448584be37fc18b831f061f0664715425f861e12141758dc904be0b5c6d944859bbe0bac6e18db91b7637746e88c3d1b9d0bae12f8daf1b5a09ec130c2471b25097e12382451b31091e1758485090e097c1308483048d121e0d18d60890b11d46b84483890a120c5f28d2f0c5234c2242cbed090a120c5f28d310c4e34ba242cbe91a62017c69744839a5e016c69844819dee001c77c447f9e6a001479b447d97e23d0c1b58f4488f711ec5f2900108723ffa23dcfff06be400223cc47917e6419459c906288f3418c099906488ef423c209908c85f742ac11c90ac85db42cc00490b485af09146ce82fb08ea09a46bc424585da09140d182d6848b11d46ba41a39ab609145f180951ab9066671081991c42068c5f587a11c4506665f38e2303322fda142cf29050a2fd41a68f2685473ab41518eae88eb35ac0548d6c88e7373c6e887470e820782230cf751f123e2c7bd8f7d1ede31dc7b2445f8bfe1b9222dc93114d218044ac445991e2258222ac16b015209e2229cbe90ffe059409481e088a32fcc5668cc5159d113e2258869076911364f48bee82cb2fa408381650ffd112e435886f06ad0dee1bd8449813e077a223cfcd1f9e04d451f8bee888b156c5fc444397ca1aec220c8b50e2902be1fd80af080110fe3e78be6832b06543d08bea887b26ec5f844138aee2fe2206cbe50e3204ec204c72503c10bbe60182ef050e09fa1fcc6eb17c50fde613825a87db2f9c0c483e797ce05340fc81ce87870a240a6825c82cf059c13c405d8436020202dc05d00b62fa21dec0c70192076a1ddc47108de076a1dcc9a3135a07821b5cbf7126e0dac5f643af97de27bc66289f082772f9438c813b0e290e664f58bee87072b245f9437f85120a021bdc27904fe020c1b1c28b03bd0a663a18745180909d65858b07160a2c240f0873d0e7e3012137d047161a41220f5ca3b148207820cfcbf1195e29620c0ca3b146e29040f088191809056612b8c2104b504ce2858bf6820f1fec5f4410397d60be40c2836280bb01743158bec81fb3ab414c8eae81f719a437240ad905a20a4602407f97d22fb41fb852907c20e240f580ad00fe077a012cbf9004a16ec5fb403f925e077201ed0950b52425a01dc77d03b900ae5188a2b03c100a662381f0804b00f45f3803b17c600d4023803f000600a40158025004e079c07d80fd02062fe41dd83bd020e04cc1c98bf917ce06043b38bf317ee115a099cbed06fe0e0c1c68bf5169209cc0998409077104ce5f1839917ce2fe41de83c3075e2fd41dd839303c2067c0ac821d02660e644728959125e2fc2099c1dd0cd22fbc2ba83e7160216841d4855a820f2fa4015802501fa011c1f68027005200ec01f803d004a00d407d80fd0206000c0f38be917ce2fe41dd8be307860e641fc810702662fbc655826f06f6167c13a43ed87ee2fda1f3cbf9077311cc5fb43af97c61c8c37386a117e10dde1dc8bf10d4209aa0c0cbe3073206045f84305871a2fb20bdce5f1ce90546756828f1d5d04ce2058beb05e20afa083c37717d60bc415f4103820e2f9207ec0fb007a2f9c01d8be3006a011c01f8003005200ac012802703ce2fe41dd83bd01fa0e4c081876717e62fdc22b412b97d61e5c446410397ce2fe41dd8be3077a0e4c1d7812b17c62f9c5fc83bd075e0eec2068be302062fac1f38bf082572fb4099835f078610fc2198c6f17e20e3c350813903c210d4095413397c62f940818109060a10f45f58bf10f2e1ab41c5888d026605440bd81dc82572f9c5fc83bb17e21a842208bf502b22d240ee812b08260fb45fb8472888305ec5f8443597ee118a1f4c9f317dd05665fa877d0ec205641f483ec884704cc0a881dc82f705ec4978a588723243c5a2839088372fdc231440d97c60ebc5f8818197c624ac350895b0dce1c8c1ab417b82f606044ac43e792560e2c35683e687d32d241e58bf2857b0af45f543d595f6332457f43cd8ec21d621e5cbf7190e13e209cc139027e1c6a1d9d077044e41e21cbcc630579040e5f282f3021103f607d803d007600d401b803f0052009401381e702060e5c5f480fd17ce2f8c0018bf907760ebc5fc8be317d20d7c1d982f117d61a7c1bb8bef04de167c13a43b397f22f8c1af83bf0d3e0ddc5f7826f0b3e09d21cbc39717d9040e013802900762f8c01e8be717d2040c012803501f603f401f840d07410e5e5f48397188e07c42948bf6872f0f845fb437b97d60bc41df427586ee2fbc2038bf884df0ecc5f8826b9256296209acfcd08223f3a081c89917d6) (q (ReplayFast.packedGroup 6 0x3a2a23ac31908ea39da177cc610ada159c177431986220c64730431183320c4472641998612066471b457986ba2a4a040c1e9018e02241178080890b205c103848487cb1e8c552820b0efa1d8c1f24477918e18e2234ca970c6d0cae5a88634862f2f243194247848e0c5a13bc2471b7e09dc2348dd68613091c184832b1b810ece1d984768a7b14f423b4577a08641522b9d04520a515c682190528adf40848194569a04240c22b1cfef064d15867e58fde8abf3f247ef455d9f963f722adcfc91fb915667cf8fb68aaf3e847da45559eee3e322a9cf791f1915467bc8f8e8a9f0c747b042679daa099a2a5ced704cd15267548ebe8a873aac76045419d023a52005c00b1cd90c7e0058e6a862f36fc1844247862e091c6ca43179b2236aa176d0a505d90c3e85290a881ef03dc72a42cb81ee394a005c0f70016395a12fc2cb1c7103de2a0830f063e0c5c07b825f1c0115061658e3e8a7f0b2c71d42eda14e0bb211bd09b046d11de8448476892f421424b43b3a0c20eca29ed05f0765117682e845c88f7416c22e43279ffa0c9a192cffb064909c67fc827108f64012138c271202114ee7dd85399f4e14d67ca85339efe12067b4847f850a3d4a18ecf2306390c6e78f831a862b3c7418a447d9e320c4a142c32108fa11fc78b82851e5511fe23f8f3888fb11f47a342679dce099a185cee506150b6677182d888b33b7c16943218a620c842408edd08b23bb2240c4811df514c6763852f9d6214b674d84839d0e11e673984759cba0c667248311833238ca184cdd504ed0666234819906320c446fb8dd3061106660cc8e2488d336f4195cd911b4d068e69081a285f7347c0d142ed86560bb417d90b085db0bb485c432b865611a417d90ae88d30bb485b43b3876641d423c906a87670ecc83f445d88ba41cc23c906888bb0ecc83e4327864e11ec804432784e24052192c32508f6401a192c27120250c8e191847b20050c8e138900e863b0c7419182851e650c8e23f8f40863b11f47a7431b86360c741428f30863b11fc79f431b88fa3d3218ac31506360a14797431b88fe3cf218ac47d1e950c4e1898315050a3cb218ac47f1e750c4e23e8f4884cf099c18984591de90c4e2408f0286170c9c18584591de50c2e2408f0085b30c9416c84591de10b662408efe85a70c8c16984591ddd0b4e2408efc85970b2c18e80f71bf60c52165c1991c5109de13b831b06260c2c6fc42778332389a0d1c2d908ea068c16982770596120a21cc46917ea11745538bf286bf41b417e906e86bb0d7c21c8be4830328fc0c04007800e223c1ae43079f9a3f3c223830680030004499890911c514ae0f480870101149e0f480bf014202021fbc289029a0fdc1e143cd84160f321bfc1e9014a020202ec1e900b90a660ae837e84eb2c14583829904e903ee5f186a501f50e461c88bec882b07a420a45238496230a1b2cbeb05a20d9214dc005053514862318bf88a3b1b0441a829485832f8c3738ca5069507365f582bd18a60b020e5cbe7039630fc0e6413982722f9205ec2130179146e3ff8be88a2b001c469451390022fa2288c80317d1143e3ea8be687b30f645f7450b8002238a113c22716bd141e5658bf28a072be45fa450196022fd227fcafb17e913f6002892689f72bdc5fa44f995fe2fd227bc98317d908e611c85ca89eb1b945f144f38dce2f8a278c9f117dd13be4f68bee8433086454f435986b22fb2274c98b17d9139e4c28bec89c7261c5f643db87b62fba1eec3dd17dd138610a879289bb07a404040df81be2f8a074c0e917c500e60f3803883e307c45f444db94b22fc20f6c1ed17d107460e88be689b3072c5f34075800601d226bc1cd17cd073e0e78be689ab13e45fb44d384161d62267cacd17e513365678bf289971f445f344c98f962f9a263c7d317cd13163e68be689872b445f9438987122fb2260cac717e504060808be481ff03fc5f244bf85822faa161c2c317d512f638d8be4897707a432f44b98e3e2f9225bc71517c912d638e8be4896722345f5430d8e322f92004c0090b9909865f98b3708260e0a022c0450c1e2f9a07bc30d01ee37646ed8dd11b9e03cc25980f71bb203cc6e78dd11bb61cac5f28dbb1b7e36a41308d8d01a2363a259cbe3022a2f946dc8dbf1b52098424acd8d1b1e0bae35f8bf081ef12541758dbb1b7203dc1758db9096a125425982611b56364416c847503460b4c13b84830596347c60c8d20896b0bac6dc849517c636946d484b304c103de6d18da901ee0982259cd8d018a363a258c217095f0bcc163402b9f9a00ac7e741c983922f9a256c36706d2076a255cbe3112e19cc1aa44a397d206740b1824e88172f8c305840a894339644088e5a893f2fb4543892b131504160828be4893b079c49686230bf5126e5f48809055112665f4834302ca20340f0438d946a28f4602406197da0e241c6833b00c2077a241c4831a650bae1758dc288ef11dc849449788ee424224ac2eb1b89068e0d18d5e88eb11d46b74493840220845f44491814e0bfc13c448f8ffa2fa2245c259188a0972244cfcd14423f3a243c96112be2cdc3068be7008a2f8a242c81f041e078400281de88b33bac1258ee8884b3af474c8ea0871f3dec4cc8f7c860f28dc60242fd8a562fb45a3852317e90bde02d862917c90b5e1ab845903c1) (ReplayFast.packedGroup 6 0x19b412f8e4f1cc5190e17d842b0cb2190a31ec2fb0c79158e215856286471964215832284e310ac138453f86be14fa22cc65708b10c5632b831489070d7c0d184831d9d0c6e32b831a8a9f195c2a742cb86be0b2a388c35f04bd06660d1835f033103de1af80f6850b0d7c32b81a3050911d61af81a308e911e61af81a308f10c4e0d1865706be0c4a169c1a306be195c1698f968e1f068c1af84808a5b0d7c0d1852c8e1b0d7c0d1831886230d7c0d1831086130d7c0d1830881e70d7c0d180f28a83002c2a0453d85f614f21d9c2fb0765117617d845c88f70bec23d456f8cb215ba2b4c6590ad10c962158324864f10ac7f883268e17196480e47098cb2407a352c6a50d520772194c8fb06522fba1b2cbeb05e60d921a3c34707f500de0e48037039d1c160d481ab03b51c0e0a88eba873b2f94071861908190d361a6839c8e032f9c2878cb1087d07b60f68c5503e91bfe5f68625168a13da37ccbeb05a207321f5cbf90b3e0faa37acdd10e56373a12ec1090eda0972379cbeb03421bc617882c28ddb229426246eb97d60bcc06184be8dd3068c1af831102f60c642508e468dcf0234145825c8dcb3d9c7c586e39ede1b6e7a88f588daf3e1c7a8853a89a32c342688bf4863f0d74543838880170d7c18f86db1c8a1b6436b800a8db70b2c00546d98cda38ba32ccbf7087240621afcdf3021237d217dc35f17ed068e0d1867b17c6183417d46578cae19645f7442b9fea3fcc2158a7517c51b5e12f80f68c2318445f7465d97d6030c17c865c8d731ae430f85d08da7128471846d197ce01042848153039106460c8869a80932fbc3388a4108990096024802500711b3e21384291805040e5f580c302051b3635c861f02a91b266e881151b9d1b1e5f28a8717d91b1635a86b903b91abe029869b808200e234cc4bd022e12da34bcbe30e4a181c3098ca309e51a5639387291809184e3098be28d2732941f4469197ca078430d840c8d1f257c4b0860d0266072215fcbeb03420be415f4133967204ca346cbe7166e1db41c9413382662fca345cbeb05aa064c1c346899f36190e7d98fc50c85194e32989608d0f0e6c0ef464597d60bc432246859012078233fc8e70a1509de72c82051cb5091e2508e4708fd03ce12380f304ed19ee17d8045034519e67ac8f6e8cef39644138e5a8ceb411c59690488cdb39641008e5a8ccb3f3420f8fce8cc32f9c3b28827098d0e66814903a84e7396440f8e5a845f09cc20241eb9f9a07ac7e7422d87d2050c1cc4223845a08bc0ed42218442088c0ed465f813602f232ecbeb05aa06141c3465b9cb2205c72d46599e260ca478a442b9fe610ac7fa46579e2623ec78a46559d5a21b475746438ac216242b18feb0ad20c9432146539936257a328c62517c9193e3b58b0b098104b66e88dcf024f049c09681de8c9b134c0ee464b9f6219267e28fd88c8f3f647f5464583420aea1dfc2f3077d047e262811f098d190e2b8901f0c7a1906816863fa07e413a0b6c16d03bd18f629e847b046e125c187817d05d9040e5f582d5020518ee7468ea08c7320bc264463792b633044ae46358c4a0e42319c67113e918c630181dc8c5f2f8c303895b0be6049465183f88c5b0e0c0b884c28c572fac15d8c4f097d17f62fe81548c5312e4654830c8c2f23e4090c95902422582309c6070e4a0fe2308c34f03c223c4278460f97ca1c8c34084bc8c0b2fbc47c8b99073117fe3058b3712b117ee34184ba8bf32f8c538860b17c619cc45284f48bef169c0b484908beb2fbc33885c48be7049409084f28be32f8c391866d06a916ee5f985ad0b7517be44a812a8bdb297c53683c08bd70bf429484f682472fcc26685ad023a048c26445e984fa311c13f45e783ba17740aa45e597ce136462081d0825f04c40978c028bc72fe42cf84068bc32fe4209821d0889177e30081548b570a240ae85aa8bbb1e943d181dc8bb722c445d83c08bb304ec18681250b590f561ea8bf48baf0bc4163445389ee138c0c684528bab1e7c3ce81dc8ba705140a485148ba3180c0aa45cf8516173604f827c8b972fbc3358b990b89172635d8be3112e1c8c3368a6906a9171e5f98b9911f2141a1e6c79d079917165f788f90b0d170e5f1866f0e460d522e0c6bb17c62994337872311320d522ddcbf309861334479876b03c116de5518aa503b916ce476850a8b5f06840c48be7112a065425945a5954616922d6cb0916160782000c8ed0001025e04b8be28b570a04617828280532fa401481ee8b4b23bc00045a397f215d41158444880f101c5fc45a1846a08cc0ed459383f207f40ef458d85e20b540c282c680bb0294043805c8b171acc25d442b885629cc5f745899fb23f6c09a8fc11f463eb22c3cbef14c20e622c2d02720710c8e80d8ff70645160e7e88fe48b033ea47e1457d9f523ef22bdcf811f2d14ee7aa8f6a88fb3d547b8445988b211f229cceb31d9114d67598ece88eb11d474e45339d123a72298ce891d450c6618c8e7483330664728452f9c6a3942240c1991c9511fe71a8e4a86430c4c29d8fd286270c4c29c8fbe86270c4c29a8faa86270b4c2998f9885a70a142408f82850b0a1423f8f6c850b0a14169831306423c6a142c2851ead0b4e29682d30a623b82296c4830a5e3b2a241c4790a5a3ad223cc47509063a7a23ac47508f2)))) (q (q (ReplayFast.packedGroup 6 0x20ae11583b7014614aa31bc4891f710b5e1ab82d70c1218da21cc43917ed20a630f87de8c8b2fac3798c330c89114e5f4893508a5209672c882f1cb520167bd899d1ef9200e0a88eb68a0727744ed838289f72fd427d8cd90a0520065f88a611256067a3feca830ff91a1e7bd8f7d01a61a1a3ffcbf708c51ff65f886c503ba24c426d47fb8a1e131e64d84c68fe72fc4530828c8fe3224444d8c048337066c5f747ed9016203c1a947eb85e609fc04182788e9f1a0c25b419b8e9e066a19ec08d067910ae5f78a1b08551fa61798278851b2fc453f826a850f0a341438c028fcf3dec1dc8f7c8e133b6c1708ed881ef1c2407b87e31c9d03de07b8e668fc7396472d8e4718b639121d6cf931f220eb421e8bee8fbf1aa42ef42958d4e0a5239bcbf30eda23e4260c4c119b20e0a398c7310e6e0782129cc5d04a51f765f3804505be07423ecc9310bf91f560cb86ae899b2fcc2838cc309991ace22b8bf889771acc35b81dc812307fc0fd8c0280ef19a425d407183be0a24048806d80e201dc03680bc8fa73ec48278fc5207e3f641928756872f38c42978be71cc639943368e4508fd0e1e5f58397070d0efe1df8bea8fa323ac078850a840f2f9c0a68207039d175e10b85d68f9f3f547eb84891f7215f23e6cbeb05a20ef415e43d1944a0f4202fcbe710121d9c263405b80be016c5f247cb81260952215c8f708550fe65f1866f0e460fe23e4c41304a91f165f582bd186e0b0a2a1c5431d323a9209fc4f3027e13d23e1c2d10f7f089416347bd84621baa0e3c383038e133a2edcbe51b72125407945d99ef626ac7be456f97ca176c2ec456997e60f046028b910a0d158e2b1856e864f0c9c2b74315864e15a216cc2d906290b2e1658e668e1303dc734456f8e1215ba18ec709205d0c6e18d8657063a3d8a3d9c31b1ebd1afe18d8f5c8d7b04d45f781eb103a206418346a3818a1a8c5f242e5818a1afc5f242e185c22f9c17288ad17c501fe06286bd17c9018e031807e8f3703843cd479994e21eca35cc7990d710e76070839c8d5f0304357467d8d3e22c4393830c8bdf17bc5f5458b906a19ac2c540019546000219ac33517e5061e02881868bf727142fd449d8c06127215dc2bb17d507b60f68be8832303240c84663906a19f4331858a8b4b26d42d247bb8b7a104c222452f8a7e14ba3dcc5bf17ed1ede1e0827511420d52232c46508ce076a3dacbf907751ece33987a88f5b181c4af47a991f22e644fa46b188c62fd2065cbf109b6067c1c386b101962f8a192cfeb06491e6e3cd8bf28f43015401c44538c46114a3cdc5ad0ed6141a3cac76309a51e4e5fa8b09120a13fa20ac66908291e46167825881a3033406781da818b03140688be28f1f23e42ff478d8ac615a20c3c0c1030e1a6a3c5c26f17e91cae1cf87831805189e188870d02f619b4722405f80be189c5f4406d80da01bc12c447788ee2d4a385cfd504e31c2c7f3827087eb008400c8289013617a208dc11b0e562f9203cc3f51f7101de03b807b04b101c6038807904b11a164068684867b008400f801905120cf23c4c021003e37446e7812d02362f8c37a8be48c8f191c19247839ef61e0c7be439f9efa3dec1cf8787871e2fb23c2cf7b18ee3df21d1c39f0746300a3c1c99907462fb22c1c58306451e061f78fb88eff26ec1d48bee8eef24f47be477587522fba01fc931007d138e5f68a870c4a138a3a9cbe903421d4a2dec5bd17d62f145f8477397ca2a1c25b467b8cf61ac46c780f31b7636e437a80c31b460c2233dcbe31b4a03146c7867a80e70954039825a8ee33a8475b46ed97ce182c376465f97c6369433d464188f61186384864086c711843724293950e2f9207ec0fd0526300a19ec33d0cbd0a261448362891f2fa43bd8b45091e32e4289405797d2015c45a848e8edf2fcc3b383828ed327044e281dc85770b0c61982ba860b2fb40ab8c6f06090f261e48be4841b2f8c452820c8b2b0bcc1468595014e09fa3b2c1db077a00e224ec799093908365f18a690c1613ca104c209041a300a3afc0a309b91d6e05f80c103b51d667ec904f1fd640fc19287578e1240b23aac0a70e851d4e294824e8ea302a43a147398e7216b23a7c66f03c11d3636186c103b91d2604980950b0d1d1e07f8c3102011d1608484c08e87100463783fe845f242c11747358e6a2fca3a0cbf50a0232d427f473f814e100238bcbe90e2e018e5f68be9009e14a4182806307c1025e44b867309e9025604a80968e73000c0ef47358a0e32c4261472f948216b4394c0030832077a38fca3b03c11c76485850a8e3714a45f6471994fe0e4213ec281185209f20f8cbe903e2306c0f94147828e0b7c12a471780b201fa38ac92f0b651ad617282548717092c053827885d71e5c26341ad97c6182c1c54105814e0402018c105006202bc0ef40c5818a0bac5f2412192c204840d681e08bf71ad42fd410597ca043404e8104841f396472d8207041e077a349c433014e0fea204c723081102160e4808509b10bde12a809904b1017e02f82f717d91a2603c807104a5168e5fc847107760cb42d1467b81e60c243648db88cb31adc3cf86210ba1120610a81e088572fbc34984ee86330d7c7228be30cf636942408be902f61b4c18c42fb85f610ac32c8f8b1f3a3e14344425f86be391c5f48be71c62) (q (ReplayFast.packedGroup 6 0x190a051c433014523c64788a3b1089082610481de92bb0be41634921842a1a1a27ac92117c9116627a84589287001439845e58bca074408483828e8f1d1c5f248fd91fa2f92493cda317c638c45f38be51b721bd4062453997ea2c24481850081ff0bfc07f40fd873e116407e85388e8f029c17f874685bb07ec16e42c980b60b22402c459120213d648985388643368c718892702f6001419043ad9ef63df440283ac823b047427a493f97d2391c3368478927338c45f38be91c8e19b448e424597d60ef412249379ede248a098cdd10262373a49ac1511d6d10767e68fcf082e1074601475997da3d941c787588bb7176c18486af1b4517de76888388b3708742fb43478b36076c19983469267398c46949279b462f8c7188be702f6031432d847281470edc0514925890a396a430c3b710c1248e7c288d692430bfc156491f854a16b248ec47f02f501ee037807b0e85246e76686bf05b200f2281cbf311f229843028b9910c6140c422436b86d62fc21b2cbeb01860d92051c0a307f518f67c4855b11a21e347d885711f8a18f212bc257187e096248cc17b1d1d245e05485e8922b17a40578288922705ec299491186c21122240cfcd1f9e19945208480921b3e1446b8fac87373dec1cd8f7c920f1b5c46b49019cb2396c1078213102d1d667b782fa8c7b1d6431e4449880a100419d844891ff3b3416c480982f63a3c75047eb814e1faa023cbe703fa011c0e547578b1e159c222452d8a5a116231fc5710eae18fc31e461d957a0fa2265c8090ece132a28dc61d0a350b7616e84d8889712ec0ee862102a90d6e225835a91fb029c3a348fb81860b4425847d98c2a1f6247ac56704b1162e341858a850b3d44142457b8a7615ea2c1c18f03060fa2189c74717c90a5e75682971d5d068e0d183131f7212242c1437b8b560dea33fc8ff0cfd126e30d85f309cd126624d8be903c2186424c444d91f21132477cba118090efe35686a1077e2f920b7cbf303c216b40b7845091b7391446d8be891d7186408348e9950e136a08ec11d06a9239e0f180fe91cb0b8416784b291b71c3c46d48e3869e19bc1d742e985d20b1a227c673089d238601387d28de72fac10b86f291bf19940ef88dd9f9a10647e748db82f61b4c06246d79ece3d6c7b786d68d23038c34847299f9a3f3c332872903d523665f988f7114d207e299820f02f5066e215819a902f205c40f81e0853b3ab414e8eae917f10241ce8619112332a425c470984260782355ca8706ed195e7e684171f9d189e355860109e9125e31085de88c3207c26c43ad933607820bec49702f90d7e53289af06471a8454184da864322fc448403d875a00f423040c5917e031431341a3875a031445f87090646195c0d1835f06423f92133c3ad007a099a17dc3ad007a0bea18cc0c5117e0c62374c8bf018a1ba2321c03d0c8518f601e863c8af70eb42bd4483818a22fc2414559875a15621d3c3ad074d0666062819888eb031445f847488f3031445f847886270eb445f80c50e120c4a387c0c50e1d14b606288bf0a591c3606288bf0e1903ce06280f282f722fc0bd4541917e1502005c8bf00163a0474b4237807a08da0bec03d02f9235e1d68f9a91ab22fc73e48d3917e39e2468c3ad1f39233e538860d09e9113e538860486b7113c1ad83b4807700ec41f48cd97ea1dec585883e8d3f026c08042d397ca1a7c546860f0d210a1645f83ad018a0a142bd878505a5232e42885ee919322fc062870f02f61b6438645358a6a0b62463ca8710010ff61ae8a8307f91236209848d11f2130a461c4310011230647c88448f0b3d943c28f6686973a9c21242a186aa32641a5429d85420a740ef48bf9cde087c73847039d323a9438148bd9ef6268c7be48b9890a0d0a459c757207d22b6499893503b922a61a883e8914f2fcc58484c291432fac17980d1097d0eae29c8458810302941d58080913f2fac17980d10c550dfe0ed83bd06660dfa198cbed168a240c49a86230661226e48183308807100c61784048b9b167c2e64891818a12845f3820f0f12189a446ce8502a23a343b8488585e6064c16a80c30b720b1a188c0c517ca36ec364831090e704cc26a450b83ba1da4285465f8b3e124224ac0c517ca36e437a831085070a241414309818a0c2432f40c59b1a363c24a80c517c921be7478ea110050e562cf83948fd3029c3f4486d8d7e3dca435cbef14e219cc2264869812a0952433c59f075232342034861814a0fea428c833106a0772277cbef089a33542774309861203cc37a8dba909f18044988a6912bd21365fb8456908b2fbc53083e8908716e45f546b992621ae2420ca4f14ae12da2ebc1a10bad20fe2108ccb09f120f62d6876708a1090e5f582cf17d608941214481883228ec240483b8d56177a40cc2d91d6e3b3228ac8190a291f4e08481c88617299433989f485b31c2416c42678e12150c75382671d76153c768855506160e9c35f855b1ee61e347c485711f3a1f4c31e44598e12116241cc7090615152e384854a906f1c2413342858e120a12169c70905a520c63b58408890312040ef45658aca15ac04842398ad608e2034c06700d209e2417c06700d60fea416c2cf0bad155e5f18a710c1613d2230cf591eea0d8c2a88f9d0aae3ec42ad8fc50f1a3f642b8832508c218f21b1cf7506c5) (ReplayFast.packedGroup 6 0xd8c4698fad1315052e7ad8f51124900ee8419023087238c438880f71c8a393c1bf8e931d0a3a34753842512563d9c005854317ce27744f38fcf1f460dd45f4892f126219a40ee89e71f4627747e7866f2106408c742892b1ece298401d88cd02961f9c10e815104e6273c0bd8ec3126a17dc47f88371d321ecc2aa85331ee60e9c1d586e51eb620f47b7855d12461e347d68647130d0dd67dc8e990cf60874446831b139e3b0c47f87b31ee6154437283a7107a2632161cfe11d8a38c438880f7001639147278da3061211fc1bf8e930a862fdc5f1905717d2298417e85bd17ce3d4418782c3089e1b5c2378c8b08e2115c26f89cd17ea40d48118ea7084a09bc2fb86bf06ea115c21c8b9911f22fd43cd847108de2f8c36b844f17ce2fac0c98a61126224bc4958bed113e0ea44e88be50d421a5c118859f0e8602a405283bb074225141c189db0b760a5442385c286eb18ac7dc83a913a22f9449386a109b60d745438bed1ece3dcc2a8840306ea3dec7c485590c3a23fc7ac8f6f05f6420a161ce310e2203dc0058e451c9e368c184847f06fe3a4c2a18ec51ea20c3c7f08be717d6064c82b8be314c23a1412182c31d1a0b9461b8ea7084a2f946dc89270bee1bd449a86bf11fe3d647ba83630aa215644c28ec51c621c4407b8e451c9e0c2423f837f1d263a147468ea7084a17dc35f800b0a860c3c49a88ff1eb23dd42a883630ab22fac5f3824303260b0c61b8be50dea36e412582e51fc2415c5f482fd12562fb47b3851f109a3dbc811843909be120c7dc8151117a234c7e285610b121e3419289872105261626d835f150e3ee45f68f670a3e21347b7902302a222f44698fc50ac216243c68325130e420a39fc59f0e7d238612189d105270b94149462b97c62fac1af8be501a218aa1d0cbe30ce62f9c5f5819307f20e840f082e1067e238415e489f97c62fac530898504620efc44f869717c9276e0ee85b70ec60e0a4e8cbeb0326090c61b82c291d31a84474448397ea2f945f382cf14c223e4541860f073a27442d684831276133c084803685270a4c26d49d9844a0f8a4e8cbe517ea2a0c466839d117d13ee3bd84fa89a71d7426949cf859e272a176c1dd03ce0eea11bc23705d927365f5847108de2f9c747892701a2090a430c59f10c1272e06884ae936f38c438880f71d0a3a447468ea7084a17dc35f8f730016150c2a78555074e2f9c17d82671ede199446e8f59041e26da1f1c3a907c5176e07983090bb636e46d186590775192e35f855b1ee61e347c4864b130d19ee0a88e310e2203dc7428e911d323a9475d8e4f17ce17dc41c8ec3111a0b3c1bf847f01e619ec2588db8902b2f945fa88cd150619f43c8860f0b591cc66e887311b9d204e4098815180927265f18a710c02025a434c41310d1257616a818512b9270e079847e937f3dcc4decf89107926de47f817b12691bc65f581850de1246e41c8ec30a9e246a4d8c5750126096220bc1850585082620f84170411235646a8bf093571ea44d4c0a908221d0a4d1cf51124926761f2899c91ab29fc40048bd9c8a2fa47188be71246249445e839b11a924d67428e8d0a6224d24cec5a50e99250e7e38fd8924b11f449188d7071e3d9c29d48d5920211e41d548d19d0a11e40a883aa908b29844228ca709e1205e0da86e68fa3249472c469d9cb2205c72d454b925e036c3e84497925a1a7424b431b8a960c6a41bc8370635153e2a5854e861f20dc2a74237846e0c3a2acc8d10ab1234e4688fb2907b23447d842cb8596235207bc0f711a920e6769883886ff3994469422384460dfa229c45317d91aae53486aa87732fcc59b8f7b1efa26b441e83b891e30eec5fc48cf91e22fba3abc75717f1132e2658be68c4f189c5f1432386462fc21dfc2e5077d2216118888490cf233c5f1483f88ae2fe241dc86717f11236099848c872b0e545fc48298f4a20a20b9c1330a1205cc1e947bd8f7a2faa3cdc0e50f350d7e1af8bf0889f113c5f742a185422f8a415c931107519f641f8bf48cb302fc41542b3925a1962157c67d17c9043e02d82b280eb016c157404b8086043c0fe804b00e923d609d83568c2b186418645fd8c2a17f2098c0870a4d04b66e88dcf128604b2097c21d1ba2373c098812f050e23d20a5cbf313362fd40f085ad053e052c41f499b97ea2c2c3bc883e84eb2f8c13a85ad0cde0a824c5c55d1f8e262a473cbe505fe029c473865e93332fd441f850117561152416c1851059263e44e889307811a7e5f2811b0d3d259e75b85348c8f3f1c323461d9d3221ba01dcbf5075e1874334803a917f0d3c2d6896703c1120e11888cd0906078400280708f232f9407188be89070d3c1d7819b012a19bc209879107ef0784002828885b3120c16c4097812e2f8a038c3f70aea01c2161cbeb059e0894161489197ca1024448840c931b156c7e2898b8f1a3f644c4c325130f40d45fa8bf3204609bc31f4985919a0d3c3cc4983943e13c24c0c17b0a610c2e5cc830a8c572fac17982310c551ede3db8be292ff187c083461d957618724bdca11141e13ea4bbc9ff140613ea4b3c90511ee13f2325c8d10c960c9226bc1cf182e135a12fc25f11a50e5e1cb88d291af3e1c46b480586ae138a36bc44f18fe1e62321c6e511a22fb47dc864305f6235c45e839b100a1b5a321cfb90b7a))) (q (ReplayFast.packedGroup 6 0x2f9c02081cb05be02148118fe10016150c0a8903517ea0a2c3438f510a9e18ac5438f67136e155476183a70192009446f867b0c95015e12c8095011a1d242788687171e2e543268a8714f62a247b3845b1036015c0648ec31ea226da02bcbe917ca22d435d80250d36077c02d838500ae001420c877b07fa02a425c87330c6519365f286bb17ce01040e5902304de3d44315464797da3d944958293033e2a1c5f28dbb01e611fc71887111c8a393c1bf8be7110a3b0c1c78fb902a2415c5fa826f206a420c41d86b31f46408c7a889b68c871ecc7b9420997ce1d0c057841f03be0824021c043039518ce39681e08c572fa45f288b51c621c447228e4f06fe3f845f388011ece26dc76188890322016c09d88b88b072fdc41d8bf717ce16f401d82e717da31d47b38fe1091238c438880f700163a147488543043a0b7c28f90571c8a393c5f48a6111f20bf47d1858317ca36e454180f308fe0dfc7468ea7084a167c30986bb116a420c359862b075e0fa404a813908261eec1e1814704ae137c199828b00821a1c7a8854f0aaa0e9c31984ed090a072a319d02317ea396c0bd893510721afc7b98f89107a15743c68987064a3f647e38fad12463dbc7ac88ff1d8622240c8805b068518ae5fa8977140a1dec34c834e8c272fac12180c9018e0eea173c8d505cd160e01d8bf70b7a2f9c4e888d517da31d427686590d5e0eea293c9210fcd147e5fb8c8a8a2308d4293429397d6064c16a888505260e1a173cbeb03260b541c382e50fe508e617382388a170ccc3af4509943e18ca27dc3e503b9116e1e08c05165e133a224c5dd0c990e86357865903b50c862db871503b90b0e2d6872f000611220b8c1330a12130c1c181710241073e337898280772f8c2de803b089e0ea42f1403b85862f8c01d908314c23f843568e310e2203dc0058e451c9e368c184847f06fe3a4c2a18bf720ae2fa42de8be71d0a3a347538425039e2fd481a826f043a0544359883b20463e8c1d0838f11d20a345f28dbb1f720c8449a8839063611bc23884ed139e3b0c47f87b30aa60e9c74c853307563d6c7ba82fb1ea211f21d0cbf705862f8c01d821d10763e8c2de86b3204605440e78bf504de38c438880f71c8a393c6d1830908fe0dfc7498e851d1a3a9c212908314c2067c7f0800b0a86415c5f488f905fa2f9c7b38e99111a20e418d843908de11c427683610f663dcc2a886e5074e20f427d8fa30dca20f48118151043a2fd41378e451c620c2423f8be914c223e45f386690a1627744fd8fb91f8a15843c6898707420c947618fd90b12273c7e688dd02962f946dc88cf08b5142e811859f17ea3f3c1f4855d0bc21e34199898703ce0c947ec8fc51f7225ec507877d0a1513ee27889fb1f723f142b0878d130e0e841928ec31fb216244e78fcd11ba052c5f28db91476116a241c3a90e7d116e48086f50a590d860a88be711fe14d47618533139e249a139cbe3131e09d2103c13308b5073e5fb8c8a80772f8c16186ad17d229845fb82fd126224bc4958bed0a3e2fd401d844f0f321b5c1f2809703ba181c28e80a9039e0ea42cf874280772fdc4958bed0a3e3f845f182c320ae23e417e85bd040e2fdc4958bed0a3e0b0c7228e311b460c2423f8be320ae23e417e85bd17ce11bc238845709da0d8422b902309da11c423784391c621c4407b8e451c9e368c184847f06fe3a4c7428e8d1d4e10944958bed0a3e2fd413790351ece3f845f1800b0a862fa417e8be7210600ec24189df1f4609cc10e8151139e3b0c2fb88371d32223447f87b31ee615441d386431ede3d447ac448397c639147188da3061211fc7f0846f08e2115c01d8a6111f213c41d485e286c30d8410e89cf090638c438880f700163914727837f1d26150c7428e8d1d4e109476185f7106e05448118bf504de24ac7b38fe117d22f9c4f08fa309f62fa45fa892f126219a40ee877d12ed13ee7dc8e99111a23fc3d98f730aa21b941d3883d1f8a15843c683a12105120e2c3857511f20e542c34361918220ea103c43908ae13b426f820708ae10e4718871101ee39147278da3061211fc1bf8e931d0a3a3475384250016150c493893510720c6c5f18be50dea2fa445a8db912562fb428f86ad14c20bf484183612106408c21c8be917ca22d47428bf504de40d449789310d5a19a44ee89e703ba3f3c7d1877d102a3ee474c81510a6614d43d98f5100790d86309815106c22f945308a83119a183c41d861086c33ee441d8fa31d32100a103c0370b0e15d41d483ea839f2fd41a789fd140213ea01bcbe917ca22d45fa892f12621ab45308be7012a19bc33485dd03ba1df41b685110c3216b421084cd0212108c3ae88e503c2081c0e780370b0612141b08575013e0a2c34480bc8807408c718871101ee393c184847f06fe3a4c7468ea7084a002c2a1883906363d9c5f385330a6a1ecc7b985510dca0e9c41e8fc50ac21e344c383251fb2162433288dd0296083c29643a1a04640d47b38643130e3dbc1928f5b1fb20eac33288dd103d0dd6469855913190d8e3c6898884e7408c718871101ee39147278da3061211fc1bf8e931d0a3a34753842512563d9c5f186ad0016150c5f48a6117ce122450f8a1b119a1a740f084730fce08740bd8613139e24d46dd8ec3107220dc47f88d10aaa1ecc7ad814b074e) (q (ReplayFast.packedGroup 6 0x9a44dc85b704c1034e3b0803e80c301841b58bf117f2115c5f988f914c211c425682350bb62cdc1b4843904c20ccc33d406197f2118c5fa84570872042c0698bf117f208742cf83f505fe16ac053843300b211c423784570872176c29486a90eb60984182806082172fc42ed826102510186030810a82532fcc47c8bf1195e2f8c0d687370cd219bc5278128874b2fcc3b38b0b08a10c164638bf083870fdc12040d397ca2fc45fc845717e6118c5fa8471087232bc2ed826114c223e40698bf90b3e2fcc59b821d0a52293c543867b12c20ccc02a831f060a0cec1d240d38b823d440a88e991b7203cc29f80f7001615245f88bf908ae2fcc59b85db0872118c5fa8261043a20ec2818e851d223a9475d854f1f46167c47c861314c22f941379023206a11c42379057210632bc7f08529100219447b381a500aa13540698bf90b3e2fcc47c8a6117ca08746578bbd176e176c3ac83ef07d61eec24688c1006a08b42d68a19140a3014458869881a73ee43b78ec30bee1afc7b985150aa223fc1d3888d048e1b047178e4f0386391c45a83f117e623e41cd80d307720a243b8822c87e33e2441e8fc50ac21e344c383251fb207ac00183f08b832f8c0d685c10cd204a23b8c41302b11dbe1de82f10f85098621e8bf311f20982344c68900ad1d7e5f889af150618d20a5c92302960e6c069829d07551d664d78b8f143a2302251c2ff094510ee2cc843b00111d265f8836b14c2067a129c2e104a5143e3f8850e815b2874056473794e21e3a399cb9917e62cdc39b46b5861a04ec32a406d851201b40ef43d394e2182c1e942038406077a056ca19069e1824056425384a61ad2134c93104d10b6e601828705b60962397c07b03bd1cb60ca83ca833b06940ce46c1848e1abe36c89328d532f9402c82ff0c5510fe82b847a815b02b421f468b8d861b04190461397e61d9c58584ce8bff00fc2ff45978fe210fa036c08d00d90fce2cb8c0287e323742408289122e1a621f7c3f307de0e221d2c3f1074a184a130cbf3166e1a243b0826107d51a2666a89b901e200fc134467b8b3e20ec3dd876f00ad04a6530819f125e2ef45f98b370c6a17543b08451038e2c142d6860912ae04a44d287f10fad19565828b07123d194622b8bf308e2323421c83bb066607a41f586350ec20982326c5971185192e02d8059096d191e5cc89da82af0d3448781568c6b298401f84da8c673a343b888fe848f14bc499824706fd18ae5f2843311f906760ce81da8c270a242f445db978a2fc22c1cb990ec61e54339889702d60cdc140457b9d6e20e22a3c6bf137d147e7d18514880b3dcc20245159ee615441d38f591ede0bec28a803d1ef63df410a89ad03d514567b98551074e3d6401e8f6f0cca1a1c17d44ed97c6181c39284f2880b3ee420244df97c61aa44e444038612100a104cfc11eb6082223ac41308890cfe5f18a71067d0bf617e8bf686232f8c6d28310884b334c43544199f121562202cbed1ea20e3c7ac8f890ab21d62201c52f12650ff647c8958878723e44b1438581861a2a19fc62701e10cc65f68f65071e15ea18cc68704261f9a176c17f03b90b9e1e7804885b30d3c40e8290858708843e642938ca21dca104cf6f1219078e5f288b517da24ac5f286bb150e138c31288f483ab2fb45468634825f3a6416c41218c4a04ea04fc6230fbd02161a689ff0809015e116812107d100060008bf0804f03843c8400197ee16f400080270a5213ac5f68be7125629844708801150e2f9432c8187077500ee061895c806b2cbc58284c2804f2f8c5fb80010a522fb44958be7031229842de88e9077e0a3426d835d17ca029c2cf8be703120bfc10e847109be197c47381d503c6072c0808027006a0ccc48a403797d222d44bf4001806e2fdc28f905717ea00ec5f48a610b7a38c45f38fe100ae2fb4495800105ce0a4c0cf8fb907ca0d745438be51b761b244428ec3010a0ea439f83cf08220e543d482350cd60bb2042c71101ee002c7228e4f01e611fc1bf8e930a86420c5f48bf517da26741f28001071e3d945cc826f1f46113c2e585f51b4a0c642ee81dd0fb23a64381886f0bee23fc18d87b30aaa3dcc1d38f89107a3f142b080850cb611d4359903520460bec3c68f6f130e3d6c19283ab1fb219540f5408597da0d5c19881e080af2f9c2de8bf717d200ec28f803717ea20ec10e8c751732298447c85cb0c0a17d4431885d10aa10e4237847108ae13b419f879b0a06171c1d087cd03c22cbc59a8b0717ca0f9445a803f033e2ef453d83c1054a145201bc58317ce00ec5fb851f1c8a29842de8e311fc2191c5f385bd17ee00ec2c1861318ea149428b859f1f72054410e82df0a3e415c5fa8e310e2239147278a6111f20bf4841883b0d663e8c02b84130ada159c3a488c10b8a08b409783c3087211bc23884ed09be176c2a383a108fe0dfc01b835d0412027c05283bb008208ec16184cc806f36e421c8fe11d0a3914530819f100200dc6d28319126a3a6420140578b7a2fdc2c1859f0d66408c10e883b1f46420c5f3803b0c2631d47f08fb902a20b7c28f905717ea09bc81a8e310e2239147278be914c223e417e83eb087211bc23884ed09be176c19983a108fe01045f2837f047602140e580571c621c4407b8e851d223914727837f1d1a3a9c2128be50d76) (ReplayFast.packedGroup 6 0xd8a133c1351fa907663cf85d0838f2fac2d58c5706c905be5fc845682bf176c0e3816f17f210e422b8463043a254481a8f511b460c2429f80f700162f8c5f886ad14e2025c7428e910a86042c1cb87030a9e26ec4c98bf311ce265c59a827306e62654183815f17e2042c4dc89b512d207641c78da3061214fc07b800b17c62fc43568a71012e3a147488543072e1c0c2a7896b1eca15544b48e8d17e6415c137903520460fd47dc908317f224ac7f085f7080a23fc49a89390bce1df424785751f460544133448f87aa16a4222843d11d2067a0afcda3061214fc07b8be317e21ab45388951012e3a14748870313262fcc4738997166a09cc82b826f206a408c005854312923d441fa8fb921062fe47f084210a0216a41f187bb1d323e8c283888d02be12d40f5887b12350dce6d183090a7e03dc5f18bf10d5a29c404b8e851d22042c1cb870317e6415c137902321060fd47f0838f12ea25cc5a28f651272155449a8839080a23fc0eccec310f607644eb837283b32fcc4cb8be30d5a21ec44485df03b10c1e5f18fcf060e27544498372838f368c184853f01ee002c5f18bf10d5a29c40b78951012e3a1474885431ea2264c4cb88e707ea420c5fc892b1fc20e3c0cf830520ae2edc4b8896d12ca2f947b2843908ae118c5f99023206a09bc1398b37084214041cb816b0b521c0c74c854f043a22342aa87e90cf505be0b78bf908ad05be4c98991132e2f8c4738bf917e224ac3568a7117e623e45db82730872071c2c784c3171e0ed439e86010cde0d5c0b7875d02be03c40cf830512da25944b78be50842166c247473d97e623e44c98be311ce2fc43568997176e09cc21c84c30b1e24ac0e38bf914e20dcc09f89d706ae067c0af846311d119be5f1866f0e7a0a82474c96d11d1239e5de8bf08b1f224c44e899317e623e44c7858f07690e0e5f385d5098907662d28be30d5a29c407d813f11ce07720e3c8f9038e0e0c2288b9504e6076447648f5971e2c1c26648ed97e22ef422d47bf859e1efa474c9650841239e1ab85ad118d163e5c784c286db2fa43128b4506d907de17f805903ed0fce2c783f28dd308cc11a84ac8d6f0c2435b40c58dd203145f345df925a177a472c60b11321bba470cbe50d422a0c1e447ab83ba187c2f347198e322fb2165c2cb1cb203dc3888e311c5e316472d418b97d22f9c0c587aa8b0720cc2c1428790520a1a3b8c77117dd1a263448bee815b02b45f3445b88b62fca086c03f02191b1606a86c48edf276c5f9468f842e273a329c6530d1d1c36386876e903b1c3440e414b82962fb231ac63517e11a0644c8680811708ac045420f9546083a1ffcaa307fd10a62388bf6813f1e9404f4239885208e246dc8e917e123064ec8bf887c70f8c5fc4035806a2fca327c64f17e5073e0e78bee916323045f7475985fa2d3a288c3b10a2102f61b588b0811f023c05e421b8eb22fba098c21b02611f561b487d48b1726cc2c5454b81ae152a0b6c16d1f99217642e86c0848f091c1cb401d803a006410148d58046007c10148cf8cc60772422c84517dd231e3ae84cc908f226445e47df8ece0922379cb8f172a301235bc8db108d1a0617086f2896b25441ab894d027d05b67e7866502d9125e5f2840903c21a0425a444197ca187c35b8440840b06245f3404f809e07ba0efc1df0b26081412442878fbe125c02d875317d9096e10e828704b500ce0f98033049d230e0b5824e8d831b041cb48bd97ce1e5c02f48b980c216945f6451181121442458c34d12f20e22454c5db0b7e2faa44fc5db17d521ae09a8fd890c7062426a4017802e0044199859f07f5217649984a1072d21560c987a717d520165f6892b1009211e7228be917ce38bc250891c8f970b442ba82250f951ff65138a2f18091c7606b80bb01aa1ff45f843ff91da1c7213ecbe314d21a5a0acc34d121e0ffa03ec28903be056403e827c903f1d84190416182c200c240ec76f11fd1fc67eb82708fb301845f647ad97ca1d6c0ed805101d91e4604a82f68f1f196409440438086077a094c4ad0251185e30b81e08b832fa40c485290b811dc614888a88d8b1df4224414d85be0a24036814d02b1128e5f4852900b2128a349c59f0d250b5e49582d6835f06340d784fe84c32fa40c282608d8314fc5f48e471c9e1b02207c16b04f10d565f1867314ca0d52086c1dd0d8a174205ec40f013a043405e476f861214fc72789330c390b7616e8be68e67182c59b87d686eb408c1ba43f587ea2fc2375c133039519ee761867a8da32f942d686550c360c3228ccbf703121464282c50509a919ee2fb88ff080b3d943d984048b971a5427945b3932e1eb2287c36b12bd03fe5f280a101fd135e26b8be689bb2f946dd86c90e1d03ee5f18a7101f50cc67a88330898f2f9c1ef879709ba1fc426344dd97ce1e5c1ef850e84ef2fbc4dc85ca841f24242d9408b801a0cb404584dc8407396472d820f17ce12845f4827704051006200835d09ed19465f382df0da117060fe804f005116ae5f582d1042e1baa0bdc3090a7e393c499847f02f624d4742847902a214d22abc70511f5140e304870084f71ccc5f9416982d209ea1fbc6690aad0fd64d788d487e3030401c43ef874e156a1dccbf30ec22a941c1426996821fc2130c09103e504a63ea81da82172fcc59b8a6111f2))))) (q (q (q (ReplayFast.packedGroup 6 0x285425b403380fe0ac415b873d17e610e40598bf917ee118c2378471077a2f8c5f882b5015602f45f68065024a0bf44408032824b2fd45f6890f17ca2a0c5f182af09ce14e42808125092e21d445d85ed0be501962318bf517da243c5f9843916160f543a0850102d60bf4127802d06720eea019cbf50ee6019416980a9000a00cc3c940bd80de2fdc29480b317ca2fe4237847117e22a0c03f80ab077a2f8c2318bf508721cf45f982b7056a0ac4440860f050e12dc39280a90d0616b4443888903be2fd40ab84d30179077e2048005120a1e4c3a0803382d600cc14141578ef202f641580b183ba00fc1b940ab910202cc5f28bf717f211bc2388bf115060ef45f1846317ea01bc21c873d17e60adc158807f0c1e02ac5fb806f056206dc5fb807f01662f945fc846f08e22fc454183bd17c6183c39e8bf30872118c3c981df17ee2fe4231843917ea1cf45f98b0b09fe0ac415b806f09f211bc23883bd01662f943fc803717c614a402d81ef05720aac0588bf7107502c65f7835f00c20dac05e8be709aa055c24685190a1a06d4058843104b5077e20481e1022206ba055cbed121e186c2d684ff0a0205ac05541b780b605ac3fa8752835f06bc5f7887b058106be5fb883a81672fdc06780cd07762fe2004c5990a6e0022037c06f17ea2fe42318bf680df2fa421c873d17e601fc5fb80b3110e22045fc846f08e20ef40688be317ca2fc40138a83176e2ef4307806f01b2036c3be86c5102a1d745a081e10f262e8434a8a1511c101be01b8e850a8239141658e910a862fdc5fc847108de0ef46d183090a7e393c42e870301a236e45f28be30dea1adc49a8839063601fc5f48881004e1cf45f98bf11506183c2d682b1056a10e405980651ece05445de8bb71fc2420c82b82b9035e16a46658ba11d3214cc29a87b31ee6154437281b70d2a2d044668815133200ac0f0816b081e12dc2208005050201bc3ed87690406077c5fc80790bc61eec21541df86ea241c2968e311662268411341b7942a23820d7cbf717f211c423780d100fe2fa444083bd17c6009c39e8bf317e22f94541860f0b5a10e40598889110e1d0448581af0c3e1da45f28bf70c3e0774341841510762fba0d7cbe515062fa422186831056077205bca070e8101960138be51506183c2d680648167118c5fc40ab80b60bf43fc824e80d7130c65984ce806f221c01b40698eda1f5a032cbf5168a0a4c4878998806f00dc5f180c9018e2fdc1dd8bf8806f22245f88bf717f211c423780d117ca199c1de8463035e10e439e8bf305720adc03f803717e229a403240378f2a01a45f28a831102183c5de8bb717ea2fdc44b8bf3148a1da4529806b17ca2fd417e867d006e1b4438d406b89aa04cc31786010b5a0a6c279895b0cfa2e440d9869480d32f945fa8bf300d229a438e406983ba242c38a406597e22fdc238846f01a22f943338a83077a118c5fa816b035e225c21c873d05720adc158807f0be201945fb846317ea1de439e8bf307ca1d8c238846f01a22f941de889700fe17c45f88a8302d610e415b82b5056222045db8bbd01560bf4431802d06720eea032c1df05fa32d456d84d5049e016c01683bb00d6019403485450b321644440813305fa2f945f9830d176e2ef439281b1053632cc5c884cf0d2a0ca40db83db07b2092405b80b304c1077e5fb847108de01fc068846317ea05ac21c873d17e60ac40ef805b005a0eec03485a9078e1404485882b03b9077e238846f077a225c03f80d117ca17c4541846317ea10e439e8bf30562077c5f28bf5121e242c4828bed03ba1d4c45a88cd03d9077e24d85ad03be0c8c3a9449b88c62fd421c873d17e60ac428085a900d20eec0f3876906410f1e5858b0911022242191c8b5004d07b630f889083bf126c5f640ab97d22f945fa80ab17d22f945fa875300b6192c18688910caa24144cc40ab97da243c36882d30a02266400285a9174212f41e3827905021a5402d806f03da164c0558be71662077a14dc1330b750a1e3148be483632fcc5cc88d9106211420d7cbf7035e118c5fc41af97ee00bc0d780cd07762fe20d7cbf709d600bc21c873d056e0ad4158807f05562fe41dd81e9018e01ac5f28bf117ea2fe41b5889717e629a42e4827d064616b44e0888911022edc5de87170536016c431876910520a1c300862717d207bc0b584f3040219f40d787bb196616a4429879309c210220d7c5bb099a06c466181090ed61a5432981e1174206ba14dcbe515062fcc415830d078e1da44fb8a070f2a1d8c3bc84cd11222e4414d89a10d29218e3ca83e511851fa63fe8fce82f719b40bd479f9d3221ba39ecbf708ae2fe238bcbe70baa1bb659b876d0dd907f64a7894d0989013e5f481fd009d199e33385fa8e13182c262467b9c8e2fa45f18da30dea2322242cbe5116a1aec14942979cb639647568eaf052e21c424246779986256a092c13b061a04940f0465f82c6197a337c4f7036613a22efc8b504960ab2224cbeb0b7227420a9c1dd0212054c2248aa517e517465f286bb150e04ea0ecc0bb007e07622cdcbe90c3220341a1458f8e2e2fb225ac05b00a6014438c8be8891f2fa40f98c1f03e905b633b87090405000e015800302d90ff626187350266218c5f343738ed20ffa1b2c99706b10d8e53083fc860f408c7e3856110d6) (q (ReplayFast.packedGroup 6 0x113a000c0f10001093e5f988f3161201aa124c201100d08fe40188fe847b16cc4cb86070ced018e3b4806281470d3448480a317d9072611e823f0391089e727893283a308040e8421181e22002035c06b17e5077e2608bf2836f08444088be683672fbc4d783e8835f1bc47228478835b3a9475d418f97da3d941c78936831b2fc417289af0fe5032e5fa80cb019e03342328bf682db033c066846517ed032e5f280b301962a1c5f840cb80062fd4059835d17da0d242d3882f01962fda016c02d0711032e5f6846708ca12b401682a681672fdc0278bf908e211bc06883bd0366415c5fc847108de03446dc80f30a7e03dc00583bd17c62f9437a8da3033221747498543009e01fc45a839d1fc22fc439e8bf308c62fd413790350872000c7dc902305720adc15a82ab0b5a3a64381859f0196249c4378839063602cc0f08f5102da1afc74288c103ea2fbc0db8bed1ece07b2059cbf908e211bc0688db901e614fc07b800b077a2f8c5f286f51b46066442e8e930a861c0c74c80cb124e21bc41c831b0006167c2318bf50e7a415c7f080b31f720ae415a818f031a240c7e78f7d1ece155484190231ea21afc7b98f890ab2156c3c68987064a3f647e2883d07c63e8a065cbf908e211bc06883bd17c62f942318bf5009e01fc45a839d0e7a2fcc2d6843901660ae415b82b105562fe42cf8be317e22fcc0d68b3711822fbc33484510ec2032a0b6cbf917e605ec3b58bef099a0ea423a410b9cb2396c40d88211809032e5f88a69007e20a417680ca81f72fcc13b876e80e720940b6406781ba077a027cbf117ee2fe402780cf019a0eea027cbf7021603ec5fc873d00ce000c7dc82b9056e0ad4158807f055610e4238846f077a3f848418bf9009e01ca0b4ca6502af19cc377410b97ee2fe4033873d056e0ad403f82ab087211c423783bd021620ec5f7410b836e2f9207dcbf717f2118a033c2b1056a0adc5fb8bf517d205a40338465005a0dba059c0b317ea2fe42318bf6816702cc5fb80c9018e0eec5fc40b39ea2055c15882b5056e0ae439e8003035e2fe40d982ab17ee118c21c8be5116a01fc5f1839d17e616b43a085a91fc22fc405986b901f502ce5fb846308722f9445a807f17c60e745f985ad0e8216a481a846f08e202cc7b38bed1b7203cc29f80f70016368c37a819910ba3a4c2a1905704de3ee481189271d1e0d2c2a783e317de05ec742893510721afc0fa81ec81f72fcc59b8be30c1622641f18bef021603ec40f845083eb3a641b041eda1060f8c28f8bee836701fc5f18be50e4622d409c887b054102ce5f288b5073a10e41e280a90166129c254827881672f94312813b0b5a2d140598420835f055c5f28bf70e7a10e40018fb905720adc15a82b100fe0aac5fc847108de0ef45f88fe1035e06dc0d941df81c21a420dbcbf317e22f8c53286ab02be23e4473892b10f62edc32985b304ea0424283859f0f7506ce0398bf6835f2fdc5fc8463210610e4027807390762fba027cbf717d22fb42948db901e614fc07b86c11d262f9433d8e8f06962f8c37a8da30016150c82b806117ce013c30e883906363d440bd86bf02ba3d9c7b985510dca15645f6903517e609bc8118f510a2a3d647d18f6f05f60e6c1d48bf311f22fa42cf80730bc201c43cd831882f72f8c5328bf3112e17243398697173216b443384cd05361f4a0aece4717d22f9c718817a82af2fdc06780cd07762fe2092c43902d612a427f40bd8d6a2f92059c13b096e16b422a85a90e8102ae2318bf880f32f942d686550c2901de15a865f01a101ce0ae81f9091d01be30d836480c72fc4534828c807b1c245f340378ef2134a019c84717cd000e5fb80b317ca2fe42378471077a2fc45f18033000600dc15c80330b52230201bcbef06be220450a884080072fdc5fc846317ea1cf45f98003161602cc2378471077a2f945f1807f056210e40378033056a16a46658bf1057201dc5fb8bf908c62fd439e8bf300062c2c01b8e850a8202cc6dc80f30a7e03dc748854308de11c41de8da317ca2f8c37a819910ba1c0c15882b7087201bc0198e99111a20e418d82b50b520544137903505720aac3fc867b0a6614d43d988c10ff20bf402d90831fc2415c5fb902317e62fbc7d1835f09120dac4be84d5026611447a88109091a00f403984450f02018a03bc99b133219f40db8bed0c421da403c8bf106be221c03b88ac80f323045f740658402209c5f3400381662fdc5fc846f08e20ef45f28be300fe220403280030e4a04440d74003856e01fc39e8bf3087201bc0598bf717f2118c2378471077a2f8c5fa8033006e0ad415885a911022f945f88a830c1e019405582b91d0a415c7f08da30a8236e4079853f01ee3a442a186f5033221743818e99111a20e418d81510cf614cc29a87b3017a000c5d4807906be22fc07c897d036601d423b875880f323045f7400397e6183c0558e4700b62fd42d4829900063a648418ccb02a22f9437a8db9133219f434c816b036e078413c828103ea2fb47b280050516164c1d68f73040638bc2aa8f890a5a3d6c7b7892306ea01e441d8a0b07d6104c21540bd81662fdc5fc846f08e20ef45f28be300fe1cf45f9846317ea22045f88a830c1e019458485ad081204440d740ab97ea009c3fc87f50b5a19f2032c03300fe02cc5f28bf11506) (ReplayFast.packedGroup 6 0x3dc749433981ee002a062c0c50a610cbe0628532865303147474309861214ba191c3090a7d03ce079852e842308445f8431991962faa186c4bb0f5504be386812e81b7036c362429b85362fba0f6caa503d9059e0b38bf683a7074c5f4430b88ae2fda051c90b01450bee22b8bf885db23d45f941d981aa0762068cbf90b3e08d41db80d0806f2a9401b420f9252083a04fc92d013d0b9649789c107fd05ee2a1817a82070b5408142d38bee20da0bdc17b106d00c62198030858303cc29f41ad9d3205440d642b985963a140058e910a8508160308204856f2fa43d18be9116a0db215acdd10e76373a158c7fb17cd022e009808a855f1c040888342845325044a9819e828f024c2ba8229028d0aae5f8835106a6067a0b9c7dd02e6135a153c5810f9d0a865f2805909e900c65f280a705e61fac018429b9732113214ccbf11506067a148c46317f109ce65784b284cf3e945f7858104cd09ae20285db0b7e2faa09fcbe30c1604fa02bc62d00ad094e3bf8bf8848f16e42ab422b9246235c3c2853a82db0c040b6422180c22fa20fac8f309fa28ec2088bee83db2c2c46341db97e22a1c13541d380b20f8204bcbe30d5a025a0e8cbf30ec6171a0e3cbf3166e0e9205bca09016d02ee5f380d701762cdc3018382837f16fc11b41b79f9a28dc7e741b1a0ae2fdc5fc90830a42261c22b418397f2118c5fb417f85063d4435f41678a2e14120aac59d02cd02860508e31113205540cc853f01e60c246dc8da3038e2fda0aacbf7014238c444c8beb0b7e1a020a9c2210a5504de4988828814302845fc410383260e1a050c0a117e2091c1848da30dbe1b843888bf703da097c0818e451c9e24cc09b8bed150e24ac1bb81530b7a396c72c81b701e636e410982030b3e029c05783eb086e10bc177415397da189432d869d06ae127c0c1895e826f2f9c1848da301e636e45fb87d50cb20eea081cbf708de0c246d180f31b722f9c081865917ee06245f881370612368c0798db917ce19645fb87d5077504de5f6892b03622fb45a288b50c4a1b543658bf1150e1c845f386df0dc20b8446d86ff026e05fc43c88770bce0554105877d03b6201c0a9804103a106c65fa846281432fdc5fc81f517e2028438882470612368c36e81b1135e2fbc5fc89c1138e2fdc12383091b4603cc6dc82e114a616f40df8be703a61ef20fac25f03db226442181be83a72fe42de86df0d96225c43c88770f561b340e9857517f1074e0498bf90a42101c1298bf5065e054a050cbf717e22a0c12383091b461b2c37086dd01e636e438884db06d622a40e981bf17ce097c05083091b461b845f881d317ee22a436e80f31b7207b45de8e591cb6124c40d8bf703ea0f443fe833d0fa102864998e4f1c8a19740c3843911262ef45fc841b08ae0eec5fa8bf304560bfc28880a102622fbc1d7854d14320a44207898f168219f20facbf908ae20ec1d78bf283db2fdc5f582f3070906fe12383091b4603cc6dc871111322fac06182bf033106c65f880f31b720b842fd8bf7043e22a443b8beb0f8a064c0d08be703332fa472284a1044d05ee38185f681a31114646407f86ba2a1c18940778d6e14ca016cbf9053201dc72282cb00162fe45fb846f08e20ef40688da317ca36e418486f50a7e066435b885d1d1e3a4c1a585430f3e20e47a8831b0d7e2fe45fb846f08e22fc40df8a65005a2fd403b8be903622d041de8da3061214fc0688db917ca1bd40cc885d01662a1c7b386b714f62a247f09057210610e439e8bf304de40d481180031f720adc15a82ab057201fc5db81ed02f62fcc47c873504e6102a0bdc17b126a07d441d8bf683eb3e8c28a8bf502f63a140fa429997c6032406383bb17ed09ce39386f2837f0ae41398bee836301dc5fc8bf708de11c41de8da3061214fc0688db917ca1bd40cc885d0d6e02cc5f88be9116a3f8482b8439005a000c39e82b900fe222443d8bb7148629340df80b317f22fdc237847117e2290c5db887b111201dc1de8da3061214fc0688db917ca1bd40cc885d0d6e10e40168bf50e7a0adc155807f05320a6c53d8a8917d222d45f9867306aa025c3db86fd03620d0c3e0817a85373a1449a81510a6a3a64299429997ee20ec5f741bf85362a1c53d8a8917ea2fcc2e182990ce60d5408e87b70dfa06c41a18165037e078434a88f714720c2a14cce450596002c74985431d1e0d2c7b38be921062fd48118fb9126a20ec41c8fa306361ecc1418f73074e1b9441e8fc50ac21e342768987064a3f64223829903d50a6e1398bee8533204c154427397f20ea42f141ed97c609cc4c784ec80ef2fc45fc80771b7203cc29f80f700160a641cb8e930a861c0c0598be5150e3d9c001859f1d321cf45f9802d17ea09bc81a90231f720adc15a82ab05722fdc82b846f08e23d441de854f1fc2249c43788390d7e0a6c74281f503d90a6e5fb843900fe05ec41d8bee85332fdc030883b17dd032e2cf80ca82db14dc32640778006005c03b40cb87522442017c893113a3012016c0b306ba000c1a480cb0532129c0b6882f17ca2fe4017846d00590a6625280ca805f2fe4235402d86ba076c5f88a87005e00b2149c0170b410a1e3f48fcc850715442a987851ee5005e21980a70682005a140c30908fd09e6447838c84c31afc2aa8f73074e18f212dcbef01e2))) (q (ReplayFast.packedGroup 6 0x17040fc80cb085a10c423c4069912a2cdc034411b97ee118a080cbf1135e0a6203ac07517ee118a07cc07517ee118a03ac0750d5a2fc204ec0f107d101d65fc8bf700ea125c53881010ce62fd444b8bf1013a188464f821110660bec5f9809711f22e643b182a0813b027424b807521060fd45f8892b1fc2415c5fb838f14e240d45fa805b17ca36ec3a386a905820d747b2833909b626e44da82fb17e6408c13d826f0e2e11b4718866d110a391c12f8ec313860d0448c8543069617dc18d8555052a09aa04ec49700ea2fc44738a7102022fd444b84df013a327c5db821102d22fcc13a8096813b125c538807517ee04045fa8be505f6137c1fa88e717e219cc44b8bf3176e09d404b833f0422096c36b835d0905025e5f98aa503a101d62ed809d17da2fdc18986a9092e01845f38529040a29c40808bf500b62fc40828bf311f22e6403a820703ce03e407a882909aa046c2e0802906ce10e45fc87230dfa07e43cd859f0b420eec0f08117014a001439785e880eb125c5f68bf7040a01845f38bf1020a14a42468a7102022fd404b807517e22fcc5db8b9911f2225c419883510a200fc07885b70cfe1e643cd803503c22ef4163407597f22fb424b8bf7040a01845f3809d021e04145f98b9911f229c4080867317ea025c44b84b30fde01d418b87af0316056c0a782a103a10b1e2e9838c8543219441d81410b59043e17882d5005a08c4163410586162fe204ec49714e212ac26f8bed17ee14a4080867317ea225c5f8809d0b861bf437b851d17f20c2c5f988f9173216b42db83fd03a20cfc3a4409d97e22fb45fb849709be0c4c53884ab00c22f9c10281010ce6025c44b805b17ca0a84087843305fe00b419581050d3e2a543a5849f0fde0f8404e84a30b2612b45fc833b10c1127e5f88273106620d45de833f0af218d2189c49717ea127c1898bf0893f0c2c5fc449797f2176c24b449b930209c224cc1150f59125e5f783a90bc5018e0318bf0892708ac7d642d99c9e0b62107c9c1041d123e11880030b19123602d87e5040200a223fc51102511136118844c852b3a6414a447d86521b6448c4261878e0b4c2fb826088f315940488591088911b631184fa88d32b6c035444d85e2000c16342eb97ce1f94175440392320e7204bc87d012d075e0eb88ee87373a84138437f92460dd21b7cbf311f2191a189ca690d5a2fcc08088f9173226bc3cc834f0f3610e2164c64308c9055e7ac8156852b24642264215923226020e4ce8d073505d610a8414812f025c5f8415786c2100a08dca7102ad025e04b8bf881db07245f34097812e2fbc2ed83a90bc5025e532867302362f9c35680970df6239204bcbf90236016c3568be70bf22f94125860b012e03b405f80c102e907263b6837e82eb2fdc1dd411b8d5a1fdc125889700b611b4532811b06d624c4495892f17ee062423c8bf517f211f45f98b9911f2027437d870702ae0a544a2876e82371ab42368a650ce61fdc125805b0bb621fc5fb8bf90312046c37d87130e0e055c4728117052a03d4306859f06de2fd40b48bf311f205d45f985b7173226d4078876f0b0604cc0e441758bc6181208dcbf717f211b453286730236094c23f860517e6115a08dcbe517f211b4532867302360d74526817517f20c2a0bacbf30f521b5c4fd873e813b2fb45f28433013a163a0b4cbf917ee115a08dcbf90d5a11b4532824b00b6046c5fc8bf708ad046e5f9811b09b62e645de86ad14ca040433987f7112e0b2407884690ec6231443281750a45046e5f28bf703ce180426f809701da02fc1dd411784a6136a04bca650d5a225c0b480968203045c0888156813b0274189810102360d52236cbef08da11fe1d48bf888fb2fdc22b447984960dba23bcbf901a20eea23ac76b099911b62ed85e317dd11ae21c83fc87ab2a943ca43cd954a0f3206bcec5005a3b0a06ac0d501ae0f5222cce9902a211620b4c11502d1119e424884b0b0d1196371837688bf05443194455894224647618e99089b3a84138c1511031099e1338270886f2f9c59b805f0d0a140c0f0442f86ba200213fc4891f723f02036c24b04fd007e010801f00320b8444a889900da2f8a0abc89702ad10ae06c80d50b6e036a153cf5b08f9099e1538266884b0cbc48987890fa10b165f582c518ae12fa210c195034e2f9c42a8be8825704ac5f544158d0e1e1a207c41907fe0dca205c309033238c2204c4a11386244a1c4ce45071110160398912880726f41bb83ff8f0a3dba156cbe500a60ab21f4c03f0cfe07721edcbe9116a1e5c24c4025835600921bfcbe7166e00f2184c30912660dfc3f1828087b3104c22242038756080c48942d992661b64079410597ca0bfc082412b913204aa119ca1d10260b620aac23302a90f56352889908bd0f462fb817e878f0d0438141498502244a0a0c141029213ba1e2c8f914c225821d6c28f09c10e7674c815107373a842bd439787ca096a079c0f312660dfc3f189c287130b04727837f033238c44e14385870a2fba1c3cbe71c5e1284201438591f22e64212844e82f715040bd42d386720d042a1870305a50e0e552886286ef3e2c41e43759f16234a1b9cf8b0ab10d967c488d285071ecc14143618f663dd21a9c6bf05050d4675c88fe85970b2c748434985963a4a005c2cb001503de07b8e908683) (q (ReplayFast.packedGroup 6 0x14a45fc88950eda02ec59b8059094614442568063034e1e7439685d50052046c3b484390cc601bc032406397ce2fdc015806117de2fe428884a3095a016459b876d112a1314022806281972fe45fb8bf508c501d6354802a80cb01940f0406f97ce182431c406388de0eec0ce83f080572fc45fc85db177a32bc5fb8be7112a1db459b8bb700f62fb453f892b0056018c107890f00de032c2ea81a710fe27143318683013e0a342d683710bd61dcc1ac8721129e13240bc8827076a07c45d0812480c7060c5fa402b80f62fb41fa8fa517de2fc44958a7f071e3d94723908317f2176c5de8caf20ae2fdc5f388950eda02ec7178711166e2edc7f08be51b761b2407983411d321c0c03a890f01961e74444809f00c61da4761866f09d2369414685f705a604744cb894f0aaa056c7a884c9074e3d64015818f0aba3eb47e3886b064a158c06a8987107d03565fc846281972f9c44a876d017601ec5f68bf1041e2144487892b14fe176c6578b3701da13140a784e909ee07f44a5828d107e27143b485b708d20f5203ac18317e900ee03a803a80f72fdc03d846317f101ee5fc80cb00f62fdc2378471077a323417881a10f85032e5f88bf717f2115c5f982610eda2f8c44b859f00f608c41788bf5087209ac5f78b991172299433980d510a2032c2ea858303b909ae5fb883a84c32fc45f38bf900f60bc45fb8c8d034209841358bed150e02cc3df426b97f20bc40d0802d0f7d098603d8bf717ce2fe40d08c8d08de11c43478be4849b2fcc2d6847506ad07460e8877484773d445f68f65071e151a11cc0a9090901ee03d8bf717f2118a0e8c43d0609050653082d680f72fd403d8bf702822fe45fb8456828309ec41d8bee81f710141d540f99eb2063a03dcbf717f201ec2314099928e2534035407b97ee01ec41d8bee812f143411c407b80f62fc203fc4390f3501ee0a080f917e62fd403f8be717f2025c35d807b17da2a1c4958bb701f62edc5de807b17da24ac03f8a8701f22fcc5fa85a517f2050447c8b9917ee2f9c0c48097087213943cd809f06b20d5c4c9835b0ce202640f3804110a208ec1768865111e116a07dc439013e0d644c9809903ce061c108856f03a102665fc8bf708de167c1dd85a108ee029412685e880f72fe42cf8a61028203e45f988f917322fd45fb8be7031214a403d836b125e24c4439836f01f619ac4dc851d075226aa03dcbf70a522fe4530814101f22fcc47c8b9900fe2fd45f3818908e209ac07c8bf311f22fd45cc8bf702822fe42cf84390f36025c5f38a611fc211c482b8f5104de408c81a8e310e2206248418ec31f720da437484e5095a0ccc23b80a50e8617a41e7807b1f4601243f3809911ba0cec0578693070236e4130409997e62f9c2c984d70212026439c85c684d7079443981df0ec609ac53086bb03ce015407884db0cc60c841a6831e84d70ccc5fc859f077611dc05282e70e8509867b380f304c107965f988f9173221cc08d864f0c2d05062de8bf881f32fdc17d407f97ee01fc41d8bee813f03e40a7407fa0ae2fd40a08bf304de408c04b86a917da3b0c71887111b7603cc1e385f717ca029c17f8bf90b3e0b4c7f08bf1206a2f9c336908317ee3d441a9826b043a0a5424883111386391c1f2809f03ca01fc108414197f22fdc22b4097812e2fc208ec3231c9e0504387847d0735025e04b8bf517f22fdc231409797f22f8c356889704f2025c41d8bf6812f2fbc53283550ce6047404b425b84b62fb213ccbf708ad025e5f18bef0ce629a45f98097053605142d6409797e62f8c5f7844f0ce6025c19f424f9f7216241278fc484eb3ee42af855b1f8a04d47d18156849f0d941ff8374836f111c0db824e84b70d5c44d81e0849f204c35e415b9eca2fb4321815a82b32fb40ac8400840f3abc1478eac8047008c010841483f3037407087e68317039c07787e68037006400d841482b70e3c4de414f97f200ee10e803a82831abc184411b90e60f2c21c824e82330cc42be402b8056208c1434111823204444ab410f864a420c31f40cb8cd6147419b891680772fdc0a7803b023204440658bf117da23e4530892b12bd00ee01d8bf0819714a41028bf111f229840ad403b829e046c5fa81f908ae36941918339029e046c5fa80cb0b4a2f8c087818b04ee11b47238e4f0cda24cc1a0854320ae0e3c1379035204609ec718828112320d2c7f0803b0b4a23e45cc83050c4203c407d8851176e2ef43b18097165e16b4338814109de09e4432403b97ca36ec35486c900763d942018ec3063620742aa908304d507e65f3827b08ad062e2cf83e2821f053c1fa80cb829e046c81a8bf517c62fb47b380cb17c62fb40a78a6111f22e6408d8bf5135e14242d6818b0d51032e08783a90b3e2fb406583950a3a0f3c3a8410f820a420c7d1859f1f722f8c0308be7040a043c7618da51c620c242948a6111f22e6413783231fc210e4238879b03f217d4024843d136a1d0c05283bb095a079c43980fa83f307ac81187e720ae3d44130418b935e14a4541830b0e9211aa065cbed0d52167c0308be714c2016c06583a9072a0f9430f83cf01e2077401f8321033e05a61ae822e82b7046408889570a1e21ca0a7cbef0752167c203406597ce22545f8866100ca184c3ce84c90ed208a2065c3950ad614a41d481890052) (ReplayFast.packedGroup 6 0xab20fec0f7019507ee2fe81e083f32fcc22b41f797ee0bec5f9414982920eaa03bcf5900ed07ce5f186a707ed01de7b38f6f00ed07be29380e508e507b64de84650046006c14e8818829339140a48be88377368c0f78be282eb39145f48da317ce38c414081f280ef3a146d18be31246052c0c5807708e61e240ba41b997d207ac0db82a8831f3a1433288dd040e080a08ec6db081d046e5fc811b17d604742dc8bf6823b06ec5f68be3023a063c5f28bf112560d7a0d8c8e303c1063e08d8bf917ee11245f38bed17c606ec0de81b8823b2f8c0dd81b917da04740de8be6823b3ee47b28da306463a1407b817d0e06046c76285f71d1a3a6475081511032190c0bd810d17da04745f58bf90b3e23047d1815b01b62f8c0f690231fc21e345fb844917ca36e437a807707563d6c0c7824f064a06c2082cbf5206a04120f6c16f17ed06e65f982fb17ed046e2ed8bed03760fd40dc405984763d447b2886d1f722fb41c780591eb204541278fad208e412433a83251f821344394811a83732fe45fb846317c62fb40dd81ed17ee0bec8119057071e368c1918e8501ee05f438180cb1ea2153c7b285551d1a0e7443684191d323a8472281bd1c620a045f38be917ea40d41378bf103ee2fb44958b4502a23a144b3815f0372138c6dd41f79fc204520f9c9130da606e20f8c023031624020f7cbe51b721bd403b41ed97e62fdc17d41d982a215ea0ebc1b71cb505265f38e2f094205220e9c6690bf506f647c8b3707a506ee5fb883b17dd06e66d18be31226196c197842501ce11ca076d02b01d9069e5fc85b9044a15d41ca419f84e2126c369806a833b0f5c3c5417d8646102a0bcc3490e0505de7d1823a82c707ac324411b91661574385878d205215dc81d90510235056600d8481021d04960928308820b22cc1378104829f1f9c48641158c863d6413a8f6f0f1a248c2b8824f022904761c78418820b15c408e4007800e2fcc08241258db2089a08dc0bb0235047e7e081f91219043e2ad86490f1a043a08ec0bb209e046e08d8236822b02ec1928115046d046e23d80b4822b190405a410d9eca2fb41c7855481ff161482640f9863a15ca076c31d2081037e7e38fda81b73f142af40d99f8a3f6a06ac5410a91032e19c85428017002c2a140c58a82150a05dd0830a7902de84183b2816b420c0be409f8e86056204cc00d0a15025e50c823280130c04004408981b2036a03ac5b1012d01be1398bea804b0da4012406b80ca0312034c1ed17e50196184832880c70e9c2ae40599ea203e201dc997049900ae08a8218800f2fdc03d8bf100c60b9400383e50e9a2fe45db8bbd00760c2c2318059150622d40158443017a1a0c01f85e7087202dc14c822912aa01aa015c05900f62fc4003806300761c6417283e50e9a2fe401587d508de11c41dd847f03d21d7c5f7405980f62fc4003806300761c6417283e50e9a2fe40158be50faa01642378471077611fc3ad81e917de03fc4d7835d0c69015602a8bf080c72fd40c140079c8e00ac3368bf100f6176c5fc8bf70312001c718825f0e22018c172848f1d8601945f28db91506270c48c8295078e0b4c1ce828300d214a4185806f135e29842c5871d0e9221cc1b7406f97ee2fbc41d406980f62fdc82b8bf91fc22fb47b2838f07ea190c7d28419137a3d447ac818f1f5a115c5f790830bb6060c183406580f600ac5f88bf917ee019425187d508de0eec2d0875b08fe2fbc5cc89af0b8a0254285406580f62fdc5f683f510762fba031cbf717f22fd4231405594c2040201dcbf90bb600ea003c02b17e22fdc0c48bf90bb632bc03d889500ca0b9404f81d910a2001c03d8bf100ca0b94657802b17ee06245fc85db013e0764428876d112a092c43f80630a5201845f7809700aa08040ff81fb037a06e40dd873309aa11c425680890762101c2c885990a8a024436783dd016a037a02acbf70a5207cc0f781d302d601545f283d5021a07a41dd406390fe01ec5f882e5195e2fdc5fc85db013e07644288b370eda22545de8bb717da29fc495890f06b217ac337806f0e6601a44a7819f138a1da42db806307a9001e24782730baa07a4003852908e20eec256805509aa06f4014400780f62fc41728caf00562fdc5fc85db013e07644288895091e09cc2ea81e90f3a1da43d8876d177a2edc5f68a7f1256243c1ac866f132e264c0cf8947087211bc2388457013215a405e85ad000e0bfc331849880df264c487824b17ee0624100817703e60f040eb812480cb2fdc5fc8bf508c5018e03d8bed121e2fc44958a7f029e13a427b894b15b620fc035402b97ee2f9c44a876d01762cdc5f8807b195e2fe4015868d0f2e0bac02282b110221f8403180cb07ca0b940ee8851063207a42d7806517ee14a402c81f702c612b4237876480c72fe45f88bed14fe0e445fa846280572fc45fc85db195e2f9c03d80751506032c1728063005621fc2ea809f0e9d00ae5f388950eda02ec03d8bf100562fdc03080cb05ca214403a852917f232bc59b84c5023e011421c847108ae0a7c03785db17ce2fdc0308bef17f20da4196859f080d01be03781a50f42015406480290966198412581e107061da4467406f97ee2fe423885db17de0cb42cf840680cb2f94541874e80c701ec5f885db00562f9c5fb806117de032c17280751506)))) (q (q (ReplayFast.packedGroup 6 0xbc4107406b8dda2f9a010c5bd0041019e0ce902280b304d44a1402f9d86035c4164027859e0614226402180422fdc231402197ea2f8c0338bf10d5a3d440fb8da306463a140fe80f717ee415c0138ec3061e05440108e99035a17dc1a9806b00b207dc03588f91b460c8c74281fd1ea2009c761830f01ee06b42fb83531d3205445fb8be317e229a47f0806707ea26bc2448bed1ece21b401780611c620c247468ea110323d6408e8f6f00e62fdc41d40739f46073c0f680731f5a167c49180190a4d016617d883b1f460e9c02c88191d423a3418480a101a638c2017cf51004e3b0c6d183231d0a03dc0d685f700d6019c1fa8f6710da2fc40108be3177a1224534810103ee2edc0fe830f06a63a640a886ad1fc205f47468ea110323d6408e8f6f005e20ec5fb402f9f46086c0f680731f5a248c7bd8f7d0bb21ddc4d3802f0b9501ae5fb883b17dd016647c90231f722fd4137903517c62fc43568a691fc23d440ab8059021e3f347e786651482149c08a8f6703b624ac0af85a51372274c11e884f03ba01a40f5404f950e0842010c151004e3b0c82b8bf700ce00840fb8da306463a1407b8be301122fbc7d18e99035a17dc0278bf71fc23a146d1832307ea12245f6806b17da368c1918e8503fa3d441878353074e36ec5fb81f702ae01cc7d6814b006e01da027c2fb2046013c40c82031d4238c474681bd0fb20662027cfb91b460c8c74281fd1ea20c3c1a983a71b7607dc5fa826f206a3f845f18f5902ae09d402c8361021e1e347e68fcf0cca04145208527064a04541278f67124a06f41d5804f02e9022641d8bf680d720641018ea11c623a340308198809f368c1918e8503fa3d4418781ef0bee0d4c1d3818903ee23e47dc8bf504de40d45f18bf114d23f84718830904063a340ab8ea1049a043c495815f0cca23744b084870b261baa01bc0611c61009e5fb806700420b3c0278bf700420b3c5f88067004e175c066802d0d8e02ca013cbf7004e20ec0a882fb204600840c982cf20ae07dc5fa8be300ce2fc4356811b005a1efc258824b034e38c47d18f511b460c8c74281fd01ee1c0c2a78db917c62f9437a806b0af60d4c1d38bf1026e39145f78fb903ee2fd413790350d5a29a47f0887b1112221c27680cf0cb600dc09780f101120c147b3404f97d2175c02740cf9b460c8c0fe80f70e06153c2bd8353074e07ac087815712ce3a640dd40cd83260be43df80cd019e0eea044cfa317de3ee408a815702b1009e0108bf703260b3c5fa8be300ce2fc43568a6903ee000c3df824b029e11345f2822117d204dc013808910762fda044cbef135e222444381d30ebe16dc01b80890c22066c0848868829f0b3c00184ae80cf3b146d183231d0a03dc0f98e310e0617dc7a8802117ee11246dc8be317ca1bd424a815d033e3e8c0ab81f717de07f418783531eb20d84207806b17d60b3c7f08067040e06bc1d589a31f5a065423140679ea23e8c0ab8f5917de3e8c5fb824304da092c2248ec5109a408c2318fe117e21a8c5f2905717ea40d413780671fc22fc4351818d091208847b3814f00e5019e7dc824d021e2a1c03381ea832b3d641b0905717ee01cc2448275049e0bec1928194835f24fc32d81ae833f15d41ca415d9c620194742819f02b908865f28a830c1d07ce21a8bf117ea2f8c0108bf704861a8c136824b089207dc0d385750729069e5f18a69166e182c5f28bef07f2213406988ab0f8e228c0d383a50871069e47c8b3714d2182c4ab843911f2077c5c78a6917ca114414f85ad02220944544840c81a72f8c39b893114d2182c1fc88f9166e13b40f985ad0bfe16dc3b08450804307dc5fb80210b722fac5f880d317de20ea0cac32720460412010c02117ee07dc5f880d317de15d41ca40d397c62f9c44c8737037a034c1108bec80e7415c5fb855d12860c940d3402197ee118c5f182870dea3f845f88f511b460c8c74280f71c5e1c0c76285f717ce07dc0108bef037a3d9c43681fd0a9e0d4c7d183a70e6e415c5fb8bf5206a09bc0398be717c6391c722868101a501ce0398bf117c62f9c0fb802117de06f45f6873717d62fdc139819517d21224069801705c208a40d488a0832b00845f7828717c629c45f3860b17e21a841fc8fe11ea2368c1918e8501ee38bc18487031d8a17dc0fb81bd1ece21b40fe854f06a63e8c1d3873717ee3a3459b827317d2391425080d305022604114826103da06547ac828d0996053a039cdb900d609ac0f68f591ede01cc7d682790519053e7b7814e851b415c5fb855d12860c940d3c327034e0412143cbf117c62f9c0fb802117de1cdc5f58bf717ca09cc5f480d305c208a40d488a108dd09e6244824d034f0bec81140d397ce2cdc5f1860b03e6034c1c9402197d62fdc0d3401980320082139cbeb057e033c06683ba84530b8444c87c4804300842e78c4706f507be6d183231d0a03dc381414b9ece3d441018f591ede36ec7428da3029607bc3c4832e83df3a146d183091d1a3a847a88bed17c608a4491832f031607ba135ce851c5e01ac130c151103101ce49189a30046062c03988d0849b3ee47a88f6717da043c7e68fcf0cca081c520852710320452119c7b9113d08a67b383510cf2052a113cfc100362432101ce851b76080a107c41717d5080e0798e8d1d42081c40c4201819e) (q (ReplayFast.packedGroup 6 0x1cfa036cbf508c501365f7883a80930bec036807f04f62f9c02b8beb000e2fa45f983e5107601ac0268caf01062fb43ea8049076e0eea024c06d00fe09ec5f3805717d6001c026806b10762fa45f983e5195e020c5f687d50526005c13b803f173223e4530859f0d261d5421c847107760d34024879b0eb602642a5809503ba0a6c2fe871e81072fcc13b803f173223e453080a70b3e2fa45a285a503ba079c2fe862302ca020c2fa804904a6027a041c25b0b5a0d5c0f08433120607d439f83b7077501fe5fa80aa80db167c5f783a90466101a035c06b17e6115a035c06d10762fbc4d788f9108a27ec4ff827700ae2fac0038be907ca1a2c035406d97ea118a035c9af0c690136364805717d6001c5f4824b116a01fc08d883b009a025c5f98456809b005c2cf80a70866069c31585a1017e01341c5806d206a020c02b8beb000e2fa42cf806d015e094c46f88b51f720bec7f08fa300ae3b0c5f580071c8a36ec1c481790bee0b041698e9917e6408c137844f1b4a01ac11f828307de1e342b880bb035e02d408a88b3064a19247a88156812f20ec5f789af14c201fc02b8beb000e2fa445b88af19720f941728bb7043609dc47c8b990e9a02c401f81b30ee217f404b834f16822cbc3bd851301ea0d8a0b0c5b50a4a10ea08dc11b17e61aca09ece45027a2fa20aac6c30939046e02b8beb000e2fa403f8bed07ca20ec5f782770b4a07740f38659077502fe125805717d6001c5f480a702aa167445a8333068e08d405f816081b3046c1cc80d8827f046c06cc13f036101de03b80d883771e341928571116602ec08a81b1816a06be119823680e72fa43d2845280cb05d47dc8fa300ca17dc1a9886d00e604043c68571017608dc05a811511660c9406c864903ae207206cc6791f7203620b0cbe5014e092c0b0838a834f015c5f5800717d2014c06085de833f3d44082419d97d207ac35e851a83230b34174418d837a369206cc11f01c203620b7ca6103b505165fc8511077504f65f38e2f081101ee5f481e10d0a0aba018cbe50b3e08c403d8333006101761db805c81b33ee47d18bef0c9203641138480815f02bc39740c38c120f0a018cbe5018600c45f2411f9f46055c33c8fa317de192406c811f03d504b64e1815e819f2fb45a281e28103033c03288d50cb604b2035cdbb071239145f484dd00d61b4c404405797f2015c5f8808117de26bc530816f033e2f9c5fb8277032608cc0ce8be9046222145f2871d027a2fd4231413d8162082c1f2846f0489040e2c5875e81032fc4119816f033e2f9c5fb805717f222145f28a83033a2fa41488bf503aa08c40c9808111e211bc23881e706d209140c883e500b602c4341844280af05bc02b813d00ae05bc5fb81450ed62fdc1198b0b02062fe20a2cbf5052104f65f788f917322fe40d341038462167c22b83a907b210e42664057827a2fc40b7819f17ce2fdc0d7810300ad04f65fa8bf717f2118a081cbef14c22e640ce8be90bea19c45268a5505362fe409e8145110a0f2202bcbf717ce06745f48bf9110a2f940c68be717ee2fe44428be50b3e2fbc47c8a61173209dc119819d17d20c2c0818bb7110222245de83e500ae10e42378471077600d41118333014a02543a18605053603c40c0861f0685015e01f8bef14c22f9c0c982d517d2079c020836908720274078819100ae078402d813308c20d12081cbf70206031c06488f0835f2fdc41d418d831a2fb2090cbe5150e04820d3cbf7061610e4231879b17e904be5fb8bf5206a09bc097419f833e2fe45fb8456833f2fdc0cf883b17ed067e5f7827b01562fd207eca610cd627d2066c37f01fa03320b7cbf717e605ba0cecbf70b7e001c5fb82170c89037e4a1827f01bd06365a2880482bb3e8c0c640fb8046062c0ae80fa83370c940cac8b30229063632480d9031e0822033c0672049002e165800a830b0d24005417582460d220afc21504e10576011801b053901ee179807a820b0a9c24940d381a618dc08241598492041a0a7c13501a5052e5f386850fbe0782097c325064e15c405d812f037d04fe825811c826f08540ec412f9166045405a4125864604940be412387120b0416c40b7a0a202da08ed05108b9046e82780b6822b413c21f410fa05640ea086cf5b06c102ee82b80ba81b7106406d410586e6036a080c3a701b5035e20c855a81a70dcc2ae406580ca0d2a067c9190695033611583748133004c04c40b386360432050c17b021902260d88bee80ff2fd4231407b84022f9203bcfb9026a1922010cbf9043a00845fc407386460c241a08065069617dc0ab89bd03e22072035c0651d4100860108bf705f50086010806b17e62f8c1c28bf7107501ae5f9806b17e22fdc01085bd00f6118c5f48bf500e615d41ca407397c62fbc26f839680d72fdc22b802117c62fc4534807317ce22945fb85bd17e601ac59b876d08420efc2fc820d027e2fbc1488bf50b3e0ea421c87bb024501ce5fb844917ee0bec5f98be3004201cc1c2883b17ed01ce5fb883b17c600842de8bf717e2118c5fa903520ae3f845f286a104fa1bd46dc8ec51ea2368c1918bef1f4609ec718830900ca0d041a580cb0a9e17dc1a983a700ee01cc5f48e45103a0a5c40c8e991d4101de5f98bef173223e47d1826f1f72408c7a88157021e01fc0f5407397d6) (ReplayFast.packedGroup 6 0x391c0ea807f0175019e087813f016a019c07f811c81773d947a8801100ee027e3c680ba809b15c4026409197ce062416f821d07d6027c20984390122072c09985e4817715c405e404d832a02ea01dcfa317de3d447b28e8502be057433c8325121a00ec7e0804c81030dfc04086791f4a01847b240bd833602ea05bc0f9022a02ea00ac0c7002a054a009c013017a2faa05ac0b5016d02ee05a80ba80f701ec5f3404380862f9a057c0af17d503c610b89ca807f037401f40eb842e0642073c30302c1015e02b87ca81b71c0c0bd83d080df38bc03740b5816a06ba003ce4717d2001c15c409b9c8e2fa40038e850595015e02b8020809b1c2c244804c80bb031c02e401f8516026c1098be70f2e08741cf878303160bbc342801f04820ac2000c0010041035e25d874f03b902be16282bb03520ef201ecbe7113200f2047c28b067a023c20f88b0814719e4051408d97d209a41ed404385be06241f68042803b04940c6825e80232fb41c78f651ea23ee443680d701b604d40bb400f97e203ac5f484a117ce396c72c881b00420b4402b823301ce22044458bb7177a2fdc5fc819303f20894078800d001e00440648651015e10d409487c3095a2fd45f2869b00b6007409d8a4d14f6042c1e080f5011a025404980fb0b89023621c825504ae042413284cd07c603ea00ec0f101d62fa42508be701ce2fdc0c98021019200340078bf900ae07e405784ad0d36016c119843517ea1944112888111123964168801d0d3a1f4400288f3011a03f417e84d510e610e40da87c9114d03f60ac816b0512173207dcb8f17dd03d620985750b8a050c45840f197f200840788087002a004c11140f197f22fdc1dd40e797f203ac5f484a117ce00841198bf70326090c07380c9077503ae5fb802105a208cc2eb802117ee032406383bb17f1039e0108233002602f206cc0c700e5030e21087970579028e74280a2817f004400a8bf9077502f60068015058502c64b883c480e700845fb8073048e11ba057cbf700e622145f340a982de2fc2039cbf700e611bc23880210b720b441de85d680e72fdc2318be517da2fa431280a917de2fc45438bf5168a02bc15b88b50ba201cc10840af97ee02bc0d583ba815f0084168822517ee16e415e80c9077502a641d8bf6814b18c418640a3921a03ec0cf409f8ace1644222409d97e616b41d281c308a102660b98be6812f16b434281e10ef60eb2044cbe9101a04441a1408597e62cdc0ef83b90ece1a22041cbef0a4e105450f822d09e2104c3c8406d82a23a6474282c101ee06b40364081871e26f2003c007004101fe103881880df03cc5f48e45094204b2036c0f3039101ae089842701d5019659b89970185012e74282c101ee0e243818e4517d22f9c71784a1138604da023cbe7008e012a026cfb90e161fc40c781188093024c171857f04b1001e02b800717d500fe07280e7011100ee45980d8806b04344de82a7020a053c02c81ba80032fdc22b823300ae2fac003804917d22f9401d8001009a01942cf8bf3173223e44198835116a00d402b8beb000e01245f48be50076000402680650b3e29845f98833106a00fc10f86bb05220ea41ca8bf5079e11bc3a180a5077602640f384db10a205a4190403580d6220c21c84710f3600d412983330bea119c0f383350b8e0c840f08ad915ca23aa01acbf311f22e643cd803511062ef45308bb7106a20cc5f286bb17d222d40368a4d01e2110430f80a9017a0d0c3a185c70302212414d406d97e623e45cc879b006a298401f84db0bea2114233835d010a0cd40fd406b97ea02aa032c83317ca1aec081404d90762fba000c2fb0466015c5f58bf3000e2fa40248be500da01fc04183e5000209dc137859f173223e45db90231c8a36e445a86bb0bde38c44e18be7071206140ba8ec31fc22ef421c847108c61e6c81a804d04a60744199844f1ece079c6d2809d01021cc42fb831b1ea20192026cbf317d62fa413b8bbd00d629344da804c80d72fcc47c8b990f3600d45f58be50d760f9413b803f177a2edc53088b5108a161c116863506ba02143d285fd00de16b4035408597ca02740ee832103c20d34117861907f628fc05482a509710006119807f0752015c5f58bf3000e2fa40248be5007601b404183e50b3e2e6447c8a61116a1aec2f78463087211bc2388bbd0132025c000888f17e62e6447c803507ca2edc53086bb012e18d41ae8a7b0782301403589f5082202140e28740800318d401f806f06ba1e9c3d285dd06420d341178861082212b43d480010ce2079204cc3a90b3e293407881e7088216840548395079e1d0a04bc51d135203f2041cbf508c501fe0368bf300ae2fac0038be900922f9435d87ff17ea0f94081406d97de20ea035c85b10ae1332026cbeb17e60f945db8be50d7622d42ee81dd00de187c42c885f017a133201dc2fb00ae2fac0038be900922f9445a86bb17da04843128a8712562fcc0268b9917da10e42318bf500760d62026cbef1075012622b804d00ae2fac0038be900921e5c5f387d50f461e942cf8bf300da03c403582770bba1ac419080a3077501b602b8beb000e2fa4024879717ce01343ea8bef0a220eea035c5110775013622b8bed00ae2fac0038be900921e8c3d2806b17e6013407888f9173210bc03685a50bba09dc07e83a90822))) (q (ReplayFast.packedGroup 6 0x6643818fe1020e2fdc17d902300161e3402683251f4600c476185f700a203f41648f5100ed00c67d1804b009e00c4054823317ee008401680eb00d301740d588f0809f08cc5fb800d0a4a193417a8fa31fc2041c5fb82fb2046002c3c6804d064a00347dc8ec300a201bc5f880011d0a005472282cb002e1c0c76185f700d22fc40008e85002a391416580171c5e1c440cc87031d8617dc054810717ea36ec07e804e80df19247e68fcf0cca2904293807a80d301bc16440518f0a01ea025c0a90f2e2fc400a80171c5e3f84119810717ea2fdc17d902300161e34026832500423ee406f856d05c63d4459b8a6111f210e42378471074a02240f5864917e200047428e4505961c440cc87031d32054406880510c76055c07e807f1d86270c38280f11b7100c67d18bf1015232bc0008e85002a391416580171c5e1c440cc87031fc208cc0838bf7043a0bec811800b0f1a0134192800d00423ee402580b905461d5c20e82530c9211c474c80510c7602147dc8bf100023a142ca80311b7201a44e180fa806300c401040859d8601ec40c87850591012e395804b1d8601ee5f880011d0a005472282cb002e38bc38881990e0617dc7d180a90f2e2ef45db8fe1020e2fd45fb82fb2046002c3c6804d064a12847dc80fd00f63d9c5a280ff0c9226f4027810d1b7602d203dcbf100023a1400a80171c5e1c440cc80fd1d32391416587030bee3e8c05487971fc2041c5fa8bf705f6408c005878d009a0c947dc80df0592057432489c305023f347e78dbb1b4a2cdc5208a3b0b36052a025cfa304662fdc010846f009619642ab404b820e2fd45fb80df002a02a43cb801710f601ec717871103323f845f8800105f6408c005878d009a0c9472284a11f723a145f28db90096270c10a80fb009e192404281ea815300845f5823317ee087423784710f9a017438240698c920b240548f66802f08cc5fb8021016201a400b8bee81632fac12180c701920eea034c83b17ed005e0598ec317e232bc7f08233020e2fd45fb800105f6408c005878d009a0c9474280151c8a0b2c006802101be3d4459b8e99035a014400b892b016201a200bc10717ea2fdc5f8800105f600540068fb91d0a3d9c00b81151b72047c1c480fc809f1e5c5f882c91ece0db40aa804e81672fc40008e85002a3914165810717ea2fdc01088850e062f943cb859b10763e8c5f7800d01be00b40928b371ea232bc7f082fb2046002c3c6804d064a3ee408a81eb0c9226f40598f6710da3a6402840b382420502042c87b01be2cdc45e407b81c20374071807a8017021400a823317ee3ee40108f5117e200047428e4500163b1418782cb1d3206b441d85ab00a23e8c6dc83530712040407e8156810b037c59b8f5117e2000474280151c8a0b2c005800d020e2fd45fb80211f722edc5de879710762fbc7d18a6111f2022474c81ad0a9e01441a983ef023a06e44368b451ecd01465f8800102a23a142fb857b1d8618ec0cc83890e2236e44428e2e802b00841198bf7002a0034030883b17dd00565f582d1044a06840e6801301920eea006c10717ea2fdc119802117e22fb417d800d107602f45f58caf002a0144034401597e200040a88e851d32035406f8021017a3b0c0838bf517ee20ec7d18bef001a0bec8118bed04de40d47f08e45059606b42fb80b31ea206f400a809e80d32fbc2cf8bf11256298408b85e1010900566d2817d01f900360108233020e2fd45fb8be701b22fc416f8bed168a037c41d859f17de23e403481e70082065c0068dbb150e18940e888b50422178421c87a30efa056400a81330bc900365f3810717ee008411980d917e2000441d8fa3001a3b0c7428e310e2203dc17d80f30e0602842fb80fd025901a6010823317ee2f9c06c80690cb20eea034c0df020e2fd45fb8bf110762fbc47c8bed0b4a167c495823305f62d145f280cf03a2138c18285e1137210e431680690bba254422540d997d60364121412da046037c5fa826f206a3f847a8809e820f2fdc231401597ce041c0ac818909b100365f6802117e201cc00683b70cb208e400a4129882609740ef41259efa3dec2dc822517e200040c987bf022203ac17a85670ada0e8a08ecfb91f9a3f3c332813514823e8c29389bd0201010e5f385930085046e4368e85042a057c0f680768233008432c87d5077504560e38438802f005c2384037871200dc07940178042005c3c740df97e62fdc17d405981be01645f741139c8e048c5f38e3117d2391c336812c803b391c00e409781de1d9c04b40678aee019a037c06f17cd028e742815f0145034e7dc88df0c9101c603880d280c7055c0314019843a167c00c41118046006c0a640c5820218dc031402d805a0362028cbed02222f945f880c500a219641dd411197da2a1c5f8410b81be042c249410f864a0c54026410b90763e8a026d03517ea2fcc811826f0099040e5f48625116a0d0a038c21d06ee0dfc7d18023003601c2042cbf3125623e4042409f9f723d940ad80770202027a07fc1b901c2067206bc0d717c903f674c845e81f73a64007c00f122605444b340f98c7601fa062c35d150e1d1a05ec05d00e502d64e1845880ff20644b38ec3001e244a024c28900920b6a01dc0f31d0a18ec38880f70e0617dc7d1823b1ea20314187835302021e342b8803b1386) (q (ReplayFast.packedGroup 6 0x36e45f6838f00062fa45f3866d1c62037c5f88bf701562fd413790351f72002c81180011fc23a6441d803a802700840078bf700062fa401682d10bad003e0018be917d608940108bf70b72068437c801301920eea006c0410041002e5fb82fa800b3a1474c815101f1000e5fb800317ea118a001c0df00062fac2dc802105a2005c5f38225001a0af40d5800517de23e459b800f00062fc400b8be700422fac2dc8225001a1be416882c50496030c06f8b37057a06ac0028bef14c223e4044800b135e0064132834f002a22c2007c00f010e0eea00cc0e5012d00160018005004100360018beb00420324006401780062fac0108bf70b72064c121801301920eea00ac1a906661782007c0df17e2000412c848b025100365fb80c7077500165f8800117d60b4411289b117ee168c13280af08dd000e5fb84630016003c5f783f500063b0c5f880011d0a00346dd8bf717da00dc07e80031d862fc40008e85001a36ec16080f717ee003c5f7800b0e0617dc06d84891f463d447f08063000a0c9419382fb009900160018ec317e20004742800d1b760b0407b800f17de002c1fa87030bee3d447d181571ece19e40028bbd00b20054486400f90762fda006cbf70016003c0ea800d004200143ea8bf70cb20eea006c0170016003c0ea80df17e20b9445a8003195e2fdc5f38e2f0f2e2cdc35c801917de29840308e450b3600341408da5006600f401f812b08461842006c0031d862fc40008e851c5e1c4407b8be70016003c0ea8bf700322fbc03081990e0617dc06d84891f4600147a88fe108aa055c031801b00160fd47b38f510cf22fb4010800d1219006e17d8059064a0c9c231804c803320ec5fb40178016003c0ea80df17e20b94137800500063b0c11980211ea22fdc0008e851fc2094c4d78a53138a2fbc7d285dd0aea005c0058bf1001e26bc5f781d5000a00845fb8001017e051c23f401797ce38bc59b80a50e22082c3be876101ee032c0a8821d052204c4203883f0b32164474c81ad095a0f3401e830f206a11bc3da9023002e17dc43b8da50eb612d41a98393070e011407e8039006a06940a4400f97ee2fd4231400597ee007c0018ec317e200047428db9058203dc0028e2f01e61c0c2fb800f1f463d4407e80cb061e0d4c0058bef0912018c7f0815707ea3d9c33c8bf702a23a645f38bed00c204f41d5810b064a0c9c2508e451386028c5f2805514c226bc06f821b166e1e5c45a8a83177a2edc657859b0036039407788bd0066132c0468da50eee0ad414281a304ce006200fcbf508c5006e5f78be7166e1e5c5f288b5069e0ebc09c81e1117e24f44cf89a107be165a007c83b17ed00165fb846317ee20ec5f8800b17ca2fd40ea830b204600047428db9058203dc45a80031d862ef45db8caf00423d445fb8fe117de3e8c1fa8055006e3d9c38180db0bee21b400289bd018a1e34026832500b2243407e8678800b037c5f788f917e2298400589af17ca0754000821d05be2a0c7be8111010624ec20980f50dce01e43a2400397e232bc11980211ea22fdc00580031102222400d8db9000a003c010805702122fc4000822505a226c400281470016000c5fb819304661efc00d8be51506220444380df04c609940c1808b0b462fd403984ad03ce010401c82e50856016c06b400f97de0fd45f68f67109a10d401b80271d322fc40008e851b720b0407b80cb0e06153c09285551c8a05445fa902317de298400589af1f462f94541822501be3f8431d857b10da26f4062812f00ba01644868679001e270c7188b37022a166c1a788b1075e10e41dd84130272009404e4005800a20ec5fb400581be21ec4448be7166e017c0058bf100362f94541888100420b440018225177a2edc657800117de086c4d78a61015a015445883af0826025409c825505ee10dc0848005056200f41c983df008a24f407481270431006e444887b00420b440058003044a2fc45de8bb704662fdc06f8001110a23ec5f381ab166e051402f8bef043626bc53080ad11620ebc209809504aa0424158803d0726203c40587ed07be011415580e9127a00aa00cc0ed003240dc033401981be09bc05b401781260e7c3c180230036012200ac00b07ea2fb40108bf1135e2fdc06f883b0436005420980f5011e149a00ac02300362fc40008289043a3df47bd89a70bb200840888241176e131a006c01b00461e0c1cf8bf117ee000410e859f01ce029c1778111003e01f2005c02117ee00340058be7002a19643ea83ba802b2fc40008e85001638c438880f7035a041c5fb823305f6408c41d8fa317de08740068be7017e032c0108fb901be3f845f28db901e601b418d8471002a298447c8f5106a6005c0c4802f02da006407e8157018a1e3402683250c9201dc32b88dd1ece164c02181d1013214340e08090802f002c7188bf1000236e40368e850e2203dc06581ad06363d441a980210466041c5fa8bf717ce02fc10e8471002a2ef45db8e9901e618ec5f282fb204620ec7d18bef02a23ee47f08e45138601fc0ab80c50f1a0134192864900b201dc0db81051ece040c0c788891d8500565f581930f99002e005824b043a00345fb82330042005445a8be50c56196402983ba802b2fac03482ba80172fdc005883b17dd002e5fb883b17e2000474280151c8a0b2c00b8e2f0e22) (ReplayFast.packedGroup 5 0x2fe40008bef10762fda000c00117da003c1fa800c8003003400783f500123d447b38bf100023a14001809b001e2fa45fb806104be1c0c7238e31002636e44e18be70cda08540ec886d000e153c0bf8011040a14a41b5823309aa1ffc01082df0016408c7f08005005e005433c84590046005a004c0091ea23d9c5f880011d0a000c04d800f17d22fdc030825f0e06391c71880131b72270c5f3866d042a076443680070a9e05fc3ff823300420b7c00590231fc20de47bd8005005e19e422c801786fe005a004cf511ece2fc40008e850006026c0078be917ee018412f87031c8e38c40098db913862f9c336821503b221b4003854f02fe0044102852906d608cc26a850d02ce1ffc01082df0016408c7f08e99000a002401789130cf21164066801780e2042c087401597e2000416f800317d2087401488170b25004e010800f17ee000c5f4806117ce0814008836b085211bc1d04011801e000c5f48bf700c22f9c006802100aa2f9432c87d5077500361198bf1001e2fdc0018be900023a140098ec3001a018412f80fd17e2000474280030136004c761800f17d22fdc006806104be05ec38185f71ea20d4c06f88f914c22f9c3368e31040a14a47dc800b2046391c7f0801117ca36e44e1801717ee005441d8fa2802b2fc4000800f17ee003400a80ab095a000c7238be900c238c40098ec31d0a026c12f87030bee05ec7a88353002236e44e18be70cda002c8118fe102ae03143c6804d064a046c7b3837d0702218200bc41b09aa10e400b8fa302ae03143c6804d064a046c3248f671f9a3f3c49583051482274c0b8401790762fda00acbf708e100465f38bf7023100365f880df001a2fb40088bf504de40d40098ec30006026c0008e85003a036c38185f701fa3d947a8886d17da0e3c0078bf70016408c0018be91fc2020405d401197ee118a006cbf708c62fc40098ec300023a14001809b0e0617dc0508bf717d22f9c0c4802105be005400590231fc2005c008878d009a0c9400c801b01820034272804707ce072c16e80d303fe08ec7d1809300ea01ac10e83f307c5006e00a8bf7077500660108bf700062fa45f381870775005e0098ec31b723d445f880011d0a000c04d87030bee044c06f8bf504de40d40508bf70016408c7f0809f10763e8a00ac01500263b0c5f880011d0a000c04d80210cb21c0c2fb80a117da037c0078bf701562fd45f281e91f72002c8118fe1002e20ec5fb40179f46005c5f880010006391c01086591b72048c0098ec31d0a03f200bc15b018a1e34530892b00ca0acc02685b7064a071c0b14015804219645f280131d86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040400000020000040000000000000000000080480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040400000020000040000000000000000000080480100000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040400000020000040000000000000000000080480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 99, 182, 205, 234, 242, 251] 0x8040400000020000040000000000000000000080480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
