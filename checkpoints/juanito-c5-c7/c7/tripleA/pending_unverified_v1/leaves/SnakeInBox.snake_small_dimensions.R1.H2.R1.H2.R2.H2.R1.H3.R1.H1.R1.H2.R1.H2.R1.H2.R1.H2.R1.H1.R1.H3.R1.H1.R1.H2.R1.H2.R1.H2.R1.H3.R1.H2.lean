import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe21a428849)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x15587a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfedf625e)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd5da4346)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12c6514a0)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xbdd742e6)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x114e22442)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xea5cd252)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xb2d5e2ba)) (leaf 0x18a22442883)) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x10ae0e264)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xdedb636a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x137e6827e)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xcad8e240)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12163b272)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xf55e3258)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14d86a)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 3 7 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 66 [65, 68, 98] (by decide))⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c236450899)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x2b9))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x105603404)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12589a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13165b27a)) (leaf 0x1e23bc74871)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc3d8023c)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe214424811) (leaf 0x11be3026e)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf05d93b0)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x157ea8290)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xb8569236)) (leaf 0x19226444885)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10f617268)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe45c124e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x142e7e284)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xd1d9c244)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x127e48276)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12e8ac)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x151872)) (leaf 0x3205c0a813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 24 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 5 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 2 3 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 41 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 34 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x1ce38c33863)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1025fd260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd85a9350)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13d8ca)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc0d7a2f2)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11862926c)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xed5d3254)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x153ea028e)) (leaf 0x2023fc708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xb55632c4)) (leaf 0x18e23c44887)) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10ce12422)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe0dba372)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13be704de)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xce595242)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x124e42274)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x14f8ee)) (leaf 0xb21240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 4 6 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 1 4 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 39 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 8 5 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023fc7c8f7)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x108e0a264)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdcdb224a)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13466127c)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xc758730c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11ee36270)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12c828)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x14b866)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xbad6e238)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x112e1e26a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe75c738c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x148e8a288)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xd3da0246)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x129e4c496)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xfc5f125c)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1538f6)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 3 1 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 10 2 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1ae34c2b853)) (.fork (leaf 0x10317b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x130830)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xd75a7248)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12d6534a4)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xbed7623a)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11662526c)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12a8a4)) (leaf 0x10d1b3)) (.fork (.fork (leaf 0x10616f) (leaf 0x150e9a28c)) (leaf 0x2023fc7c8e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb3d60234)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x1821041f831) (leaf 0x10be10266)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xdfdb836e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13a66d280)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x121892)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12363f272)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12d82a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14e86c)) (leaf 0x9211404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 4 2 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 1 1 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x63e))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x107607262)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xdbdb024a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13365f27c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc4d82302)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x106151) (leaf 0x11de34270)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14a864)) (leaf 0xc3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xb9d6c2d6)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x107145) (leaf 0x11161b268)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe5dc4386)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x145e84286)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd2d9e244)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x128e4a492)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfb5ef25c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1528f4)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(finish h)⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 49 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 2 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x19a31446885)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x131832)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd95ab354)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13065927a)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc1d7c23c)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x119e2c26e)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12b826)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x148860)) (leaf 0x2023c4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x11b806)) (leaf 0x18e29c47887)) (.fork (.fork (leaf 0xca15424845) (leaf 0x10de14426)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xe25bd24e)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x142854)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x122894)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x126645274)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf85e93d0)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x1508f0)) (leaf 0x12223c0880f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 5 1 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 67 [71, 83, 99] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xb0d5a2b2)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x109e0c264)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12681c)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13f84e)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x120890)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11fe38270)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x10c175) (leaf 0x14c868)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xbc571238)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x113e2043e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1298a2)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1458da)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd4da2342)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13c8c8)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12f82e)) (leaf 0x1ae31c43847)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1548f8)) (leaf 0x16a2cc1a833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 0 2 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(pinD h 51 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 3 4 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [107, 67, 35] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [25, 26, 89, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x19a32c2684b)) (.fork (leaf 0x10117b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xffdf825e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd65a5348)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12ce524a2)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x11d88a)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x115623444)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xeb5cf252)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b86f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11a804)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x10b13f) (leaf 0x133836)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x140850)) (leaf 0x3ec3f87b8f21cc3585b076)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xcbd90240)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xea15429815) (leaf 0x12263d272)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xf5de4258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x168eca29a)) (leaf 0x10a20c02803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(bitC h 30 0 5 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0xfe1ec3785f) (leaf 0x2bd))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x106605262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdb5af24a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13e84c)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc458123c)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x138840)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf0dda3b2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x15aeae55a)) (leaf 0x60040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xb8d6a2d2)) (leaf 0x15222442809)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x110619268)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xe55c3250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1438d6)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd259d244)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x128649490)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfadee25c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1776e72a2)) (leaf 0x420740c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 5 6 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 2 4 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0xf21d434865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x18c711620))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1035ff260)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd8daa352)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12fe5827a)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x11e80c)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13783e)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee5d5254)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1546a128e)) (leaf 0x2023e4788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xb65652c8)) (leaf 0x18e23c43883)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10d613424)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12789e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13ee764ea)) (leaf 0x2023e47a879)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xcf597242)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x125643274)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1706d929e)) (leaf 0xd212414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 17 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 1 6 (by decide))⟩,(up h 67 [65, 71, 99] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x119882)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10960b264)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdd5b324a)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0xea19431825) (leaf 0x134e6227c)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xc8589310)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11f637270)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf3de0258)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x105175) (leaf 0x161ebc296)) (leaf 0x7e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xbbd70238)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11361f43c)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe7dc838e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x149e8c288)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd45a1340)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12a64d498)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xfcdf225c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x17e6f52a6)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 50 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 3 3 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x10a17b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1015fb260)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xd7da834e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12de544a6)) (leaf 0x3d83f0780ed1d43905606c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbfd7823a)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11762726c)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xecdd2254)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1478de)) (leaf 0x2023fc788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xb45612c0)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x10c611420)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe05b9370)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13b66f280)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xcd593242)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a8c4)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf6de625a)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x16ced229c)) (leaf 0x5a09406805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 23 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 11 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 35 7 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 4 4 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 1 2 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc708df)) (leaf 0x1fe1fc3783f)) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1328b4)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdc5b124a)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x133e6027c)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc6585308)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11e635270)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf1ddc3b6)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x15e6b5294)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x11c808)) (leaf 0x15626c4788b)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13583a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe6dc6250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x144858)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x123816)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12964b494)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfbdf025c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x17aeee2a4)) (leaf 0x14226410819))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 63 [55, 31, 127] (by decide))⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 6 3 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1d232454889)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2b5))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x104e02262)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd9dac356)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x130e5a27a)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xc2d7e23c)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11ae2e26e)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xefdd8256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1576a7290)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xb7567236)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0xca12422805) (leaf 0x10e615428)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe35bf24e)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x141e7c284)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xd0d9a244)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b846)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf8dea3d2)) (leaf 0x20230458841)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x173ee02a0)) (leaf 0x15e23c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 24 2 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 36 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 2 1 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 20 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0xb1d5c2b6)) (leaf 0x12621441803)) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10a60d264)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xde5b524c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x136e6627e)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc9d8c240)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba15429845) (leaf 0x139842)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf4de2258)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1656c3298)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xbcd722e2)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x114621440)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe95cb252)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14ce9228a)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd55a3344)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12be5049e)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xfddf425e)) (leaf 0x1131c7)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x181efc2a8)) (leaf 0xfe1ec1f83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(prev h 0 4 (by decide))⟩,(up h 65 [66, 73, 1] (by decide))⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 13 2 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 51 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 35 3 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 22 2 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xf21a42c849)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xff5f725e)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd65a5246)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12ce52278)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x11d80a)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11562326a)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xeadce252)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3b85f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xb355f2bc)) (leaf 0x12a23442883)) (.fork (.fork (leaf 0x10413f) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xdf5b724c)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13866927e)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xcb58f240)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x121e3c272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf55e33c4)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14d8ea)) (leaf 0x790ea1cc390610a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 22 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 0 7 (by decide))⟩,(up h 66 [65, 70, 74] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x202384608a1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x2bb))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdadae24a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13165b4b4)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc3d802fe)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x11c63126e)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x157ea854e)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xb85692d0)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10fe18268)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x128820)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x143856)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd1d9c336)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x128649276)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfa5ed25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x176ee62a2)) (leaf 0x1a624c29813))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 2 3 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1d638c35863)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x102dfe260)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd8daa248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12f65727a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc157b2f4)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x118e2a26c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xeddd4254)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x153ea053e)) (leaf 0x2023e4788e1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xb5d642c6)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x10d613266)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x12781e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13e6754e8)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xced96242)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x124e42482)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf7de825a)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x16fed829e)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 1 5 (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 40 5 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x119802)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x108e0a412)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdcdb2362)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xea19431845) (leaf 0x1346614c0)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc7d8830e)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11ee3646a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf35df258)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x14b8e6)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xbb56f238)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xae12423807) (leaf 0x11361f26a)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe7dc8250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14968b288)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xd45a1246)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12a64d276)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfc5f13e0)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x17def42a6)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 31 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 3 2 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1b634c2d853)) (.fork (leaf 0x104a07) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1308b0)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd7da8248)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12de54278)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xbf57723a)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x116e2626c)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xec5d1254)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14785e)) (leaf 0x2023fc7c8c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb4561234)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe05b924c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xccd92242)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x13a844)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12d8aa)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x16c6d129c)) (leaf 0x11221404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 4 3 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 17 2 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 1 2 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 8 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1e23b4688cd)) (leaf 0xfe1dc3783f)) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x132834)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xdbdb035e)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13365f4bc)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc5d84306)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11de34466)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf1ddc256)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14a8e4)) (leaf 0x64048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xba56d2d8)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x111e1c268)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe65c5250)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x146685286)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd2d9e33a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xc216424819) (leaf 0x12964b276)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfb5ef3dc)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x17a6ed2a4)) (leaf 0x13225c0c817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 63 [59, 55, 31] (by decide))⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 2 7 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x16a2944a885)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2b3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1318b2)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd9dac248)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1306594b0)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xc257d23c)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11a62d26e)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12b8a6)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x156ea6290)) (leaf 0x42004))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x11b886)) (leaf 0x15222443885)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x10e615266)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xe2dbe24e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1428d4)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd0599244)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x126e46274)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf8dea25a)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1736df2a0)) (leaf 0x13e23c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 5 2 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 9 2 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb155b2b4)) (leaf 0x10e21441803)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x109e0c416)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x12689c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13f8ce)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xc958b240)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x11fe3846e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf45e13c0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14c8e8)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbc5712e0)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe8dca252)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14c69128a)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd55a3246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12be50278)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12f8ae)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1816fb2a8)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 0 3 (by decide))⟩,(up h 65 [66, 67, 1] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 7 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1aa34c2a853)) (.fork (leaf 0x102a03) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1005f925e)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x124898)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12d653278)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xbe57523a)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x13683c)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12a824)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x15069928c)) (leaf 0x2023fc7c8f1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11a884)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0x10ca17) (leaf 0x1338b6)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xdfdb824c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x1408d0)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x121812)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x122e3e272)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf5de43c6)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1696cb29a)) (leaf 0x3205404805))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 22 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 4 1 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 1 1 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1a2334648c5)) (.fork (leaf 0xfe1ec3783f) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xdb5af35c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13e8cc)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc4581300)) (leaf 0x1ae2dc4b887)) (.fork (.fork (leaf 0x104151) (leaf 0x11d633270)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x15b6af55c)) (leaf 0x43))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb956b2d4)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0x102145) (leaf 0x110e1a268)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xe5dc4250)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x145683286)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xd259d338)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xb215424819) (leaf 0x128e4a276)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfadee3da)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x152874)) (leaf 0x1322540c815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [67, 91, 107] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 48 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 2 5 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x15229444885)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x158880))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x103e00260)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd95ab248)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12fe584ae)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x11e88c)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1378be)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xeedd63aa)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1546a1540)) (leaf 0x2023e4708c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xb6d662ca)) (leaf 0x14e25c47887)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10de14266)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xe1dbc24e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13f6774ec)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x122814)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x125e44274)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf85e925a)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1706d95b0)) (leaf 0x11e22c0780b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 17 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 1 7 (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 14 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb0559232)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10960b414)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xdd5b3364)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134e624c2)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x120810)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11f63746c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf3de03be)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x108175) (leaf 0x1626bd296)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xbbd702de)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xce12423807) (leaf 0x113e2026a)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x129822)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14585a)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd4da2246)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13c848)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfcdf23e2)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x154878)) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 0 1 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 31 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 50 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 3 3 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1ca38c32863)) (.fork (leaf 0x10c17b) (leaf 0x15787e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x101dfc260)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd85a9248)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13d84a)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xc057923a)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x117e2826c)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xecdd23a2)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x15369f28e)) (leaf 0x2023fc788c1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xb4d622c2)) (leaf 0x14e23c44887)) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10ce12266)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe0dba24c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13be70280)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xcdd94242)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x124641274)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf75e725a)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14f86e)) (leaf 0x11e21c07807))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 4 5 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 1 3 (by decide))⟩,(up h 67 [68, 71, 83] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 8 4 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x2023e4788e9)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x108609264)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdc5b1360)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x133e604be)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc6d8630a)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e635468)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf25dd3b8)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x15eeb6294)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11c888)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1358ba)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe75c7250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1448d8)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x123896)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x129e4c276)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfbdf03de)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x153876)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 25 2 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 6 4 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 31 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1da3345688d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x105603262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x12581a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x10aa13) (leaf 0x130e5a4b2)) (leaf 0x1e23bc76871)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc357f2fc)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xe218428849) (leaf 0x11b62f26e)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xf05d9256)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1576a754c)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xb7d68236)) (leaf 0x15226444885)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x134838)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe3dc024e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x14267d284)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xd159b244)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13b8c6)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf95eb3d4)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x173ee05be)) (leaf 0x19e23c2780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 36 6 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 2 2 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 41 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 20 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x105109) (leaf 0xb255d2b8)) (leaf 0x14621441803)) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x10a60d418)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xdedb624c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13766727e)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xca58d240)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x120e3a272)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf4de23c2)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x165ec4298)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xbd5732e4)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x19216424845) (leaf 0x114e2226a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe9dcc252)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x14d69328a)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd5da4246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12c651278)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xfe5f525e)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x181efc5f6)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 2 (by decide)),(prev h 0 5 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 51 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 3 6 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 36 [34, 44, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 35 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 22 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24cc48f8921122623f46dc889d115e22fc46788df11ae236407184c70f3936e6490891f12c6225444b80e509921e726dbcdaf1b6e25826d7c9531afe25526dbcdb71b6236d44a78951127224ec6d788e1120230c44988db3923e1fbc4904c319862245a6d7c93b1272235c3f488d89b6b36c46da88e69b6336c461b88d09b6336c46be88c09b6336b46d888b09b6f36a46db4dad9b5236b444f4da99b5235ec4454da99b5236ac6d2887510ee21b4437885f109621143e588469b6f36dc6d68db11b6a30dc6be89371862245c49a8921123e227c45888c111a2239c48088e111c6235c46c88cf117e22bc44e8895112e03a4265879c986336d46d48d7b1b5a36c46be8c3719ae30c46d388e510ea23fc4458919113e23ec45888e1118223426dacdb5186e234a6dacdb51afa230a6dacdb11b6a22ca6d8cdad1b62228a6d6cdad1af622326d6cda91b5a21ea6d4cdab1b5221826d5c8591af2216a6d3cda7120d36de6db8c371afa36d46d88d7b1b5a246c48e890719ae23fc61888e511a6230c45988a3111a21e46d3c86d0fa621ba618c90711ae1f9c46c4cd7920e23b43f588ee9b6f36dc6d88db5186e35f46bd8da91206241447688ef19ae223445188b31186234c47288e711ae234446088b1113e222c618886110ea02ac4364c3190b230c442d4cd79b5a36a443c887b10de218466b885a9b6f36dc61b8d7d1b6a36c46bd8dad1b52369447488eb11ae234c46188b31142228c44a888d10f221ec4368863002621144254db19af636c44474d7b910635ec4424db7986e36dc46a4c37918e36144644db79afa36dc4624d7d916e35f445c4db79b6a36dc45a4db59b6a36c445288a7112a223c4418c37110936de6db8db5115136de6db8da7112536de6db8dab110136de6db8daf10d536de6db8db310ad36de6138c25108536d66d38db11121369e6d58da710fd36ae6d78dab10d136be6d98daf10a936ce6128c23108136c66d38dad10f9369e6d58da710cd36ae6d78dab10a536be6118c21107d36b66d38da910c9369e6d58da710a136ae6108c1f107936a66d38da5109d369e60f8c1d1075369660e8c1b107136866d08be49b472f8c6d0c7af17c136566ca8ac89b3f36545634d9d9b2a2b126cdcd95158536666ca8ac09b2f2afc6cac7a71579364e00488130015364600488110015363e004880f00153636002880b000d362e0028809000d36260028807000d361e00487f30015361600287e3000d360e00087df0005360600087dd000535fe00087db000535f600087d9000535ee00087d7000535e600087cf000535de3d887a90f8535d63d787a70f8135ce3d487b10f7d35c63d387af0f7935be37f800a9adb1bf40054d6b8df6002a6b4c6f90015359e37b800a9acb1bd40054d638de6002a6b0c6f10015357e377800a9abb1bb40054d5b8d8e002a6acc6c50015355e361800a9aab1b040054d538d7e002a6a8c6bd0015353e35d800a9a9b1ae40054d4b8d6a002a6a4c6b30015351e358800a9a8b1abc0054d438d5a002a6a0c6ab001534fe00586a9001134f600586a7001134ee00586a5001134e600586a3001134de00586a1001134d6005869f001134ce33c80069a6319dc0034d2f8cea001a696c673000d34ae33880069a5319bc0034d278cda001a692c657000d348e32a80069a43194c0034d1f8ca2001a68ec64f000d346e32680069a3319240034d178c8e001a68ac645000d344e32180069a23001c32080049a1f001c31f80049a1b18bc0014d0b8c5a000a684c5590005341e276800a9a0b13ac0054d0389d2002a680c4e7001533fe272800a99fb138c0054cfb89c2002a67cc48f000d33de246800699eb122c0034cf38912001a678c487000d33be242800699db120c0034ceb8902001a674c47f000d339e236800299cb11ac0014ce388b2000a670c4570005337e22a800299bb114c0014cdb88a2000a66cc44f0005335e226800299ab0dac0044cd386d20022668c3670011333e1a18008999b0d040044ccb867e0022664c33d0011331e19d8008998b0ce40044cc3866a0022660c333001132fe1988008997b0cbc0044cbb80120cb40054cb980120cac0054cb780120ca40054cb580120c9c0054cb380120c940054cb180120c8c0054caf86020012656c2ff000932ae17e800499530bec0024ca785f20012652c2f70009328e16d800499430b640024c9f85ae001264ec2d50009326e169800499330b440024c97859e001264ac2cd0009324e165800499230b240024c8f858a0012646c2c30009322e160800499130afc0024c87857a0012642c2bb0009320e15c800499030adc0024c7f800a0ad40034c7d800a0acc0034c7b800a0ac40034c79800a0abc0034c77800a0ab40034c75800a0aac0034c73852e0002638c295000131be149800098db06540004c6b83260002634c1910001319e0c7800098cb06340004c63824e0022630c1250011317e091800898bb04840044c5b823e002262cc11d0011315e08d800898ab04240004c53820e0002628c1050001313e0358004989b01a40024c4b80ce0012624c0650009311e0318004988b01840024c4380be0012620c05d000930fe02d8000987b01640004c3b8092000261cc047000130de0228000986b010c0004c3380820002618c025000130be0118000985b00840004c2b803e) (q (ReplayFast.packedGroup 6 0x3dd60aa8d749ee70ba46b84f718f66027c0488d7107420ba41f54efd809e3bf2786cf0d0f413dbe0418d709edb3dac20087b69ed71dc43da83fd0f453da63d986e11cda1d9a7b1cf630f9237a27b3c7670f653d9673683c70f653d8e3cd8c431896006a7b0c1010f393d7e3cd8c43189600c46f44f5d89ae1e727adc7a11eaa15e40df87a29eb31d7c3d94f5781721f1c05e4f5583d61e827a9c5c90b8a1e843d181bf03d53d461f5881507cd3d3e37286e11e9b0f9c3d94f4b8f42311462081ea9e9315b42b98f4784261e8a747ce8f0f69373e0998dce9e8b04cc0c14f438c6e1eb27a0c45f0a753cfe3db878b0e6a17243c14f3d860a104a71cc3a51c721eca79dcdcb07323c9c3908e889e7304cc0278f069e6f197432c8d729e6b1ecc36f875e9e6703dc3ce4f3180fa01bc6b84f2f9a7a34d41c08f2d9e421eda795c2810f553ca610f82529e4f1c4c3888d769e4b0e8c1d285929e4707a43d04f218e2e1c646bb4e798a2639e278fc7b50746106278ec63b0c7a0e5276ecedd0f693c6e3da83a308353c660d4856104953c5e3cd84771e2b179c2224f13853a0e52788c7a1047a3c02787c19f07293c362b687a29e1712642c94f099db20e6273dc7a11cf616a2783c19f03053c163358f0385ea1eaa780c1e70f41375e3d987891bad3bfe3d585e708c61b9c31985fe9dfb135c3ce4ef59dea2d9a779cef317693bee77a8b689df33bd45b54ef79de62eda77acb631b162d92779cbb11b222eca6f8c21f044e37c2778c7b507f61062777c5710b353a6e2a58e9a9d5b3ab45bd4eed9d5a2df2775cead16fd3ba65c5831317193b9e5e7838117a13b962df85c50b8e1e843db83bf03cd3b8e1ca8397197a3b62770c1cf0f3d3b7e1f984169dbb1e443db83f508353b6e6c783369db30dd41b68d749daf17142f04ed58b721e8a769c1ef0f413b4633f87b506161eb2767cd8907420b1a766c79f0746073a752c7b7085e3a941ba8d749d97105c3da4ec98e5a3b1e20987b49d8b0fd420b4ec389ae1e92760c4c31d7f13146b94ebd8f560a1440082869d770b9c1708d709d7316fc2f04e3d9c7a1d7c6a786d51aed3ade3d2878b1d6b17242f04eb388321ed2758c72d082a1ed26f8c7a30f4216046f84eaf8a3e05443d04ead96ee36345bc4eab89e6150a724c54f1c913aa611382529d4f33540c44ea5885e33442194ea38356075a750c7650f653a7e3438d729d3b1e043db4e9b8a9235da74cc56d0b313a5e07b8e95809e1e6a749c76310621d7a748c56d0b313a3e1d084129d13363c3838e889d1b1edc3be8d2b0f0533366668d749d1700c4232879a9d1317c435b4e8799a60e62691cd231d0b33a46b94e838f4216a42d185711d03348c6b94e7f8d0235ca73ecd730ae212842d34e7b9c8639e628e8d769cef128c2d34e758da21b6c6bb4e7384321e82738c219046e37aa737c19d072939b639f87370f420f3c3db4e6b8c661eb2734c07b039d399e1ae835f1ccb119c29d4e6388fa1eb2730c50d09ea35da72fc081016d397627f84ef1aed396e0a181829cb301e407b4e5787ee1dc43db4e558312394e0b3816d1ae9394633386650cc202dc727c0370f5539366e2807b0b29392e21a87b69c9315440b48d771b2235d2723c1d30f3d391621987b69c871e84289856f0b51390616f87aa9c7f1e7c28184970b2538f63d98765105e1d8a71dc2890f5538e639683b10f3d38de60c8c289b07360c5a14e359b062d02719cd83167d38c66c18b3c986330c45034e2f98622812716cc31140538ae6188a009c5330c44ff4e27986227f26dbcdb7132d36e66dc89829c4b36e44c04e239b7225fa710cdb912f9387e6dc897a9b5f36bc4af4e1d9b5e257270dcdaf12b538666d789589c2f36bc4ab4db59b6a253270acdb5129536c66d8892e9c2736c44964dad9b5a23e2708cdad11ed371e6e388dc9c1f371c46d4c37986e2332706cc37119535f66be88bc9c1735f445d4da99b5222b26e0cdc1113538266e088989af735ec4444e079af6221a6d5cdab10bd38166d5885c9b4b36944264e039b4a212a700cc1b106d37fe3d887449bfb1ea42fd4dfb8f62161a6fcc7af080537de3d783b29beb1e9c1324df38f4e098a6f8c7af038537be3db8375079210d26f6c1d50f3d37ae2f087a49bd300743cd4de7877e1e826f2c7a307ea059c0e082149bc715b42bc8de183da1e826efc4fb0b2537763da83df06a20d1c6edcd7507f2106a6ecc6db0ecd375e39a87609bab093c3d24dd3813e01ec17180bc9ba3145c2928d769b9f066c0c14dcd813200ac0614dcb86e60dec6ba4dc98f3e01ec0e94d839672360c59d4c3193f236044fd4db59b6224cc6da8c309b87028405187a11ae212ac6c48d729b6336b46d88dc29b6b36c46da89009b5b371c6d688de9b6336b46d888e29b8f235c46c8dc580fe1e7424e80850f35370e47e8913122a335c47b4dad9b5a30dc4674dad9b5a35f445f4dad9b5236b44574da99b8236a444e4dc1912a225c6ddc0570f3a11e4029879a9b6f36e46db89849b7325dc6c389789b6f36dc6da8db112e6258c6df8db9122e23fc48088ed11c202a446b4db99b5e36dc6d48dad1afa36c461b89731b7e25d44af8dbd129624c46dc889d115e36ec45f88cf11c536fe4b187ed120d36f64b189390fe224ea6ddcda91b5a35f461b89631262) (ReplayFast.packedGroup 6 0x5b40b38cbf1ae943ce3ce83091ef943c626b87a4a1df024c03980bca1db188c3d650eb8102395e01780b69edb3db472b87a2a1d31b743698d76a1cf3a2c2318f7f0f354396048809f1ae1438e6c4864aa0af355c82b4ff99cf21502736ce6d1ff143866c88344a1bf36441a583cb068943766c08196a1b7152c3828556a1b315b47ad4dab9b5621ca817d02f1419435e8178a0ea1ab40bc50850d394be298a868ca5f14c9433e52f8a60a19b2a1c54550cb950e2a32864ca87151140b68168a9aa18f40b454e50c5a05a2a62815d02b16b940a68148b84a04f409c5d65025a04a2ef2811d02317893fb67f68bea9fdf3fbc5f95021a0423012861d02f142543068178a14a17f297c53350bd94be29a285dca5f14d542e65438a8ea16f2a1c54850b5950e2a4a859d02d153d42c68168aa0a15f40ac5af50ada0562d82855d029170d42a68148b88a14f409c5d750a5a04a2efa851d023178d42868178a16a13f40b4551509da042301a6dccdb91329426e7f68beca1333fbc5fa4db79b6e26ba84bc79f20d6164c24f8d72a12b04ac09c8d74a127328c64a80bc9cdb0f0473687b2a1231ed41fa841a9d5700bc01d8eab0f35423e3d986650ec9423601b80390bfd422e02a8182a1131e8c04f81df210f3e6c10950859c720e8c3af50838f3a0c0c06b80fca1031e7c0e78ecd1c721d7a83fcdc5093202dc016879a9cb7140c27d879b009e396a83ec5030f35346e3db8d1b1a3a1e0283dc3eb0f6541e67d4879aa0ef141c2818e951e0d41d623184690f3641ce03c80b6a0e30f943d9506f8dc241b62b4853aa0d71e7c2cc8cef0b2541a67b390678e6a1eda832cd571aed418e0438d70a0c31b843758394a0bf0e541cb834906a633446ba8fab025a31840eb505d821e02f462a8252a0b7086411087b70f42416639a8780a0af33fc6bb50558eae14ea829c56f1e41414628184fb0a0e1e6c0278184a09f39e42a1504d830e060c0a08e48a0971edc1fa87a29ecb3d942118784a09310843db90371f95411e6778ed4a08b0444821c07b016d41067668c5b1c8d40fe2b6859a9b4b01cc6d2503d897212f46b9503b8a123a2281cc4470f3540de11485d50f4140d63d9836507c940ce3d08d771cf2160c2d450318a0213ec7704e1585160a343dc4db5994e32bc07f4e038f3e166c2c9856f0e523c9a6d2c12d0372075a6dfc13b03ad36be26b84db049535ee31c86371e1d3e1e3ce8f8701fa370606d8d709b7b39e42d44da79b4e243a6dbcdb71b7336e46de8dad1b8e30dc6be8da91b8235ec6d5887310da36bc4b789631c2202b44764dbd9b7a36c46d7896f1b7e243a6decdaf12e238744b78dbd128d369e6d38cd71c2224426d3cda71b5621cc6bd8dc11b5235f461b8dc719ae23ca6d5cdab1b4a380441a88331c0621143e288469b5f36bc6da8e131242247c70a89390fde24ea817ca091f72282a816d02d0f4640bc3d28a9704422a52816d02d0f6e2a5c2e98a94a05f2a5c7c58a94a05b2a5c7c48a94a0572d646c48b5aa0531ed4814879d17020c345c1502997063b445c050279752363c5d5502597763f5c5dc50239782364c5e15021a0421e8c3da8c031cae3002810cc031eda30027f6cfed0f693fbe5f78bf11fde3fe67b287b69fdf3fbc7fc87b2a03f1b9c7d6501d8366074280dced91c95406602a8186a02f38e4209501588c6140c29d4fab872a06241cb8cbf025a3eaa809ce6d0e6a3912808cacb0bd22b32807cadd15be17dc2fa87baa013025404c87b89e333c64804500d89f614ea805c7351d4140262b087a4a00f169c3d050058f46130c2bb8ed4a007118c3cd5001849a1e927ffc0790f353fc63d185bf1fe13ff66c68d729ff715cc0df87a09ff32fbc1e08bf09fef04bc0a08ed89feb166c3cf4ff39822304a7f8c56d1da93fbe5f78e6d17e13fb65f38e3917d13fae3db8f3f1f9a1e942ea824c9fd315b47cb4fe7842a1e8a7f2cc4d1ae13f4e03d8fd29fc709dc3dc4e978b2e16646e2881b1d2d3f863cf81cf1bda0ebc0d78d709fbf067409881889fbb067c0c44fcd9f9a1eda662c397198a0e527edc9990a3e266a7ecc51b0f753ea67d481889faf0d7c1b187b30dd21eaa7eac7ad0c4e209c3124fd3806e02da7e8c4450f353f3e10f821904421edc3d08fcd8e6a3f1a7e5c7b71eca3f1a7e4cd7b1b813f1e3c187b69f8b2b2c2f98acc9f872b7456f826f04f61ee27e0c5e70f353efe0d58dec9f6b3ed47d94fbd8f6a0c1420b4fbb8f0a1eda7dcc1a10ad61e927dbc1a5030d3ed63d688190c553ece31387ac9f63087c1108faf8efe1eda7c3c79d00ee034407e4f8b9f163e1a7d6c4fd08c614ea7d5ccc51ae93ea63e681869f4f1bac37083989f4b17142e487a303561e82785c5031e153e8e027812f03053e862f0811704a53e7e71c83df1d253dbe7b7809f01713e763cf80731c8d399e1ad8e670f553e6e06780d71ae13e663d986651cda1d927cbc7a10b7e16a27cac7a30422313410a4f93829a052c6ba4f91882e1ed27b7cf57016e1f847b74f8f835606fc2cd4f8d8c1618543dd4f8b846e171c3d14f89845e08f43d28f878b961e827c2c05501ed3e0e3db85b30a9616bc7c0c7830e6235da7bfc09100e203027bec79d01f21f9407d4f7b805a01c405d4f659eca1d0c3d04f798f4206fc0f64f77851e1eb26efcddf0f3d))) (q (q (ReplayFast.packedGroup 6 0x408c71090a31b4f369c84d4dab9b5636a2708cdab1c2136b66d58daca30336ac8c050c39b56430a860cdab2181382e6d58e0aa18f36ac8634ef59b563bd2776cdab1dd93bae6d58eeaa05336ac8144ef79b563bda812cdab204942966d590a4a04736ac8114e219b563882851cdab2145426e6d5909a9f9336ac7e44fef9b563fba6d3cdab1b4d466638d85fca32f091c2075195848e0ee28c9c31f01c146461c58146a31f0e2c134518d87a20ed28c5c3d1007d46262058408a30f102c06f51858ee616228c1c407080936c620381c49b5b36b46d851819b5a24a2708ce1123013f267e489249fdf3fbc4924da99b5224928c0cda91255369e6d48da6a13b42746064d7d9afa30326d0cbd71b4145fe5ea8da09c1b2f5c7064e0197aa3832853d0a7179930de61b8bcca15b42b47004e0f9c1e38028bed0ad172945ee7078b949b072c8c6c14dc79646371a8bccb211b8d45de57a8b0aa2eb2bcc58550b595ea2c326cacd9515b542868508adaa17742ec85a50b3a17642ca77dcefb216545ce5148a409fdb28a45214c3193be30c2855c9df215536de6db89c69c3b36dc4e24e139c2638726d8cdb11fd93f267e4890a9b5336a44854fef9b523fba8b8cc0f182538164228e04a2df211c7025099908a4262704c8472131409e8138bcaa15f42bc7044e01a15e2e5a703d0af172140ae8158b8e9c1340ac5c94da99b5223ca6d6cda91b593f266d48fc8a13b2ffc84e4d7d97fa4272810cbfb204136865ef8da09c1b2f746d04da397b6368a853cba3214d30de5d090a6a15b2d448564e0f969e42b26c1cb371b05371e59a8d829c6b2ccc71a4e27966238d2719cb2f1c65435e5968e329c632cac71850d5965238c2861d0c315f943068608ae4a18743045704e0b9c162b4a860ce0b159d365655d8d94a1432ae46ca4d9f956e367a864cab51b3d36765598d9ca05b2ac46ce4d9b955e366a6cccaad1b35431e8638d989b2f2aa46cc4e0b9c16365a863ce0b155542d654290b4a1672a0c85a50b7950242da858ca7f216d42e653e90b8a13f29ec85c50cb94f2432a866ca7721953bd677a90cca18b29cc8664e0b9c16431277ace0b14e942ee52e90ba9df7296c85d50bd94b242f277cca57217942fe52a90be9d5b294c85f50d194a24342869ca4f21a13bb677690d2a19f292c8694e0b9c16433a776ca4d1c17382c5174eeb9466382e7058a1ca053382c5104c3193ea30c2855c9f7186138be4f98e2ea15327c47174e2d93de38b2779c9ed1c5938ae4f58e2a9c5327a47154ef79dee38a2817c9e51c51382e705902e9def279c705ce0b139940964e88e0b9c1626ca852c9b71c17382c4ce50239342382e705898a9c43382c4c74e2592da3892711c96b1c45428e8518e209c3f259c7104e0b9c16387a851ce0b12d138764a48e1c9fdb251c70e4e1b928a386a70cc9431c35426e84d8e189c2f24fc70c4e0b9c16385a84dc9411c17382c4914da79c16249a6d6cdad1b4d38467088da69c17382c4844fef921a382e70588f09f93382c47a4dab9b563f2271bcc171c6d38164198e04a13320d47024da19b4242626d1cda31fdd36866d0909a9b47368c7f650a7a14e428a813d0272045429e85390a4a04f409c81250a7a14e3bda813d0271de5429e5d390a6a04f2e9481350ada15a42a2857d0af215540ae8159028a15b42b477550afa15e3bb2815d02b1d5942b68568b74a15f42bc5b9502ba0562dc2856d0ad1df142be8578efaa05740ac77a50ad96ae42b2857cb55215d40ae5a9902a9b2f2a9c6cb50b5a16a427a85bd0b7216142e685c90b2a197432c86350cda19a40b2862d0c514e24322867ca49219d30c661890a09c5f38bc8604e2d9c5a430a715ce2b21a938a671490d6a05f40bc4f18e269c3f259470f4e17927a385a6d4cda91b8d382e7058e0e9b5336a461b4e0b9c1638326d4cda91af9382e70588ab1c1221c47034e059c0a3804424516d85da45ae33187aaa2d338e43da5167982a305c71b4e979d2e1e7a7d0cfa1223542260ed90889f0715247c14eab806e3aaa71ece3d0f65439e23390e6a2cb104c3da507789f641da83fc49520fd416e10f905aa0eb119c83a4f3d9e7a1ed27cfcfd71f3d3c2e785879e9ea73e2c7a9516384961e928b0ceb90f493d9626e87a49d233a443cf4db59b6a1e727b5cf6b1ec93d467a887b2a2bf17843d2515d9b0a01b28adcd79004d456610b87a2a2af08443d1515583ca1e828a9c42f0f6d45462de87a29b0336042ad514f8b6a1e8a8a6c5b70f45452e14187aaa2930f943d951478efa1eda8a2c77b0f6d450e00d879aa283168c3d0513f8ec21eca89ec5bb0f4544ee2ca879ea27316ac3d051378b521e8289ac5a50f4144ce2cc879ea263165c3cf512f8c521eb2896cd8d0cf5370e0498dc29aff35fc085512b9b160b72894c4310f6d449e10787a2a24b10dc3db51238c561eb2890c6050f55447e6c786b6a23b07443cf4dff9cda37fa88dc2510f4944661f487b2a22f0fb43d94e939d261eca88ac7630f65444e12587a4a223093c3d2510f88361ed2886c44b0f35442e224879aa21303ec3ce51078b261e7a882c0fd0f39440e14887aca20300643cd50ff8c061eaa87ec6010f5543ee2ff87aaa0af35a482b4e4982e2392287cc1b10b021e8267fc7a319fe34042dd50f78276060a87ac1870306) (ReplayFast.packedGroup 6 0x4b8639d913e9f071edc3d1914d1daa3a6c38c8f82a06b0bc481a52a386b24a8a695cd2b0eea1ddc74152df827a4b760968ed8a51b4a342a052db8be2447a90fc7a30376487a96cc74d226d4b5e14e8394a5ab3804969cbd1179e31c66388dcaa5a305b47f352cf82ee2782966cadf0ffe2b72965cacb04c22b32964c4f11fe94b1e49084bf123d4b165118a34a4bf266c92f8998a587272c72489c8a5833f5c3709070a57f2e2c5c692bd86360c546b852bb91da028447752b98056026c05c52b79622201458752b59d1614fa81dc6d720754ace3db8d771e4e1d047e352b1a13210f470252af8eea1a72956c79f026e3b82955c7ad08f6499288cd1190e223f2a954cacb0bd62b32953cf3721c64a926f9c7ad0f3617cc6f952a59cfe3cdc34e52a3869e35d2950c79f02623b82939c03724e535566aa8faea39b47343d14d559aaa3a7294fc6cd0dae35da94ec99b1ba2266294dce7f1f5d4a6611387a0a52f2b7c13a8adca52b1e940d49112a5271e940cf9112a52343ac3d5528f9ff239e4946c81d0a854a2e67f8d76a51343345a58d9921ae2b5458d8ae715fd370e2518dc2a50f426421f8e04a50b334c6ba52839e661fbc081528181aa3d8293fd231073549f62a1853b0dae39e293dcf9b224d49e602580d31ec149de17887aaa4eb118c74587ab24e70bc405b506599fe41927cec07b1ba643946b880bd07c23e72938c50509e235da913c571244d321e0498d70985f026c6178d71190e3af2914c035245149be745802f20fa14ea930c66124c149b687280c0a4d7439405e526991da128c4774c8999123e6a92eca3524b9499e75d87aaa4cb1eb43199238a4c743dc3cd4f9d835e3e72930c6e71bad43de02790f6a4bf37446c98eaea4bb434c8668d98a4b73c1432f80bd1ae6363487252598f4a069c88d52578a161e6a92acd8b1ae5494e39d8f669e270d847895251806e3aec05b524f97161a2c5c6524d9d763f4a925c0a31ae14926368913ea48f48bc74d91bb0f55491673f8e9ca4871b9c3d55037a06e1eda7fec4ab1ffa35c291dc529247549067828f58a2b7054c8ad523f9cf2488a91ec491093635ca72fd2230a7a1e6c7458e5e9d031ce46bb5237a46e35ca696cd2d1d0148ee2938d76a473179c87652379cfe1ccc74e4f778f5a440c7bb8255246d40f632d865f207948de04c80951c2a439291ac7b70f661ccc68d8ea0a46701e483e9106a4630ddc1b78d74a45f02f43e880c0a45b027c17080bca457130425d8d72a45300ac3dc5227892644ea912ce4d00f241f2911c541102e14f2910c7a30366487e0b38fe699eb450467a91369bf71e8c3cf81b71bf5487656582571599486e4e5816f139133a63cf856f09e244ca677ccef19d13f6628c8fd899d333a480352199fae466c8304f978f421e8c8d4856d20ae3e5a7bcc2031bc1378e6f18f790f45485e3ce8f9b2209485676c8dcb1e7d484e0d38252a42315442a78d76a41f067c129520d8a0e04fc3cf520b9a863d62904c79f00f64202903c72b0cfa17bc8715205833a0d841ce52038f6e3e248a94f539eb63d4c7c487b6a40333247b58c711ae947fe6208ca31ae147f650c8ffb143547ee5e88dcb179d47e65888b0f23d618343dd504b8b86173c82551f79336053c4cc51f58f3636ec02a8fd10be61eb28f9c3ab04b23b6a7f1c26d1fc532363d5914b1e5609c464651e782d6479a73fc6851cfd3dd605380a51ae13abe7578f7498e3361c790518d825a46346648d74a3931b9c8e49060a31b04b46668de099973cac8a58c8b199637dc8c683889997332c6388386a3e31ecc39486db1eb147be3d986d1227e35642a051ed9242036448f51eb9622186458751e995be09e456e4ccf9eaa333c7694c5798ae3dd2740ccf11d01479e0258184a3cb3e4c78050398f3640e440c910ca3c71cd480351e19cf214f28efcc5f199947762f390faa3b706b46f651158da215046ac9114a3b346c46f551d78e521b642f2911ea37746ec3d951d5868e0d446ba4e658dc639928e9c7011aed47465e88f21179d473e8748e64a39736ec02a804f23953c5678a879aa39b35dc2ba85492279353e7ac8d4f1d41472e7e885e70f59471e39487b70f461634098913d031215442a78d771e4e471a8e4c29f0f55471e3988fc69e2b118478a51c597a21c545e751c38e521b5474451c184ba3b6a8dfc41f084e3d528decf271f5d46ee39886cf227d46a63d18f6d236246a28dcccd1073132166428d70a36f2c443098b0ea2fb2bc4576917922f946d63988f66a2fb2c1c5818b1d1632389c86b8b4d169645f47038b9d186d46ce1e28f4ca36316fc2e4904aa35f0fc41fc91ad8f6e17143d14c8d991a35c28d5c5cd0b82412a8d4c56d2279469e1fa87b71e4e3f1a8d2c7a1227245042b687352095468e03a808b1ae146861e2907aa33f44bc6b090eca33b0bcc33387b2a3373c746d4c2a30f55430e8618b16a1372bec58b50a395f62c4a6cbcad115c5382e7058ae89b372b4457450c5a18a366a77acef51b2d433e8628d96a1a328c48684eeb9dd6433a710ca31219d3bde77b8a1ea05f40bc50f50a5936a273a812c9b513a940a64c6899e9c3f26344d24da79b4e387a70bce171c3d430e86190c1a182382e70590c7a18e3bd677a8eed9dda3bae77590291def3bdc812902321493a5e74b879ca047)) (q (ReplayFast.packedGroup 6 0x38e46a78ea10f6642141d6920b04a640dc7538f130f6e3aa410f87a10f4647cc97c4f139fae0e6481b873518e21e847e787a31d3644f40d88ded239a1c143d68f1324853a9e0989184a4131ecc03d8e50a5ef094c81b87b5230a01ec94090f702621eb43cd818925ee20ac383920924e60e8c7668f1b0f56075c7638f6d1d4e07d42f387f918c20c0c183913d25461e8c72492111db61b2c6fa82671b62460c6fc84211be2445c6248e51211a0302904c07b0f6639443d986e102620624129903700f63d64842913f24121cac2c681d7221e3cf40f88f6d0d3a1e8c89e8ed5238e34b49088ea91ab2469297bc7b5230a04c40c1804d03124a04129911300f64bdc93983a306ba1eac0eb839507323a1c0f8863d18de0e8c78d8ec71e7a3db42138303054a37e48c4d189054d4bde129807b0f664bdc3d08e5124164a847b68d5f221e38e41d690851d42353c7eb87351aee0e643db92f39b0e3b62950c7a10262062481b92a1043e1e8c8f9913d1c920eb41aa910f084e0e62950c7a10f6604c43db8f3f0e6a3a8471c92a103ae443c0f88f96a5ef1ecc87b879b25021eb403d8e5124164bdc7b692f325d94bde12982191d521edc03d81310312319c3d98e51044a43dc3cd903725ee1e8c3d98131030601340c4807b1c720eb47cf8ea11c920e541cc8e871cda1cd489e8c6f1f2606c46fd8f22a3e743e42b68dec9bbb4be43d14d1b8f66424c1718f4ca5f33a6c89e4d4585c635c27c0cf05016d4b067b388291d4139ce63787b899fb04ac8ed50318aa60154941914ca50304c48455185a22601ec8c287b3250215843da83a3206240f6384903ca06340c43da87b304a640dc8878ec71eda0c2418183070f5a1c2c3828cfd1fae0e648389117084e0bc472e87b70f563c8494685131ce633fa67ec5410a7639e4745926d0f414a068c287b3222601ec3da83a321ee1e6c93a92810ad233f429d92778dc649dc9604e5d9eda412267ed20d1cb63b82940d113230a1ed43d9807b21ee1e6c93a928119fa35042ed853a99fb01ec8c287b30f6a4a04889825321ee1e6c93a903707463c6c7b68cfd1fae0e648389117084e0bc47e585db0f6e1eac6ae8e5d0a8639cc8324cfd8f6649d42ed853aa50341dc9068ecc9cbb35747908e7909e64a328c2d11300f61ed48c28f1925d61b8438487030f5a0c2476383a31c7242147b38f05016e397c7458d591cba41ba975cf1900f6094c81b92eb1a821b9c3688fa720c21eac6368c6f245e0a8414e8daf0f5a1c1473a8d8725021e8473c8eab016e3c141788cfd0e6a1edc2138ed9075a443a67ec7a11d42390c89b8e390b0a391a940cc55206e01ec10c92f301321e8c7b687b91d3645340259280a5d73c6403d92eb1a8e1c2c29d87ad1d160c2405b8ec71e0a4212975c2531e3201ec97587a119fa421481885411cf21c1481ecec71a870c243d64cfd9e323c1472f8e790e0a33f43d6830924794bae78c807b230e3c1484290310a763a2c06092ef1d8d461e05e80b703b23a2c8c3853aa30b444c03d90f70f36461437092eb1a86351c81e906ea5d701ec3da91852226094c97586e10ad243dc3cd8f81247e1e82975d0371aba358c6af87011f9e4baa7c0c7b5230a1b8487b879b1d523e028c2c7b521ee1e6c889920f206e461469c8d8f1a82350c6a38d450f424be43db8d1b0e6a1e8c7b383a31e3645947b681f506123f3c7ee87ad025a377479d52f9a41e43dc3cd92f9210a3d648878ec7084e0c241cc87ad06b63bfa97cc07b1e0a02dc74585db0a7548f67c88427072e0e6433088010f55346e3d0807b0f6e1cd47b3876907463c6c7828ec71eda02f41818e9d1a36197c3408d731b8615fc8034d459a8a351c6a090f70f3601ec97b83af210a3c1405e92f321ca10446c68caf020644146dd923ca30b1ed4907903700f64614754821f0f421e8c97c86e71f4e1eac213837506da48bc8f98d631abe443c89e83ad0ada43e476c812d1bd947ce37387ab1fae1e8473c8e751b0e15f46ba9139075a04f40518093083a47cc1818d70a5f31ed49079185043e1e8c75487a1206e01ec97c8d631abe44f42b690f9230e391c1d18e39210a3d9c78285a1256a02da97cd1130f6a43dc3cd91851d521e842ed923ea07b3a2c93a9241016d4616907903700f61edc8c286e71f4e41843d58c6d18de48bc1508c551bf61e8439a8cfd1cf239d48a09137013a15f43dc87a3009605ac0c34dfb81321ee4025818718764bbc08151858f6e483c81b90f70f3601ec7c087a10e6a33f48c28e8b24ea02dc782913e99fb35746af8feaa30b1e8403d870d1cf21c3c89b8cf50a7e461467e9077230e43e46fd4f81a41e40dc03d82190f464bdc1d790851e0a02f47c092f321ca358c6af8411195e453481e9104a5ef3b1c1848303060e1eb497ad0e525d93e0610c87b7206e01ec05e92f125e63db467f90651f014bce8878f91075e0c0c87252f1817a02dc0ec8e8b230e14fa975d14d0f5a0c249755187a0ee48346f650379f1240da905cd412415385673c857d226d440e23190fa9eef314c7828661017a02dc3d58c47185600d491482991eee440c11f8e150486461c06e523d8f363c1432d80b7247a3a2c7e852ef86060c1c87252eda45e02f43338efea5d7015494152e983f24412973cfd70a754b9614d92289f0b0c247c252e38f66) (ReplayFast.packedGroup 6 0xbc7b7517d8f6e1ed41f8910ea3371e7c09d919aa5332f2494c917ca15f4a648575031a0624aa486050c7a0624aa48634eeda0624aa47765023a0624aa48114e1d9c3a30c2855ce1d215536ae9548daa9c234aa47084fc9a5523f227f7d2a91fdd387e8188e1e9b4f4aa46d34dad9b5a38928c0d2a92301430e81892a92185383e94c8e0e9c1740c49548e0aa15b4a6485650a79792429a814d031205130de5e48c36a04f2f24813517ba53245ea703d2991c0d40ae94c902a9dd740c49548eea9deb4aa48188ef49def4aa48188ef6a62340c44c8530fa062264a6dccdb91359466e8cd879ea61b198477f530b993a32ac79853098a0641ba983cf890f6e17242e287a11ce21e8a982c35b20e14c0e73f8d730ede3a7273bce770f414c063d087351c85440e3d585e7220530d60c18189186a319c3dc51879d1600b429e50f7a1ee1ed2978c05106123cca6a1cdbb08f6350c7994d138c2218243dd4f7798aa48a2666c7b70e6a451a669ccd3199935063cb87a5033e35046d7879c9bf73b6481e4feb8e16447a845d03d23823b627c1d2ab0f353c4e1ba834b0731482612f85e90f55484e5888617161d41961f88d7499ef34a48974d278f4a044488951c186a647026a0c7970f4a067c08891129a8f04a409a8d749c27178c8714db3a1aa38c4851d2b7214536de1ae83949cd70c2473550f9836e43e43d14e1d9b7238744d88db713321fd44cd4dada55236b449d89391b66384a95bcb25256e2c9a94ccb6d25321eac8ce8b6ea5332db43318b6e9b7336e4818c987241a2622954c86f25521eac234886ca55321bc01d886c9b6f26ac6db4e13a302384a90ed21d25521eaa97bd0370f664bdc68e92eb0f6a0c3438487ad0e3e4bf47e7807b20614bae97b8d5925d54a562b09294a5d7483c9759299034e13748895299a5d61ecc97b87b5061a405c3328ea11f223db494c90371a9e351c6a08fd71a3a3c6469387b70e6a1e8410c8cf701121e6c34784fd08be3ebc2a18d5d20c933de7b68cf69a4f109c0cf839899ef40dc10c87a31d3633dc8a68d27099e35cc33e8f850f594a6681b87b30e7a4a6491a4d4d8f461edc6a68fc6a5d7351c6a08fd71a3a4bdc03d87b5061a405c7638f9107460eb41d78f6d0f664bac0d3921324120e6481b8ea11a9e33442138e6d0f6e1cd47898c710f42071c7e78f931f063c8c267809f1f0d4bae0cf87b525ee0c3476383a30f664bac68e524785e23d326a3d2f71a8e35643d987b5061a405c3328f589a8f4bdc6a392470f69351e0cf92f70f6a0c3480b87b31a3a4bac9048f589a3b067c68e4d598f6a491e18690f787463b1a68ecd1d09ba444a961d21b25861e8a68ecd1d25ee43dc3da830d1d8e0e8c3d986e107461ecc9239084a1ef067c68e87b525ee0c3476383a30f661b8403d90f722261e6c2b490851ab23c1405b8e8b20de351c8454d1d833e347426e91129a3b067c97b807b04a61ed41868ec71f220e8c1d68f6d0f6634747eb8d41072a0e646378c6d084e1edc6388feb0f42089437387ab245e0a846fd4d1da5ee067c03d87b5061a3b1c1d187b31f22094c81b8d1d0f5a01540c392830206319c0fa8c3b210a48f47bb4d1da5ee067c03d87b5061a3b1c1d187b321ee347472890849a3b01ec0cf92f70c42187c3da830d241e0e8c71c83af0f6642147b38d1d1e0a344c91e80bd016e1edc74587350f42439497891871b1a14ac6768d72a5ff200c88b52fd8f6a3db41848f909eeb23b47ba88eea5ef067c97b52fb8f6a3db488752b58e164a827cfc7052543460c3d651c79596097c5665087a10e1e8a619cf331866441293fc29b24fd37c61789148a3071ed41848ec69b6340dc2138fcc9bab40dc6ea4df59f36455a951c3e11eb14be605b80c1192e47ce6248d709ab30e8c3d98e39210a3d9c7828d591cbd406e80d87b6a55f178c87d519b81123b827cbcc471ea9476e09691da9ba337442a04e3d860e35c27cec61d0c36442a676d10b19da3f4284acc6122394a166629285072d3eae1cb836d1f5541263da83a31e79374e1ad829f072946163da8ec7221e0c2421387ad1dfe40f61cb880107314bde97b84dd2225422e90684f3211635dc38087ac9d4f2484261891e9a9b3a746a68e7f1d3633de8a68cf7227949163db8cf524894bde3da92f71d4e0e8c81e87b51d4e0e8c97b8253206e461403d835d0732374c88b8cc908561edc763910f06123db466890490f5a42546ae87190e163e726e9c7b51d4e46141ae839907464bdc129903700f63b1c887830906060c1c7b6842719a21eb43db870b0e0a374c3d08feb0e3231c409c8f9d9dc2075c0f991cc9ba740dc03d82191ba63e746b891cd035e364484a81d69d4f4bdc12990370f6a461403d87b31d4e1c2438187ad06123b1c7c88e39075e3db49238f35210a38f43d5871d1fa60b847e787a31b5e15247c3914ca48f1ecc03d8e509d4f1ecc97b82530f6a4614889807b2412482c7538ec7221e0c2418183070f5a1c149238ea9084e0fc43d083991fae0d541a5913f1aea1cec6c38d76a48f3db43d98253206e1edc0988ee103ae1fe40f9913d239a491c3988f971f8d491e10c90e5248e1e8a753d1850f6a482490587b31c720eb48428ea11a9e3f5c1ca83991d4e3db46af8f911aee0c146c38ed923364abc3db4ea7a30a1ed403d92f72412)))) (q (q (ReplayFast.packedGroup 6 0xba417184d70f3a356418484d710461eac3198d7100e64dd49c293870dc614ec8818e8b0f364be46df5385a6ea3c649c253879ae201cc9469387260e46c48d787a121ca06bc76981d7027a315a9c3c79d1ae201cc6f59387243a36ec77e905fa4ca1e6a9c2c4d70f3a4dd42eb9385270e1e6c93a91caa0c74dd43d9914920f6418c7eb853b1f720d6c88987ab09ae175c3ce830700f6472c8499386988313749ba9292a0c73a2c9a29063188202da89cc53b1b6b3ee42b49112a0c73a2c9a280b71946418a926d37d26fd4e1e7b0879d268e35c40688ed4989b1ed4098939309ba135c626879d1b764dd403d8303060e3f0497c81d6a7271e9408c934a989b1ed43d984dd09ae1e749ba807b06060c1c7b081d7189a35c4758d09305c641ea8c2d169230a1e9426b8eb10f5a4e4c8874eb1a3061e727e0c0371f821eaa9c9d169230a1e9426e84d70f3a01ec3da882326ea16442c793931d8e3ac4098830703ae4e1c9268fb90ac214dc3d591cb03054e4e8b491850f4a137426b879d00f61ed426f84d510464dd4394858f0b1a3e147638eb126ee0c1c9c385d71f7215842b49393270a1e6c97690e50f4236d489c93211f6a39ac3d582a320bd4e167dc9384a70f1e946f591b10f42439497680c124861e6a9c9c7b5230a1e9441184d70f3a45a4763830709ba4dd403d8eb10e52163c2c685d71f7215849c990e525da4e1a9c9cf6d0f4236d489c8e791ac6357489e939187ea3f3289cd1390a7e3a2c64b8c8701814e3e39d8e7aa71b1edc3d091e30e6a34b474e538b9ade3f529c4d3890f4146b61f983fb23593f06745802d1f823f429c4c4ab200d4e1e3cd93859dfa04ec0c153839aca3a72796cd7121ca028c8f14eb18f3a1ed41819105195e3ac2846c02d2119493603d922f18924932846cfc1211931163d090e5269248bc6228f549a8711d46a14da18cc23c143d58037017146960d39112a30b461408c819f222536962698f329b6b1d242989136a30b461403d84d70f3946163da84dd0bb2176c2ef811909ae1e747c287ad09aa137c8c28d1d0e1248728c2c79d0f6a3e148c280b71e0a325c06091690f3a1ed47c287ad0e521634764910f194e4ddc1838db521ca35c402787a11b4a3124049879b03ae46948f18eff027a4c843db8da11f6946168b4858f24861e6c3d685911d1640e40cf91850f56198477f5185a5f6094c921879b1d161ca401b926f20de150c82a87491f4e340c8c28f2d1f8d4e0604991e29b6b1e747998f611b6a0c1c623537f8182325c6235243805e490c9bec02d26f73a2c29d5065a2a644a41e590649b4318dc0cf8ed92079409e8138da09c1b409c7064db99b72270a987cdb9138136b66d6930ea6f323b447792bb1b861e829bbc30d0f694dd608a879d09b204643d2525b8cb6496a981d3030f6d30be0478c2ea31b330c8c64d439a861e72900ccd12401495e03d92569cd339a43cf4cfd99fa1e7a978d2f10f39476e8ed879ea4df00dc937527588be49d281ad0350f6547d602791f4a40f197c90350df86ea437a954d1692551496692c87a4a38714448e15287a50e1e6a6fdc19f1bf54dce7fd8fe6a6e31e8c10f83f51fcd4dbe0fa910ea6db35047ac536b998e35d29b4c63326d21eaa8e9c70723a54da61ad8d7aa6cf18cc9524cdb99b6337c81c536595be17e456e535795fe2c049ab8af8a5132fdc6048d7c99f73fdc1cc53118b8a4d7a711d1811c32388c98887a1148e4aec7568dab213e385c8168e1f19f62b5c4e98aeb1c522c0c5118b1f146a389c869928926613c5e3cd849908c63c5a74fc6831d3d404696590110f594d8e3d986e71eb14d8626e87a4a6bf1edc7c48e44a6bb286487c8a1a9d0b1edc76c839920363ee47424c97816e325c0604e859f1237aa8f2d1e50f4134966928e852271495e3cf8dc500f2495c883535b9cda0f6c75053598bce33b29abcaf7259a365a9aac37f0f713e5e6268f96a08f33ac8234dc181a237029a9ce3526622d2c9a8d0d71c664adc58a534f8fee155a680cd011aed478e8f187a0a69b326471d5325a64a1eca623cc471ae1491e92387b2a60b1ecc178930499f726e44dd89b123ee40a26a5cd4b19f635da692d1371a4a44e29a5c19b22254d268728ebb01713bc63da83031de14d1e3ce8f331ec20c1c7cd53459d1602e264ad149192a445a9a1cea51956406a774c29d06b60e6a856d179163a389c5a68b1921ae2d2c8568b1521aa2d2485790a7173a2e7c5cc8ee920554d066d1933f973638268138bd2a2df1e6c8b7800d1c114cf6476809311dd4cee7119310a32b46540a45339a1d23404946524786b6491a99bc9cb0a9a2722998cb4d215a381c99853358cb6197c6b9521d82224baa965d2cb243a1e6a999d0ad215e4cc65ce8c36a477266c91d8998a0e700b4839532f8f3e142c84b53298f3e4ca46bb532d9e5e4732995ce7f0f6d49661139258a3fb286450d91fd0af21e8a994ce61264f15d48994db7834e36da89ac7a12272209489a532586ba4522991cb9d1c1a2e6c81353218a32146c7c68e78a63f2f647738e00a63b183c896531b8f4215b489c53199d5e266298bc21904a54c560c08394a397013c3cd850323954c4e3db85c90f4138962df85c50f420efc3db4cd398ba334a67bccf70d3930c601780bea18300bc87280c2a5533f5c1ef8f589edf) (q (ReplayFast.packedGroup 6 0x47a49cf52c5990a1e7c8fe8a2b13a638b45128a391d5a427c8168ad725322b546cc90cd214a434c71592c49f8b3f148e3879a9d0346dc9098e811ae54eae4eb89d9139626e42a8929d134535b6605924f204240ac9a04d439fae1b8496b536d8f6619849b65395a2d2443a9b8d31f1af94e8e81b85bf20013f4e6b58d671f8d3c5e3cd85031e2d44d62b79134a0272e2c74f8b8ca63713143d14dc3a436274a877caf1160e2c2457b92cd15d54cfe703902b173a4cfa834c3bd1c893fae096813d1aea3b641a38398990b2d1c6d48b449e973d2c6424e859cda1cd47a64f878c661eaa91ecda91b6d47963d090e523c93afe7dc856522254ab63cf80812559490657390d7160a2c62628cfd70eb245226f7c79d00f23cca781c6631e0547fe05b91ff017146e68dc8f90a4a70f540f080bc9e1b089410e8f0ca1d74dd4875538f8f4234ec9c7508987f63e42875d0eb260d319e1fc8f90a60f1e940cf91129e5b19843d54f81a6ea12c47458f809acb35a46b2913ca1d70e8c3d9879721d54e7e0b48d749c7302ec01787aa98bb334c62e536b8f6e32ec1f8901a98bb0e6462e936aa2871e846f08f931d5e15026f4cde90f92450a875c4d7074643ac71c93630f561ecc7ac93751d4239b4954939f0f423cb40e481cb075e07341d6879d260e37847aa920f18ce3ee46f5908906064392844cf33220a05d46238fe70b8a3912633c6e10f3a319c6f5908921ca1714181925298cf4ea4669903ca60f1e7462b93072752158463381830096013426e922f20120a6c83053078f3a1b849838deb04463c3c150829b09ba48bc8729009060630ca929d105188e3912782c29b0f7143ae87583a30f66073478293750cca02f2875d39f07460ebc0e68e390f6619943d087b326ea439478290eb0f46135c84150eb8cc2496c3d5857721d61e6c28184930b3936fe25a8dbea5834b043d9539fa73e1eac1d187b31c7219849b1539fa73e135c3ce539fa73e3cb40e483af075a494c2eb85c90b7e4c1c3d18f471f3637bc72952539c720e8c3d9925326ea135c0e68c5109ba1b849208ebea4a71ecc368925298a34dd471c83a3039a0ebc9cf84dd09aa137c91787b303960eb4628919d0cb6197c72886990d2e43ac05b879b0a0648f47c287ad1f0e3a1436d85f11fd641a2742c7ad233a43ac3cd87b31d0a1d3c8778531264237ac9758fb49f0f363463d8303210635cc7c3857122a143be872914121de492a742c7ad0a063a2c3d98f6724de14fc39a8fb91cf2168499087b71f6a357c81e913d06ea394a834c7ad0a063a2c3d986db0be23d9c937853f0e6a3ee42d087b7030616746dd8493207a44bc6b98ed91a5e059c89e523d8f6605bc3d192110db63d9c93787351f7248f43db4c51a6ea38e41d181cd075e4e7c26e84d509be3cb43d983ad1eb24aa4750939923e239b462887a30f6e41a40b38e8498a31cf4736922f0ada48446288ed106060c248728dc303ee059c80d4dc38f5a15b489e91511a66370c98d85310a5a39e49908deb0b3a357c6758d731af6345c8914c518f6e39b49179105186608246288c4722a2404c8928f8718ce0df49148c96a73f4dd479683a30392072c0e68e39273e135c3ce84dd0f663f4c7828d4f27321edc3d98fd31e0a4ea48f893a31bd64bac7ee907726e24e5474d8c570aae36ec0c54fd3a1d602dc7e9879b1d16140c9d493a31bd649bc2a192eb1fba1b4436d8e791a86155c74d90571ada4dc479f53a99f7215840c4539fa6ea0e8c71c84dd273d4e9e3708f66a74b1c2468e53a38b7e4c1c7f3539f8f6607349cf8ebe988f32b464e8c46a0d3059c6fd4f2da6ea3cb291ec5690ac240f40c493a182d23b62796c41107460ebc0e68e391e5a315c9d0923d0f5640f4213906909ba48bc8728caf09ae4412834c7b71eda1ecc3d091b10e6a3cfc9808f670e2e39d291ec3a30f6638e49b186690cc64e841d18f2d18ae10441d781cd1c7202f491e87a121ca32bc26b9104a47b1ecc91e92a927320e6421387b6a47b1ecc414923d20d14e861d187b31c724e843d586611e694e861d187b3039a4e8426e8ebea7430e8c71c939f8f663c143708f589d7f02dc87580371d164c243cd4f2d89ba10441d181c903960ebc0e68e391e594e7674d91a89e5b1ecc79691b1273a353c9cc91f10f6e0fd43d191a91d3648440c48fdd1f7237aa9ced1b11eda1ecc9ce83f50f463fc426b865f0cb644148028ebea73b1ecc3db87350d263a72796c7a11e5a439465784d722093cb605e8f551e0a4d6a7f1cfe321c14e0687293811e593dde9178f77016d4e6e0768184a7331ecc39a878b1d414e5e910901aa72b4dd49074efd89f6490a979cfd71cea4bcc1cd4c5784923ee49838deaa6ab0df49aa4dbf9e0a02f2894c5611bd53e0e01680371f061eaa6d4c63d1b51326e76c901b193644a29c3d34b0f494dde1f987b698ff31fc63c8e8b26fd3c9679287b49da33b449bb879ca24343fc40e9120a70b04448895063883e0e62620d15919aa3d1a626caf9259a2bda926c6e30f5546168c287ad22d249348c1879ca49b493426b87a4990349dc7fc524d89ae4dd40cf9112a6fb40dc8884ca999524df49268c81016d3f0623d8fc0a30b46142c8858f22d23b1c6269375252645a42c6858f0b2246143da87b325f63b1c8878ca71882418c17887ab0cc6) (ReplayFast.packedGroup 6 0x4eec8c08e19273e268c4df89d71de64f1c51c8ead213e40b49e18af1216a26e44e98e29279e28d486990cd1b324f34576933116124fac8678e21205e42948148e171b5623b447784a5095247e263acc7528653cae74584631e55511e0ad8182a88b3f5c0b0906ca36b35dc73a91b4a88736a434e544181a605ac8ac543f8dce19843b453dda19a4f729fdd22d242d3bd69988e0117a238045e791d10e2e4a1c94e8eeb1dea432c6cc93cd15da366c5818aff27f550f63cf813d075a3b827c3cf0305e23e1c34e53f9a6a2365c9df8db327f150ee6e2943aa38305048e0543b9e06198499a80bf0f56124c017879a99bb1eb4897910b19ba344a7c0ce511f024152a1cce53287235d29e9c10d27a550e61ff8fe69c4704ec71154139c2e504aa1bc1db02c550d67138e35256e2c62656cfb90276388a999c6310d39382e9de90311c162c0458d93511b664efc9e59332994f32947228caf194e4412652cca5195a4412a19c2e324d550c6753931aa04340a494b90211c2d4d0670c939ea5c31ecc36792e0a1ff43fc3d950ada15a2c5498f90d51afa4f2c8b38ff3215e302c9279340a85f1edc0da81f1257a39127cece6b1f3940869f08daaa68340ac9a09020a3bb1e6c01b8e8b0dc247743d54c4f989e38729edd3db205150b64e993df146949a647688ef014649a28f9d1f3210d4b461fc92d0a857129c2d65429a45e0244928542782221e92685cf010ff63c8a672ce6b2849347e7288f58a1ff1cd49604cf78bce33dc87f8d1f1ae53e763cd8ed106120c0c183942525561eb487284df0bce03048978e8b1f3a339468590ff19be1eeaa12ced1060a1a72a11c02901320302a10cfa51ff644ca7fec2e305d23e6a934c8ed11de49a499e8ffca83f4afc6c29012a83b208c3d2536b99664daaa0dc7a3046a4ff26b0d12f21da3584874541981da449aa0bce8f24d54e2e9c58556a7eb013c9fa5415a1d24ceaa08d411219d504e8149411a2e63882963d39f1c32386c49d92c71b55503e86b93bea81b385c814540ba6ea13748895255898a49546e05373a6e61e8aa04cfb90ad24002834c7b707ea41a2a03cfd71c75501688b8c831e99500e26e87a4a7fb1e8c9fe9086a80340f43d553eda14a366481793cd1c422bb486793eca7ff4f3457693eca4bb49749e653fd837a35c29fdcb1b162a435c86a93bf27f34f2c991ce0720564c8a9fbd15718c23d1a9fac12f02ce06129f9cd99279a2bb49f54df587760ef47298df4a7e34f3c715921b21494fbe3b68ddc9e8b013c7a253ed96124fae6cd8b0526ae4d4e58f8d8326a54c6e48f93e1263649529a0cb9d26814fa698d8d72a7af363c6ba4c85809e32149eb4f45833a3d129f3d0d527954dc69b88ff2a7cb40b49e153e3939648444e44fc58f562bdc8078fc4a7c324846e0891e9f8b2c0c7e253df9c524f3a9eecd9915fe4f3457353db9b56385a993c4f1264d43761bf90dca7b332b4657935ea7af3e8c78453d59b324f3266acfa91f4633548ea51258ffa44929e9c0c71ec14b165158e111c324e7c6d689bd2792268c4dc89d91c5e4f1451e90ab1df242ec85087a314de47b490d90b11b56432470b93c1205245dc96253d1a04a38a49e78a3521a642e481693c326624f346cc90cd219629b4710921b22e742948174de99bd21e6a711c04f030532160a08182a53705047fb8dcb25361eda99dce790a8947a67368f4ea02340448f452c5a0224b129abd01126ad4e7e9cf933aa3fb47f49cf9011190a388a856cc85215940c68fe939f202240c2863d1fd273e431a776d1fd273e3bb2811d39f2045369e9cf8da69c2f4e7c70b4d95a0223652861d01123fa4e7c8614d97a022365a707cc851c1d382e8fe939f1c15366e8088d9aa2f732148bd4eeba73e47f47754ef5a3fa4e7c77a50a1a022428277bd39f23fa3bda817d1fd205d42ae85591fd22e53fb68fe90ab1fd94f3e8fe8a22a79b404456a53cb990a2d226dccdb913b536b66d689a8a79336e44ee53c7a3fa28929e2d1fd144d4f0e8088ad6a783404456c53bf990a2d2a9decc8516994eee6d689a6a77345a41d19132a5972c0c5738b1f25953b3e1728ecea5ff4bfc83d53b787ea3fc298dc92123da4c6a7b1c79b18963d8a767c25b1d9d49061cf910e98b3316462d8fe6a3b347643d252998a1e13dc6bb5331990a2bc45768b09163a389c6c1933125322d2c6269240a76b0d740d383989b7f4dd46df53b383564ec63cf807b1bd94ebe9b186610f653b1676287b4a6334c644cd4fc595ce4b2e57f9353990a4d4a945ce990f3d356e6ad928a9b67426c6d951f79b5a4e7c8fe9011190a269c4de89d71de6289451c8ead1c22386499d89a31372274c7148a23146a434c85c902d15ae1e8c53791ed219a36ac6cc8e1715aa40a457690a5160640bc58f8e211b06433c6cd8aff26a72c6c9a9530f8f4606d470ec7a3019e3d1a6decdbd0f414d764068438a15736e4855935d0f46387499b89e0a6bb36e490d90aa9b7336b46dc89a726ba1e8498791f713614d766d68db91fb6269a8fed1fd26ba1e7a808d0110f564b2c7e287aca157276c85553ad8e52441a8e3c183030e31649424dad9b5a4e7e9ba8962a3d3321457c8af1160e1eac3cf91fd145645e494c8ad5163a366471390cd2662434c5a58a3521ae288c58c8e291606274c57589cb1392))) (q (q (ReplayFast.packedGroup 6 0x10945c59432a7c3248448f93e10196035417092290f72026c05f53e98f3e3fac7664c9d993a328c9af4fe19fc23b1c7f093e90f421ed43cf916907463d9c39a87b722be3b143d1515f8f4a16fc8af4fe19fc24fa43d087b50f4a4d0c3d193971a3e46c48874d1f8d26416697d909120b21eda9cbd34327d21e843da87a50f3e45a41d183ad08223d9c7368735272e3e2c8af5343a7d21e843d285bf1bd54f1e576866115f22bc45838dc7164a1eb499892cb236e4f1c6b84fe18f6a1e7c8428ec70f3e1ed403d939306060c1c9bdc79f210a420472392f9241a4dea9f4c7b50f4a1e7c03d939323b650f49f4919d016e02f4745809f0a7648346f693b31fc207740ec87a3268617148af53e98f6a1e7c03d8fbf0f5a42149f4879b25da4bbc7634fbf8f6a1e943cf807b09ae3e129c3cc310f554a0676883091f654e4e9c984dd26ea4a049c34e69a2d20e8c9cc52818f3e04c49404d83a2d20e8c95493991e121eda844d0e525de4222940c79f00f639443da92810f46360c7668e691f7e45a41d687a127324aa475087b71cda0fd468f8ed92036315c1cc5281a5021e940889386a5031e7c09892810f3e1ed403d8ded1cd20eb48b48ecd0222394484092a9286e1e849cc87b70dc243240d38c5f275e393c0b150c9834e4322a1bc1a7286e00dc9d787aaa5031e7c03d928126ea3942940c79f0f6a4a043d085bf1bd604c48f250c99db23c4c1cc8d7525520fc488751e58f3e01ec29c9080a5031e7c098928099fb32bc7c84edf86063b7a940d28126ea3c649408cfd0b8a44a267ed28122c2135c9ba879f0f6a39a41d783ad22d201ec7668cfd0f6e3b648948f8b20ca3a846528e6d26d64792940d3750f3e067494087ad1c461e6c03d8ded1cd23bfc9548037286d477601691dca86f50dc060539f9b364d5a6c0c5c11b014f1e6c293349b03151c6c05371a6e21eda9e2c2f106b645229e1c19b27794f063d58af9252e365c84d53bf9fae1b848a453bd8222094a8f0d29f23c137d66fa87a29d4b1ff489351258f6e3b648928ea49c6300a405b52e38f661b4497150a3a7ce428c7185095895a45028b5cfd71a3546768ce916aa57b4af46c28e9ea50b1e7c09e83a71dc13eae3cf83951f560d4c942812d21294f361ba92dd1ca942a68e0879aa03b1e7c096901c99133d846448f329a871b9c6a187aaa8bb18cc8815231a4621ee41bc945ca38f01548e34e2f9ca606129e5cdc1229930de17483a920f53c0e7818f870d2a440a8c6d1691fae1d6488b4c419f361e843d181ab22b231040b9918d0731429e64880bc9a3f1ecc3708d1e9c1f383c853517ba2f630da718ce3127954f269e48e2e9b7336e48545029a79242a26d6cdad137d387e6d689bca7774eec4de4e179c2e387a6d3cda72051431686293cc9c6b38d49de4e339c664efa6cfcd9f278136766ce93c29c5f38bc9e250a9a1524f12716ce2d278d3bce77993c69c37386c9cf4d998f3a37048824ccba2d2332a94dc12f253546d68da87b29f034dd47c05439a8721e8a832d0650f6d496e332925aa8771994a1d4cfb82fe33ea64dcc9b0f6d36863328da0985f30ac617518d838e46326c1cd830f3d3efe7df879ea52319949484f8785de3e1a879c47521e54f4e9e9879ca64f4c9c3cf535da6ba392a792cf250f3d4e3e69a938ea25344a43d24c6798ce1ed28d2d1a50f494f3e90681449ec736a41524d0b9a161e82a20d4410f454bfe97f87b29887310c7b14c7f988631fa628d16918a1448689087aa9f0b3e143ce5207893e481a86fc14d21bd405e76890169bef45a46fb4e29a2d24bea70cca6f0f4647b48c08e19273e268c4dc89d31c524f3c51a90d3219a36649e693bb137a4f244eb8e2f278a28f477c90b121924f0477993c714723ab484f902d27862bc458390ab1df642848bb9450a86b29bc6dc90a9278a28f43d191ed230238649cf8dad134626fc4eb8ef3278e28e485e90b121924f044dc89d31c524f3c51a90bf213e40b49e18af1160e434c8668d99279a2bb45818b1f286a42ac85990a122ee371c8fb8e0b2562404a9d9d3b30f3d4b2e3d58af9252e4b2aa2aca3513725152a30ccf92071517e36b85090a753bd65788b0715da2c0c58f9435277a3bd2a2ec3711ae9464e8c980dca15b2c1c8778af89c5738ac9e751bd9cfe46f2a29d453190d389e73f9382a8a70b84a294fa58f3e3e946e450d79632435c9df8b1d1c4e4ef47738bd921594e0e3db8735270633327f7c5610a5632b481c5449a8921e7aa17c1ff285d4fa63cf813b01123b82924c7312491512e8e88d772896380299fce27277936ce86493c0a6a72bfc9a952b1a5621e6a9a8d3511b664cfa7f1cfe31ae93a9e48f8ea727d1335ea0690a49f933f2466b8feea8b71edc3b687b70ba23f3263bcc77006e50a40379348a56f01f48724d83825606cc6f64dc79b8e360c95b8b1c98f3028c79850f39b7611ec87987ac98ef31dc63c807d24a1516647684ab11dd515e99a8ea09d6b3ad43d2545593a64f7a86acd9b26ae2c1458d8b1526a2435499fd3bf27964cfa9ffcaf11b3242d49ff5453814602fa6aecd5d1abe3cfaa28d1f7266246dc9bc544f8dc248faa26cffd1ec14a46781866125214f468bb93d0a7db1e8c53693e3219a4fb2a25d213266151260988e68a86736e485493c5147a42ac77c90bb2142) (ReplayFast.packedGroup 6 0x1edc6389061053601ec6668c3b1a86483c9178c6d1bf63ddc3d0919d1cd1350e3da879f00f635ec7f086e70f563ee463086db0dc240f41d687b718e233341d78d430f46476c3d08fcd1eda3e428edc6e70f56135c9fd4d438f6a1e7c03d8d7b0ac23f8437387ab1f72318436d86e1207a0eb43db8c71199a30ec1d78e230f3641841508d430f5a1b44971910523b61e8439a945b1c29476e3cf807b23b64bd491780c9013248c2666c7b727261e847348693199931866bd8fe10f3e1ed41d686e70f563ee4370903d00f63b6409693a918c237b26bdcd7b1d8e1e7c3da8d7b20ca3e947f086e70f5601ec181830722bf1e7c723915f245d38563d08e151aed41966bd8fe10f6a4194763879f0dce1eac9c987a12362443a9d9c0c7063235fa832c7b71af63f843708fd70f3e01ec3da8deb033e3b84a1e92dd073135ee3cf87b5075e3f8437387ab0dc23f5c03d8d7b1f1641942e285c90f461e849d9922d188141969108f8b0f3e01ec83287a123623e42832c7b70f3e0ebc1d691db245e3b6483290e519563e42910cf8b0f3e0ebc1d6830308224e4c3d085c90b7e48849878c9b1ae135ee3da879f075a3f8437387ab0db61b847eb807b1af6492c6f58f0f241e067c9178399085a31c46368dfb0f4239a43498ccc9bf71b9c3d5829b0542402426b8c32a49735ec7f086e11fae1edc6f5920f033e0e642138f909af71ed43cf83af075a3f8437387ab0db61b843688fd700f63b4418483030f5a4e4c3d08deb1af64874787920f033e48bc14d8c55073231b49258dfb1b96360c3db8ccd0cbe1d3c9488e7f0f3640cc7e98fb4a4971e7c03d812d1bda318497c818b009648a299ec8ed11de4cf4925539380f64bbc9174fe1a6ea3f849c98fb90bb6349a9c9c79f1fc201ec9c987b51b921e84842919d0cc24a448228e5f0f561e6c745802b006a147c29d920d09fa14247838fdd1dc23b346f6923f009605d48b483ad18c2483c6c9905d1ece30d46ba92311cda09b41a490e0a10b37243d0879f1fc201ec9c987b5210a4204723920d0a763a2c82280c118924dec3cf807b233610743cd846324ea1eac6eb93771d754dee3cf807b06060c1c9bd4dc98f3e3f8403d93931b92467482280bd1d1614ec90693b103b2483a6e4c79f1fc201ec9c987b5210a42046e4920d0a763a2c06081d9241d3f863cf807b0f6a1e947f08fb90ac215a46949433233a19843d5903d187637343d08fbf0f463b1c8b483a3075a3d9c9e690669f7f34a476394330cc22be45528a2d27261e947f0856113c226c43da879f00f646743d585691f7240f46948c3b1b9a1e847ed93bb205228f48558a451df242ec850865b0cbe3a9c8c092e312764d044d189b913b23bcc51c8ead216e36cc8bb8e231f7e2c944838e3722d20e8c1d683af17ee3d9c93487351b561edca06941f1db24f34812812d14da4f7c9d4909f146a05a463193e521a6272c7028af1219a431c8188b0727aa366c9ab909b1b8e2bb45828b1b1c664f9c58f8e351c0e40ac5cf8e0f18124dc26e6d1db016e3734a1e922f006a02549184c3b8096040c61d8fb6a86734a43cf87b5210a3b1a694c7a51fc215843cf87b51f72388c3cd85691f7e2c943d68aa500f6241c181830725ea1e845228d290cc2197c3d5903d28663eac39a85c927d21e8c80e909125f6416479f9245242a39fc6ab87171b1e40ca9f4c7a10f4a172439a85691f7219843d5903d0cbe196c3cf93e9260633bc67a857f0a5e478c6798feea7d310a48874fab920e1e945528fbf0f5a2c947f093930ac21e7c3da8fb91c461e6c181807b060e4bd43d08a451a52197c2b486610f5640f4a19919d060a2e6471b87b71f560db41be837f054220049f493e1278e1e8c9e6813d1db644748f3827d036a02fc6b88c2f012e1ee29e3c7b70f4a15844f085691f721e7c9e3937914d94f1e552879b0f5a4bd45228a2d13621e847ed93bb120e197c9348e111b56386c4d189b913b23bcc51c8ead25c624eca06902527be28d486990b927ca198457c9029147a42ac77c90bb214242dc6d9917717ee1edca0f90cd18124f549e39370a5c7135c3d25433945a4e4c2b089e113623f6c9dd9029147a3be43da830517320c1c2af85670ad23ee43cf8e3722d20e8c1d68f6717ee302439a93710f6e507c76c93cd025a1e8c53693a9030650c4858816901ea36cc4e5893b286534a63d28fe10bae1e947f085690ac21ed47dc8fbf0f5a1e7c711879b1dfe40f4842830300f60c1c97a87a11a521edc7d5836d1b524fa489f8e6d25c650943d193cd027a4474a1793a8a5c71e7c3da807b06060c1c3d28fe10ac23ee4711879b1f7e1eb497a87a1210a3bfc69487b70ad240f49719379a79a04f488e8201275134a63cf8dd705e2391c05e915fa1f24e02971caa527261e947f085610f3e1ed47dc8e230f360c0c7df87ad00f60c1c97a8a45145a27844d887a11fb64eec8148a3d1df229b48588db30ad23bfc81e9085215642ec850830517323b442af8567164a241c71b87b71f560db41be837f1b520a8426b942512764fa45fb92e327c246049a089a3137227647798a391d5a427c9f28af1216a457c7da8d2926f236aca06902527be28d48698c09221e4dc42128b8b28664fb44e589c91b1e4e828afcbf70f6e4eec8148a3d1df242c46d98e3724164f8c604910f26e2)) (q (ReplayFast.packedGroup 6 0x5076a0e917d0f461ed476e87a10f660e848b4811509ba135c936c7b52466420c63a926b242e3b44a264edda2fa1e8c26b87a109ba045476e87b30f6a3b1c7688303060e453c1718f7d9e6251328a7c7b320f650161e28f02998f01e40604f539af6140c72d90510f3605d410380791ec145f63d08f8b0f661ed42e28e250f6e3b7c7b88f111eaa45f43d987b5073e35ec87591691c4a17143db87a11dbe3dc47888f8b1eaa317c7a993b92262483440d879b009e06141008cd31c963db48d784111aea36446638505242250148a784cd1ef945f662f87b322fa475488b530f85ce1f4417090e5261d37466e891549e973e2c3d08e25256e0ba41718f4b24d9326e6e080db18e94c3e79880c099571e4476b4e159d5e378a8c6c5611bd63e2c3d984fb1d1640347eb918d1c2a445c057944498831e8474d873b1fd13de688281f91ef14ade05b92b70171419608980c7062237b67989104a4633df41038186a507081c7be516da2da0bbc175928299af35ec27d85610dce335a989ce8b096602da9cec7a325c24e72996c7b71f961c5c9964df59bd638941f74da59b76369293dcf8b1c4a49ec6fa9312a5eb3cc490b4e158f6637ac7128f4c9f9b03b40c34e69869e0d646fd53b79eda39fc69693b70f6d474e8e987269eef1e8c80d942702ce31640768184a4f71e8c1e28f9b24f537ee6a38e549a8740fc2b68c3ba30a16728edd16921d6441a9c8cf6d272148868759130a7b74f6c8524ecf81163b3a666d16921d6377a96ec7a3037a38729e5d2112795403e26a84df201d3c161508f04a87b371403d91069f4b15c42498ff49ee70fec7984f7f805a3dfc7b99072a397127c73f4e87873233240c181871d0e351a72bc2f11cad4d561ca8399187e4d5267bd2ef0f6951167ad94451ea951366bd919d05de0bc4a2687ab1b76013c02a90030f361eb424f8cf6a46735ec6e2807b246533de7c3863324ea124c67b50039af6013c80191caa4f71e8c1e1927b1ca63e926a2cd6f1aed4f661fa91a8a8273a2c81c4cd7a0ea14ea868d0d321a2291c8178fdb19ad51668c08e1128b23a9a91dcdb9147a3be48588e1f13ae3bcc51c8ead213e367c8558efb1b2a4f9457890b51c2e26e44e993df146a434c86693d515da4cc458493eb2426433c91d94129ddf33bc7774f158f36142c23d8f14a59315d49644f978fca02eaa02cf8b0f6638942e28f4d280a3e5c9ec8d44a2bf15bc27c8ff49bab3cc405b51bd8f6e15d42bb91bc9e073cc4935504381da05ec8ab5445839244ca7d2c7fb22ad3fa67f487a09cfb39f43d04cdf8a063c9287ed1570ff6449aa2bc50308c6391a831c7ab0dc6015402787ad20c61e6a988ce25262147ce0cf93609ff73fec3d14c9d993a47ca8e3c2e1016d32be65790f1220933a66748e74997b3e8c3cd52d7853a4b5c65e91c6a3371ecc2b8919b28ad372e01b80b6a49b351c0c4519b8e7a15c46b952858dc249ba91cc7ad08f648e2723c6e320d93f166b7913ca1df1eac8778dc715ee2bb49988b0323d62c7c7e24cb7996e3952831c635220541066648e52a4f71e8c1e183c51ca649ea6d3ce111b56386c4d189b913a64f7c51a90d3219a4f545738aff162a426c8db8d971ae6433c9588da6a1ff1e2c87f4d99899a366296dc50f25b53cd63ca8f34a2e740ec3cd53d19b664f4271bce6d1c4a44fa9b8d3711c6d435e86b8e369fe73fcc71b5171a2e238da86ec19902ca43726d3ce211b4e45ca7f0c73b24214f5e9eb9210a6b31e6c27e9358a5074d8c3d5538593ae4f22770c9a31b59429e6528c47214e35c26bdcd7b1dc21edc3c887a5033e4e12770cee10f664a0c7f0879f0f6a35ec03d938520821e6488783f123aa418a770cd411af54a0e941819f0f494a0e4118d7aa0c7418c88b4fe18f3e1ed46bd83a31a821eca87cc7050e1639e2a13d3f720354e169c287a49d7f3afc2b29426a893460c38487ac9af74dd43cf87b51af61ecc1d1944921f23f8488984d709aa137c03d92831dc2391c9428eb123361eb49068fe50f3636ec93a8c61249a4f143d586330bce44bc8858ced25f6372c7eb90fb21fa3cdc66f853b0abe344a6e5c79f0f660e8c03d9041222e0e647368f091b961edc7d28fc6a49b1e7c3da8d7b0f660e8c87c8fe125061eb403d8ee126ea444c630919b0f3649d4906924d22925114821524d85e2493478150f9a1f213740cf87a4a1f34dd43cf87b51af61ecc1d1807b1dc2391c0be8eb11fca135c9834fe59e663d8418183071fc93ac675887b2a5071ed43cf8d7b0f660e8c184841d1eda01549ba807b1c8e3e14941810321f2135c1018ed51baa1e92a24c79f0f6a35ec3d983a328913f869ba84dd222531867688ec69a4f4ad47cf8d76a04313743d24d7b9af613749ba93069c57039c2088f46a2f34eec4eb93c9147a3be48588db31c5a28e4756909f27ca2bc45838b1d267e42ac85990a122ee45e4998917b27aa2e748668e0721a6503c51a8b191c562c0c852902115d535ee9ba8d7b0f4a067c6934d7b9af6175c6308ec718c23f843da86e70f561e7c03d8303060e457c3da879f1fc21b9c3d58c611af63ee4370903d00f61edc3cf8ee1287a4b72630cfe10f6a1b9c3d5879f00f60ebc63087b7199a17142e492210f46476c3d04ccd9fc21b6c3708d7b1f721ed437387ab0ac240f43cf83ad18c2) (ReplayFast.packedGroup 6 0x36cc5778b07163a4cfc8bd8b9d1c0e503c58c8b0315d64f9484f909114d9490692087b49d8b0e541cc8ec51f2230f41be837f0f463a442bc87a1201246fa988c7310d9e1da27a5c1f91eb537d68cf8d76a0ff41fc8834f538e56197c8054eef8f423bbc3cf4fa59f4a1e7a653ced11d8d4e2e3d68705271531763d2879728394dae8aa936b18b932963da90eb1d8d48de91b87b6a7e744dc67091e29a571ecc805865f1a554e9e9d387b2991f39446d08c8f21c950b651690eb145548ae490922b123d42e684f90b914da434c90d942ca6a72bbc5738b0726a54ab6a068b1528224e7a626cb05160631345734f7b81223dea8d0c7b305c64682730d41d07be4d82a0cd419030d4a6694c8e61255a1e6a9edd1812682387c4eb8ef3134626e44e993df14763ab485f8a45146e40bc95d93daa8231e8c537921b2821432e86790cb27e549b69f3902b204f2e6c706ce0d204e2f648e28e08998f4c646c7929c9c4b343456f52d1a5a21e8a995c3a30f69478620f839a9d4b3a948ac5389a71202f2634c7a302ca31a48ab4ecd86ba39baa2fc08f017942b657890aca78b15a49e2945f0f3650143cf920d01023b343da545fa8be13cc8f0540589e214148f053c58ad249f26f8c7b306ca37c2959c7b71a6a34ec69e878d25654f4685093d0a6c350743da936122d20f841d084dd26ea48cc3da80bd24d64bbc9e25361a6c250743cb87b51d8e460c7688303060e4bbc3d6937509ba50148ce82f105c63e1c6b88f310d2a36140608e8b0f563ee477f86e70ac215a43cd90fb190a178c9955405a80a0fba9b0d41d0f2e04546f58ec326c21ed47128cc722d20f841d0923324da32949354cc78f6a3b1c8c1830325de1eb463b8da10f563bfc3738e6b0f3642346634e25a83a1e5c6f58f8b022a3b0c9b087b51c4a45a41f083a107ae48cc936926b0f4617146534e25a83a1e5c08a8ec326c21ed47639183221e0c0c18392ef0f5a38943d1926d1ea61d6429d8e8b268a03041718f309c4b1ed4a0e87971bd646c47c581151d864d847128df51e963d548ce82f105c602cc7f28eff1d2932963d191ad194a4c42825cf8b0b92171490f87a0a83b208c3d9941d2096442c9ec93751af61ed41d0839f21d645a491884111bda1e846f585611f7235ec72d928b226615cc1a390f51ca65062918cfd70f6a35ec7c88f6d07f60fd41fc87b71bda1e848ec90f11f72158497a92311cd2362c0278e970f36396c9199275212e14fc34085a11d394f668258d7b27b21e846f58fb921e24dd4a0e87b52806104476884dd22161ecc1d0839f21d645a472d92330ad24a2c8998d1b073215cc7cd944d224e41047a653d9a2161ecca0e93750f6a0e848b48deda1e213749365403a2161ed43d9941d1f220fec1d0916928064dd48788ded25ea3d349199092a217412c8858fb91bd5442e3d187b30f6a50746bd90eb22d2442c1ee83d31cb648cc9ba84dd251602f43d092ef278a3dc2885cd7b221612bc6e287b30f6a50748b490eb0f460e7c9ec914925161e848d98399072a31bc1d0904b1bd64dd489984d50af246e4768830506060c24977926b245e03048ce83d50f563a2c61f8f231ec6334c154918b195e46342ae8f831efe15547ce4caf985a06247d48157007946e63d18d7b0af243c43d087b507320e847c891b9195e44147b690e51ae249ac06291bf07aa37e479190d9232e31ac1228240a293396c6bd510ba83a1ed46bd8e5b23b54f166578f90a7b315a48258deaa3671ecc17191b2a83b208c8258deb0ac250748258d7b0f4237ac9ba90f127b21edc26f84d509ba3ee48c187ad0f6a3b1c1838303060a3b4497d910f0f66157c72d93c50f5639ac88583f922923f5c66a83470f3643d423185e7220636ec6768f3719ba39a429f51498f66452464a8f7ca21735ec9ba87ad0f463fc46a18dc5208e3ac46e08f611b76013c3cd85e7093e44bc69892a4a7b31e846bd92fb221e1ed41fa8ff10f464f6426e8fb923061eb476383071da2412c3d98e5b1a864f146e290470f563ac47358dc11ec236ec027879b24ea179c932910b225e358c6838d3121d23cdc881541da09637ac2b087b51d8e0c0c3d992ef20964bec7688307230637aca0e83c51e620efc7368fc71f720c14887856926ea43c426e914f245e0304a2683d907320e546688383187e46266fc91891ec550767dc91830f5a1ed476383031da2443c3d9907b25fe445c8ce82e31f0e1eac7eb8f310d2a4dd426e80c11d1643ec2f38cd50f35412e3d987b5209645a4a0e8f8b1af63d942df91b10b924dd492b84dd09ae41a427d93b8a0d31e8c1d08d7b0ae63d248438e1d214e41a27b2c7b30f6a412c1d0839f22d250747c58d7b0f423d947c8830325de317c9fe83c509f6511262fcf8b0b8a38947728f5518be406a7b2c7a10f661ed41d091691f1635ec8d690e51eca13ec9198115288a0f549354ded9ffa0b8c6f6504ba83a3e2c3d987b51d8e443c8d891af0f424bbc82587910f6e0efc788911724f73d5462f91d4a0971ed48d887a125de46bc8d5904b24f61e8c3da92ef060e0c0c3d98d7b1eca13ec08a914f09ae4f148ce8ffd05c61eac7988d7101824d1c0de915d1b76003c7ce527b9f161ecc7128ee5222e3d5462f91d4a83b3e2c3d987b5283a16fc8d885c91f220c1c887839f24f63dda8bec0eb24d5))))) (q (q (q (ReplayFast.packedGroup 6 0x15b46b18d691e8640047c4938f1d3648448898f890ad240fc6f58f2d0312061c9ca8dc5264608b41158129026a05640ae804d0096418c1f8842708423f8a800d001281216fc7d04d699d9235ea6b1c793231535b68c587930f421e8c8c5945922923f946b685692225514ea2987aa9adb35ec3708d6d1ff2358c2a88d6920321c9c31b87ac9fcb3ee43c98fe49883066c62087950f493f960cf8eb8a74b51643d08d7b23161ed48a487a3274a013c09d86e11fca35b482b8fb91ff215440c24d6d8a9635b282bc13b009e060a7f2c13b009e02246bd90eb0ada075c0168d7b230a16748dc84d1192e3f92620cfb903363ae29d2d18b0f364e942b493a51f72444a9d2d30723161b848c58ca50f5a18dc3d087a30b7e35ec3ca8deb274a3104a2c856d20ae48443938d651fbe513a82bd18b0f2a51643d08d7b0f461cec82b8fe89883462c3ca94591af61e8c74d8c410d92415e82b86370e4d51663d0918b22921e8ca2c8ca5223e1eb2652c7b51af60c24652511f9af61ca436a91c30e0e1e6c8eb911f0112013c09d87ab04be00bc88054599af61ca42b69132a3171ed48a48d7b0f421e8c2b6918b0f4a3d8c2df941d18ba37ac2b08fb928b23a648758cad25f6443c3cd913d1daa127c9c683f11fd605a47f08d351b1e4f5c90a8399207a3e9c1a3936d0f553f863da918b0f4a1e8c62e87a10b7e37ac2b08fb928b2452474c8d7b21d64beca0e8f63195a1e6c24f856d1daa4e3488783f11fd644f47f08ce69fd706247f592df275e5002673c7a10f46462c3d285bf1af615b43da8c5d1bd64524a2c8e9921d64bec89e8ed519ce34247b18cad0f36127c823910f1d8e43c46e28f850f5a318426a84df283a3fa48038ce1276e1eec3189425266a34c46de8d631f6951663d0918b0f4a1e8c62e8d7b0b7e43c43da91491ec637146f585611f0a278449d8fb909aa137c2578907283a2a94604856d14da164468c901718ea4e547648a2b28b2411c89e8ed5271a0c14183830326824c6c8098d0919ce49541f88b99267a36ac7b0804f0f3648ec7898d4703124e3c9eb523b948a1e847709029147a3be48588db321563bec8508729164a1eb42b689b11fb64e3ca0693e3214a4f6ca2a923b205e427c8668e2127ca4f548678af1215a31346cd9357216a4fcc5fb874d25b236f47ec93211ac618c47da53f38f424dc486b873527e647e28c5cd7b0f421e8c2b687b5231612bc931916923061eb49be90492292371480b8c75221e3b546ac8d191d8e0c1c92a84cd1ec20c0c0cf920f009e1e6c6b08caf1f023bfa6b0c7ad0f664c149b48d610f5535667dc85db2225412693191691d8e1ed48d28d7b231612bc88581a70f421e8c9be926322d2460c68c8dc50ada0c141838303209231d4887913d1daa13347b08d590f5646243d987290f2e39449c6939d25c23c4c1f892111a8e3f726acc1a7195e40d2824c307234a1e8c6bd925518ea3fc2931cd7b231612bc6e287b522921e843d1856d24c61ecc9be819f2226094c74c93b92092356487b918325f6443c9828eb1060e0c0c76a87ab1b8213347358f611b764bac6b09189a76a36dc2138cd118de30f48c452eb8bba32b4975905e9ac336ec3d6928d19fe013c3cd84630bce358429d5263833e1ed43d187a1274635ec8c584af1b8a45242b6938f22263a6487591831d8e4bec88782530f5a1e5c183830325d632bc3d5866123ae3bfc6ee9262995f40f4917842727021eda8c5d1491af61e843d1856d187730ec7fa4f639a8635ea8dcc4af0b3945263d087a3208341dc62e92c71f723ae2a26cd391a7e4a728eecd351a764a72626caed18994df62df937ca2c7066c8b1545b8f6e3c9ca2d5453a8a602fa796c0371e5a47727a1c3091e85500e31d87aaa0cb41943ce4f539ea61eca655ccab0f493b5e76b87a4a07f40fc3cf4e6989ba1e9293cd2790f3930de61b87b2a51713743d24d4b89ae1e7403c937525e21ed266fc4fb1af549f63db87a50f4617141205065861e419297ad2f50f394bce37092f2a347468c3ce5405a80a49f26cccdc51b313226644879ca6574cac66f4fe59fca1e727a9c7891ea54b26964879e995715846554cb7996632da8afd15f0f3d3cd679a87b29daf158476b4edf9dbe1ed2924d2490f65402e80587b2a757387c9d55225a44a35ea726ce4d1af5495626192549d4b3a943d150dd8472437278ac4af1e294c4e9ba93129b4b4dd46d250ffa1fe1eca96dc70b25b536062b08d8098eb45a497d4c7b98f631d2656c56119593a6674c879ea6b746749ad4e5b9cb635ea963ce5b1af541de83b8d7aa0a341446bd541da83a1e92708ce11258d355e6ab8d4a9d733ae43d250718f660bc48384ee19fb63b82879d0f31ffd37b681b85c522354f5e0b893d6a46300ac04c80b8a6474dd48ce84b5016d48ae70893411c3648ac49d4d6d8ac613ec7fc51679c0235f48b38d6d1fe544ee875913aa3474d1c04591a31f360c0c88450d180f2395a9ffca6f0f46486c6dc8a3d23024d0470f89d71de628e485e90b11b66241c7f690b321421e8452392bb26323ab46d5909f28aa50349f290cd28224ffa9d3c7b30e6a4e9aa2ace1728aa4342915d22b1b55428e16f835707dd38ce84d8e3321464c8a9ebc16927ad4f660cc837f0731377e8b4932b1bbd442e0d393bca37f38b451c8ead216e) (q (ReplayFast.packedGroup 6 0x4d3c2ab90ed0f36449c2f785f10b6646f294fc1111f66067c8898e890f5a3ccc882804f1f221e6c0fc929f0f453a268c1830900aa45a426b92571e654a7e088819f22264a7c8c1916909ae495c7c2529f8222067c8898ebf1af613ec23d85570a92436c31b8fb318f21edc3c7929e9f7b1c9c7938fbd1d114a7e94f87271e4e40ec7dec5f1202e43b27eec7ad233a0bc41718f871ffa1eac7988d710d0a1a047318d851ae643b468b8e12a2cb3ecc63c8d7b1a5e459490684fb1fba07d47de51659f6631e4697830522ca45a40889113287a3ef40fc84d7220934be3db8fb30222444c3d6940b1a5e4dbc26b82190f4240dc3c68637194e4bec887869d256607e40fa81fb03e6176c6df87091a321e6c23d92391f6a155c87687ab1ade17c41ad907119024e449398dc51eba380a68cc079009e3d826dfc6810d0a1e843c687ad0c6e35ec7ee8fa9030e1e6c6dd8dbf230a3e9473f8d1921c617bc8af8df49b7f35ec84b8dbf0b1635229b7cfb31af6483427d936f1fb934be3d684d702221e3431b9169074634bca1285db0d0a1a0483b943d212e1e6c868804f0f563d843718ca89a5f135c7c88d25a2d204446bd81f903ea44146e292571fba48348ed52ff8f3e12bc83b91da9c7f45a471f51198cca462a8fbd1f7218d354662691d1289638046a88adf26a5462e39a87890e521b6c3b451459e5e451289ac7a10a2644d2863d0c72062462a716c4af1e49370e6e18e2c9c47067c71153c5a772485640d9220a00749843d94fc59cda0efc89f53bf9de638b44f0933713a5462e9cf918a9b7f1e8409d879b02621e7403d93751b7e35eca2b87ab24ea0bc49df906c9a931e7403d81d702761e6c098812d027a1ed47b683f907ea35d43db8d490f423f1480187ab242a4e9c9ba927505e24f141a6906f223148563d087b51eda40f4664921525fd3f160c3820726ea3d826a4c79d0f6a35240fa818720061eac76381f5030e03bc26e93929a931e7403d81d71d8e41ec8ac817926ea3d8283dc2071f9936fe3da8d7b21d601ec3d98ec706060c1c88783f523621edc9c08dbf273136f64dd8fdb2819379e86c856d1bcd36960cf903ca1c717b439790e29f67044471450cb8f3e12bc2cb4dad9b7246049a08dab1c2e36b44eb8ef3147e408c4dd89d327be28ec85e90b11b663fb485990a1214a40bc51b90bf213e4f9457890b5215a51548658eeda04642948178e211dda3f6c52351df9e02477c7aa4e29833e094a910d169244146e663c93c2a22331e488852a3a2d24a8a680c0b700f2135c3ce4ffb8af23fea8d3cf6d234d37be6dd879d1bde01e46548e629ebb01ec7ae4e159c2a1e826a9c53b0a86354c680537d992e4d1a67bc7b322d23f5c3718d1b0f5648bc72b879b1e161e747998c8919ee4522758c4af220d41fe83f879e9c9b37142579272a8070bc4a0152a3a33a4a8a652ce8b02be44e263cc227043e452275bc7a11af615c49128e77245d33d63d087b70e6a35ec9c18fd31aba1a4473f868d0ae233bc7da913b2305466e3db93010f421cd43ae8e751f4e4e0c38b86811cfe4e448cd8cef2276443a695c7a11af61edc39a943f0f5634ac67a8111234a044426e923324e533d69ba8cf49a571edc3d08f531a5533d63d087b70e6a33d43d08eb70f6d36360b38f3a99eb14cc29c8cf522821da499a8e511b42363463c4d2b8f6e4c043d087351ece39d429a93831a564912620c7a50ac23ada6ecc7291bb13d8e02780791e65462e58d8e32a347013c8d15149a6ea4522950c81f254144ee8b4913a9cc736ec0818f610612398a767c3071d9d45268a487a10f46462c2578f62a3171e843d19149231631046528e4d22d250746bd856d1fea3ac43da937d23061eb431b91b9202e38a47d98dbb1b4a3d841838dc118ea3b52714c7a10f463104a0e87b526fa32948b491830f5a462c6bd856d0e021c1c7148ec71b7a3b541838e6d1b8241ec97f8f61233a418a7d9cd190f4243b47d98d491f8a39e46928d2f1a623b527e2cd6b1f8946e66bd87a10f4615b42668e291da939366bd856d18753fd66e2807b1fe932968a48d7b0f421e8c2b691330f421e8c8a48ca50f6a31043d9918b1af615b48758e4d23723ac4a0e859d26fa43ec78f8f6d1daa13346cc91051b1230dc1748ec11cda4e2287dc7a30f6a4df46bd90eb0f5a18dc2b68ed1060e0c0c6b890fb274a133497d8ed4a74b1ed46bd90eb0f4615b47b080d125f63b5287dcdbb009e1e6c87d81d7026249dc9d250fb8f5a312497c922f017a3a2c3d5919d24ca179ca248d1d0e4643ea8dccd7b22921e843d1856d237131063d087a3188216fc9be87a4994b35ec2b68ca522654e9693a913898831e8462093a5229235ec3d1856d227a1ed46bd87a30ada44cc87592fa98834e943d08d7b23161ed48a487a30ada45a439591830f5a31042df8795235244f48a886371d6634cc69690070e7a35cc6758d429a5b34b46789335284931063d091490f6a462c8b491830f5a35ec3948ec90f46310437087a522263ee47fc87011af61e8c2b68f430f26067c39393a31ac931066209112a74b4e943d091490f46516474c4d6da19e4e7aa29c307284a46743309452a8b345a48c187ad28b2462c6bd87a10f4615b46b687b70f0e174439a930128b639ea6b6cd6d0f421e8c8a4918b28b24e947f287b51af6) (ReplayFast.packedGroup 6 0x4ada832d4170f46458c74787a11af63ba47618f910f6a0fd43db878b1d9245b414f832120ca1a2c7dd8e6d07f60fe47b68ec721d63f5c37086db0ea20e6c6398c65269a31c46658faf24523e2c619930b23bd3eee8b18f910f6a505c3d183f50f6e1e2c6bd8ec922da3a3c3d08ee907f63db4763943f0f560a7c190868b1f7647647dc8ec31ede3f5c37086db073631c49a6c3ab19824d3497a4f6f9af61da49378665256d476614f91c91ece0f7c6e987150739489e90392271cfd3ba610c8e289d1f4dd47c887b5282e1e8c1fa87b722c61e2c6bd8ec90e6a50fc3d591b11eda3a7479f83fb1d8e137434987691d42462c3708e8f073e0f848688c710f363ba43d692071cfe3adc2b8922524d548b626e9163a6ea4c1a74ac6db1e421e247e754178f6a35ec76390eb1d92505c83b8e951d321e8274ad4171d2a176c8b14e95a82e044498350e78206439c74a5163a2c61eac3739417022248b43db8d7b0f6a3b1c83b91db095e3b24919878b25461344882917d275d458ea0b81111c520894111922d0f6e35ec3da8ec720ee476c2578ec9246648bc3c48099033e444c26b9105186633f4782930f20c238fc8b18f58a45b044463c8e28a82f505c6bd8ec924661ed47c88ec70f4a1e5c9ba922d1d8640846f591d9186646bc7c591ad0b8a1e843db8e61275e1eac7b7922ea62705d48284f6f8f4231dc3da8d7b21d6025404c809f21ca4c3c6ea83ab1ede4c4c937879b1fae140c9aa91330a86066470a8f0523c148b67638f911af63b24a0b93750f4a1e5c91987b521d63ee42b092c723b63ac474c91330f4239849d787ab207a48bc9168091012a33447c591ad0b8a4c3c6ea87b7006a378a668cf9119a23b1c3d287a11cc215843da8f6d1af64b8c79991051866013c0268cfd0f36127c91a84271bc7107c1bf837d1bc548d61068df9246a103476091929bc71e843da8d7b1bc63d6c87290090756012c6698fb6a82f4dd43708d7b1d921ed4a0b8d3d1c5231e43db8e5b1d25505e7638f911af63b246da86e124661ed43d2879522c64a8c8108deb23b23d648d694170f41396e69e87b30dc236d46bd8ec922c746746bd86650cc21eac9379233016d4c5e0889316a55f39b439a9116a4ef406488d4d3d9a7a49dc08892af020637148b152af822249dc69e8ec71af6013c3cd850323b6439e6e284992209458e7638d7b020601e4995879a9a7b3a2469e91491f6631e43db81111da20c1418483031e861eb43c69163233a0bc41718f870f5635c434086e31b0a439c95792a4a2c70444949811122c634f48a492ef06063a240cf84dd1cb63c0c71f934520de46828b1c3090f5a34f48a492ef1e860c0c74492770222458c0cd8e5b09ae137468c8c770f361eac3719103233a38fc0888e651e5a137405c4e658222468426e8f02a4ef49dc0cf92c69d130c1c7475277822249dc17887ab1d121374889934b1f723992744d27705c60ba417887ab233a34f48a48e890222418c3718cfd21ca35c47988c7f018244e40cd9446a4ef34f48a48fb3022249dc3cd8dcf1eae07847a78f729b9f3a2493b879b009e01e469e9149022233f46e78db51cca1eac76790c0a2fb33f471f8ec7060e45f271fd169074250f4935527799fa3dcc69e914902223f5c370927723660e841d18e3f1e053dce0888d3d22923dcc76392ef01d602f406184dd194a444a7b9c11119fa34f48a48d7b07424394a0191da99fb0c0c67e54039b8a12bc05e4d3d822236d469e4ffda87a41fc8824d3d822234f48ce82f105c63ff483194030f5a0c240818f731f21500e69e82f10f561b8ca0182e3233a0444881879b2346135c9495019861240640fa8f909a7b34f483b8e471f6631e43db81111d12458c3c7819b04321e8481b8d7b06ba3ce4742879b1d961eb479d91c31e36443c8b4903b1e4e451c7468685212d40ee81d87aca38710448d391c326493cee1ae87b71d8e319c7c89169073e37ec7b68cb91e763f1a723ce891f66067c72387ad1d970c2476581f52031391e7d982190f4231e43db811120ee4c1c72387ab06b63a143c78d3d206e18dca028e8b1a5e3b1c7c890f725fe45a48d38d0122e534be83b81111f6608643d093071c8e1eac63c87b706b63a1431b94051d161e3c0cf90371af60c141848303060e34bc25b90d123fe1e6c7a691c3289e481c67a54059f6631e43db8111260e1e3c0cf82190f4240dc6bd906f0a76501492387210e4a3f4c7e58e5d228e3a3497e8f910d0a45947688fb522461e6c68a8e7d21a1391e83a8e469a7b35ec69e8d3f24e235ec7d982191d1231e43db90371a72066c7a84c87817a346c8418c869ea31e8472193011cda3a147a8834f02ba395269ccd3f1a721e847fc91e91c8543ce8798e629d133ecc63c87b7206e04446bd819f222613ec3c78e890e12512438f87ad22d20e8c6ef92fd1a9641ac7d791cb0f353a26088819f22263ecc63c87b71d121eb431b929f0f5a1e3c6bd84fb1d7e371403c92571fea377c3cd847b0aae3b1c682901706063ef491c8f311c82314294fcfb3206e31e4088819f222635eca0584d709f63a2494f8ed126de41b4060932325de45948a4506d9d163e0c93b906ca6df0c0c7688ebf09ae1eb431b83a107464ee4208936f1ec24dfc7458f8320de33dc836536f9af63fec76887ad0f6e1e3c6dd80ed009e))) (q (q (ReplayFast.packedGroup 6 0x1edc39a8d7b26023504a1f86930f56462c6d24fcf8f6a35049838f151c523a5426e87a12292067c79487b70e6a450469e821d04364e54887943f07c20f7c26b87ab016e3c3c93c92e49d2b45243d087b51a8235ec81b8c790f6e1cd498090031bb21eac74a8f6718ea4e547e791a71b4b3c846d24e959af61ed43d08c790f6e3d4c81b93012292067c83b8d411f4e3a5463a919b20153c563da8f2525de450478a8f170f353c568a0930720ee137406085db2485450603c91409e2f1ed418487ad25de4bb426e9306a6b34d6426e9306a6b345049ac8ee91f6631e43db8f170f563c646bd87a11e2a49bc05b919d05e2375a78ac79b22824d647748fb318f21edc78b87ab245e4c1c7eb87ab0f6a3ecc63c87b7043a086c81b8d7b1dd23c9418487ad060e0c0c0cf879109ae389c3d98d3d05e20e5461792791e09389e3db87a1240e4c049c08e750ae2389a78bc7b51e3235ec3d08f2506121eb43cd847b0a060c1c76892ab0bce3c5c78a846320061c143858ced1fa24ceca0a904f093e3f5c3739135234a39fc64387911f0d4d663da8f2506121eb48a08ed11af645249778fb318f21edc983879b08f6140c3c884dd25da030491780bd0f663a2c3d58f870bce4d6473f849f1fa145063cd87b51e4a0c243d6914108f64d228a0c7b51e4a0c0c7988d8b00f637146bd879b0a060c243d6819f22823ba47548fb3260e1e8c3db90370f22476c91992c91fea468497d87290aee481c8de93031cfe1d2c7d7910da21a3bfa8a0cf2501e21ed40cf81871b8a35ec3cd85032292476c8a051959bee46549e75141a21e07d4714510d9e4240f29a4d3490f6e31e471453498f6a3c943cd83090f5a37146bd850326923f442f385ef0be244348a087b51e4a0c243d68ee91f663c643d1903718f2436c3da8f2506063cc46c5807b1b8a35ec7fa91db259233e48d08d771ae639fc3c4876f1aa933366bd856d1fe945063d087ab2282452403d8dc51f661ed43c48d7b0a0633347d292fb1cfe416a8a0cd7b1b8a1ed46669304a6931ed479283031e62118c3d582e108be3a2c03783090f5a0c1c6bd8fb3269247fc9a2903718f21e8492380a30f6e1cd490391e322821e242b890f91cfe44649c18e789e4b3c948a487a30f6a505c3d991d71a7a3b1c1d08d7b21d645a40cf90771d3204447d9923323b64ee471682250446494c63d8ffb21ce33f48be937f1ee235c41ee8f23019a3c3c1cc8c2d18de30fc3dc50e7a1ce35ea792c7b5282e1ecc8eb8f911af63b1c875916920ee04447d981f91e4a48cc87351d7a82e50729fcc7ab15f24a5c9fc52dba82e507291fc789244e4e0c73a923ea2331cd43c48d7b09f61ca436d91191bb24b6c8eb879b21a21eaa9d6c5052759505e9ba9416a8c31e6c3da8d7b0926518489d516397b247149a8917ea82f505c3d191631d1e1e847c887b507ea1edc3c58d7b1d924f2483287aaa793505c3d18e8f0f423ba47c887b507f63b1c9e48c8305c243c497a53c9a82e1e8c74787a11dd23e449e48ec31e96414498992829e97505c3d18e8f0f4235ec77493c91d863b247a5925703023cca7a5d4170f46458c74787a11f221ed41fa87b70f1635ec76493c91e964ebc57c8c0922e22fdc6be91ed23023ba47dc8ec312764d047dd8b991d8e50b48558a6f148e3bec55290a1249e4aec1fd83f913c2486c0ce81a3033236e44d88a3d1c3e3be44eb90b11de636cc51c91771d5a427c9f290ad1b8e44247368f991ed23dbc6ec890717b23f5c6d59455219a4f5457692d50756330497a8c9f259638ec700838f179d4b569ff92d4a2133d8c3cd87a10f6a0fec1fc9109012a026404f90e51e620eac64591051866080c0fc8f05228637847eb8eaf1e56150a884c7a10f6a0fec6bd940322763d6c0fc8233220a442426e8f31009648c495b93450f723c1493791f504d6501a7a5d4170f46458c74787a11dd2398476353c9a82e1e8c8b18e8f0f423ba47638e61282e1e8c8b18e8f0f423e443da83fb2792137495b53c9a58e505c3d191631d1e3e443da83f50f6e1e2c6bd8ec721d63b24017879b1e164f242578f99016a02c489d8f4b22094f268b18d7b1d921ed476390eb005e1e6c7858e8b258e00dc837903d282e1e8c7c883f50f6e1e2c74787a120ca2be41fc89072792158492b8ccd0a76150c9fd849f092644cc73886db075639fc9008e14a793505c3d191631d1e1e847748aa514de291c01b89b123da46046bd8ec90f6a3b1c875802f0f363c2c49d93411c3e4aec6d58e17137227649e48dc3147e3be48588db3285a28e4756909f27ca42b48558efb214245dc74592c720de2f646048f9107ea45c45fb8d7d1f762e643db924f0f160fe44f092d724361eb45929455219a4f546268b1f267e342c36d86d12896513494391f69a173a2c3d08f670a7e39b43988d0b1d5e145c6c7944a9a17342c0558f789f77505c3d191631d1e1e847c887b507ea1edc3c58d7b1d923eec8e490650f5645b46e9869b1d2545b66bd8ec9282e1e8c8b18f910f6a0fd43db878b1d1e1e848b690650f560fec2b49285245a4ada832cee91d8e39849d74fbba2c63e443da94170f460fd43db878b1af63b2474787a11dd23b1c7dd87ab1cc24eba7ddd1631f221ed4a0b87a307ea1edc3c58d7b1d9245b474787a107f63eec37390649f773ee46bd926f09ba) (ReplayFast.packedGroup 6 0x2c9457c87ab06060c1c6c28d71252e36e48c093411dc2275c7798a3f147242f48588db315de2c1c5818b1f267e3fb485990a122ea371c6bd85710f5a0c145cc92cb27aa43348bd8b9d1c0e503c58c92131cf216b4250890718ee36ac4d894549b7b26e46de89b11f923d1495851b18f6a39a49c94cef8f6a3c546a08d7b0f42452467791b1216e0fd49c887b70e6a400c9808dd9234e1eac790903d1f7237aa85bc7b51e4a0c146a08f15236244a44f0914924361e848f691811af643c449d93411dc24e147f689d71fb6268c6778bf7148a0c1c181933d154a0c2459287ad173230249ca910f275e50b48758af9147a3be485d90a128be241c6d58dbd1b86274c51c8ead216e36cc9ef90b9146a4f948698c7d22ee3cc46b88f9b268e468c93c8d85009a1e6c28192071d32404c53790cd27aa32844d894351dce1edc8b8873526024e9c6be8dd91ece2f646a84ee7954a486c8f6918126823b844eb8fdb13461ed41838303267a36ac6de8dc314723ab485c93e513a64f7c51a90d314de43349ea8c4d281a50449cf8b1b06122c949c28a3d1df242dc6d990ad163e4cfc18293af15f21eac5cc8c091dce31a49a88d9720623f0c702823b189d4d46a078e07173a2fdc84d935127ce45fc8b38d7d17b24e9c7f94ca19e2a2a9452287b5221e50b48a4921b0f4247b48c08d7b1e4a0c146a091b121e224ec9a08ee113ae3f6c4d1830706061e9499e939519de4ebc3d5945f120e36ac6de8dc314723ab489489e121724f944e993df146a434c8758c7d23461e6c2818e9914de43349ea8c4d1ae2361418487ad240e404c7989347009a49e47cd8af9270a28f47f68ef92176428485b8db322ee2e64604803706c234ac0ce8ca118d2494411d808d1afe0c7405f919d25464864a124c6998d24372928cbf70f723f0c0479353017e467495193990dc24dc2650c37d05360e7263eca450f6a50b48a4921b0f423f6c8f691811af63504878893b2682268c1838303267a241c6d58dbd13a644a44f093df146a434c5528ee113ae370c51c8ead21724f949c28a3d1df242dc6d993af15f21eac8758309164a31f494b8aef160e2bac5818b1f267e32843cd85031d3248cc53790cd27aa2b9c57f8b1b281e49445378d7b0f6a0c243d683050f36481c3d592970f4a0b846c5890715f250b489489e121e224ec5fb914923da1e847ed8a45060e0c0c99e8aa5164a2e6460489b1286a369c9f390af173a02dc745930917b24dc48b38735260237648e84ca18f561ed48a4804f00f200bc9be4c2f8f560b8405f9279185e3284782914aa36333bc3d08f150f4a1ed47928303060e3e2c2df85c9236232746a09395275e1eac887913b05c21f44798908709ba4be289dcd7b2276167c7a4908f01d602f289dd2250f6a35eca0180c3227600bc83e4cef8f423c543d287b51e4a0c1c6778f1b24824e5488783e107ae343c7c585bf0b924d7ca13901b0f6e311c6f294032261343e3da8cef221e0f5c1f09395248245243d08f150f4a3c946a083090f5a43c4a2f8d0f0f561984373943f28ba339439a879b0f6e468c839831b19ae4fd48924d0f9e4a35ec3da8d411e2a33bc887945f07ae0f849ca92411e3645243d083090f5a43443cd8503240e343c74c84630cc21b9ca1f8ce528c2488c39a8e9f1e324492687cf251af61ed41828d411e2a33bc88783df28be0f5c1f0939524823c6c8a487a106063b442818e991a1e1cd43a887530f6e488c78c91251e1236d47a192850d3a0c6c6ea4f198f4a059c6f58f192752316ca0c52239af63ee40ce922324de168491280b6a8bf13743d24d0f8f6a3c9418487ad1e2a1e946bd8cef272a443c1f083df060a43c478d87a10a063a649038d0f28be46dc8098af9154a28ac8a4921b23da460449d93411dc24e1451e90ab148a3be485d90a114de42c46d9917713ae3f6c4d19241060e0c0c99e8b251732241c6d58dbd1b86274c51c8ead213e4f948568b1d267e4f64075806f1e62495c9128f49252e4ae44f08ffb15d64f7c8938b03146a05940b5816702da394c58c90d323f64044a0790cd1c0e4f545ce8ae715fe2c549f3902b173638248bf909d1d164d1464680971e0942768a48d411af6427411d8ed91e0a0e6c9029308a13b30248b88d2b213a41bc5ec8da2a7b31ed478a87a51af633bc9ca910f07c20f7c7928d4121e23c6c3d085031d320c243d692071a1e517c721924122920c1c1819275017a49cc05b906f185e4f643db8e271d1a31049c0853b1ff63ee46c69418a7b349e49ec8c49012e48a4782837d0735312693c87b51ae23e6c6249346a8bf35ec3da8f2506121eb490391491a820c1c18193351ae61da46c586e11e6235c47cd934724f2137405e8dd528be389c624c08d18924d540ba8ea49a1f35ec6878d111cf933be8a487a11e2a1e943da8f251a8235ec18487ad1eda10441fa91b10f6e43c439a8e9d0d021a14677943f0f560bc41ad83ef19461e6c9038e7f1cfb39f475b4ca38f6a01e401791a31946030a677d1490f4235ec3da83f50f6e3c946a087a523623db439a8e9d0d0a1a04183830306121eb43958e7f1cfa36142b88cef1cee35c48f182e319e64d147ab879b0a0640e278ac7b51a8235ec83b819f1e2a1e848a48e291e5240dc74a87b71a7a1cd47e78f6d2722416c8c5872b1cfe4614777518b8f42)) (q (ReplayFast.packedGroup 6 0xc1c1818f150f4a4cf45528b2517323b444838c77272636ac4d88a2b1c3642ac70f8efb13ae4e148508a3d1df242c46d98cc50d3a135c73f893b1b0a4ac42498e171ae2408c4dc9297204a4fc46e18aef147628d485a8ead21a6427c86693e527aa4b4c4f090c7218615a469f8bd928954b4e92491f1225230ec3bc857b227e512c3708bd8998b33bc3da8f25060631dc4d89393120e0c1492783071e2a4cf45528309164a1eb45cc8da91e8639ac1ca8cc517b22be41a9931925a635d47008d871aee484c9628ec3127547f63da8f2506121eb43d190790f364c346bd92070a060fe45238f6d1e2a33bc9778d411f7206740cc8ec3136247f48f8924923a6431c4f08181203e44a4a0994251b523d0c6398dc501d63e3a639c7b51af649e49a393d305c202dc93792291fae09ac1cd8c7307063dac895541383321e6c3d187b506121eb418383031af639fc3bc8d85092644fc6b88f8f18763f5c07580c719f2504c61750c78f6a0c1418487ad0f364c349c98a2b060e0c0c99e87a323da241c6d5921b230235ec761893b2682387c9c289d7240e29bc9278aa51a822c945cc8ed11de628fc77c90b11b663c9ca2a8a39219a3ab49ea909f27ca42b46268b1f267e431c34e8e7f1b0a4ac46b88ebb204636b405b941124de4a149cf86e717b22c6c9fc50c78f6a0c245928aa514de1e8c8f691812682387c9c289d71de628fc77c90b11b6628e4756909f27ca42b46268b1f267e3fb477d90a115e242d4182924f060e0c0c99e87ad17323d0c7358bd915f2512ca2692871c32431a8e9c4dd0f493c9e5528a6f0f46486c8f691810f6a0c14761893b2682387c4eb8ef300f628ac51c8ead213e4f949c28a3f1df242c46d98fed1df6428418487ad0f364c341818f31252e2bbc85a924f060e4cf46a08b25173236aca2a90cd27aa430c69f944b17b21b847a18f2723a5430e53787a3243646049a08e1f270a275c7798a3f1df242c46d98a391d5a427c9f290ad1b56515486693d5189a2c7c99f929d1aee503494394111b5a4e7c58d90c3281e4f9c703902b173a409a8fecaa514de291c3d1921b136247b48c087b5060a35ec761893b2682387c9c28fed1df642844eb83090f5a1e6c98692070a06493c1838303267a35045928b990cc2199432d8af9120e4e4c6d58a2b1c2e28f44dc8ef91b8642c451c8db31d5a45dc84f93e5215a371c6818dc501d63cc494b8aeb16062c7c99f8f8f13c251548fe90cd27aa2b9c57f8b1b281e381c5ce8e0d173640ac9f38b151b4e484c6634f8f9f721e8c6bd81771ce23e3c8ac4d03954a1ed418283090f5a1e6c9868665272628ac90d89b123da46046bd8fb91d8624ec9a08e1f13ae0c1c181933d120e36ac70b89b91b8628e4756909f27ca196c8ce850325de2c945cc8ed1016e3a2c937928520aa150c36886db17b2340c4f08181265e44cc3498f611aa6036498e4d038cc22be48c093411c3e4e147f68efb214228f477c90b11b6645dc33289071b561e6c281924f28aa43349ea944b1dea340c8db943b20714c3698687aaa0f31ed41fc8f251e2a33bc9778d41009e01e49c390791f7206747618f6103f2080c103905121821eac3738ce5251a44fc736877922aa44a47578141030943063da8ec3234601e4183830305c243029c3d19d0cc219949c350799e2a1e9403c804f1e4a1ed467792ef1a8241e43d586e709ae339489f8f610ef244a483d50798f4a135c01780790f6a468c170928b017d3b5e3da8f6d0f6e3c543d28f251a8235ec18487ad060e3b5c2e284dd09ae37ac7dc90790e56481c32f8d4f275e48cc3cd91f10f56013c7d49211005e3d84105914d016e0b846e050799af61ed47928d411e2a1edc76b87a50b8a37ac7dc92c7208e3d4c7b68cef25de39fc74e8e6d20f248dc0fd8f5aa46f1ed46a08f150f4a1edc2e28f6d1af63b5c6f58fb9258e411c91b856909ae3ebc02780791f523d840c184c5253605048a6903d1c921eac33091f09f5f35ec7a990790aea3fec3da8f6d1e4a350478a87a50f6e171476b8deb1f724b1c8238e7f1d3a39b47d792370ad2157c26a84df09ae137467792ef06121eb41818ed10f3644348ce86610d321d3c3a587ab246631dc81e80bf06e63c841c28e8b1bf2363c2f8853f232e3abc66e824522aa36ec93e8c531ec144368f8910ca0f31ed47928d411e2a1e943db85c51eda3b5c6f58fb9258e411c73f8e9d246e135c26e8cef25de0c243d68ff520f23b542628f61009e4bb43cd50799cda07ec1028f54a08f1ed47b68d7b0aee30ec8238493041641e27a9c7b51eda30248b88bf71afa1edc78a87a51a8235ec39a85c91ea63a743408e7f0ae2400c75c90410d26350c6eb8d230a6216b2801c7b51e4a35ec80187ab06060c1c6c28d71252e3c546a087a50b9243c449d8af90e6a376462089e11fb6493c67792ef267a2a943d18a6f23da486c8c093411dc2268c4eb8ef3236228ac51c8dbd13a64f7c51a90bf213e4f945758b0322ea30c44838c771b5626c4a2a93dd278130c678a945ea7831ed41848b2515f21eac18183071b0a35c494b8db923024d0477089d71de628fc51c90bd216236cc5778b07163e4cfc75d8d7b0ae20c14927933d0f5a2e6458d940f1c0e2e747068b9b20564f9c58a93c12426433c73c85ad0942241c77692b100f230c28bac7b50612) (ReplayFast.packedGroup 6 0x15b43d092ef21b148563da8d7b21d645a490a9132a4b7496c0cf93bca4b7496c3da8f912836489ca2b8da91e8649043d9937519dd4906920835b1db20e6aa2bd25b1f22340ca2b92411db2392c3c887b51f22340c92d945724823b6421c935d244e0bc4a0d87a123661e8c8878d7b284a4dd44108fe702ca311c7a493c4988f1ed418380c701d63e6c62380bf198248a27f3c7b524823b6421c82f123661e8c7c883071fce3e548ab8e3d018e03ac7e68c47198202fc0cc92289db31e8c7c883751db2394c62c939b27ed515ea0d87b326ea33ba913d41b0f421ed491387ad1f220c1468183071da2443c8b48d7b0f5639aca2b87b321fe1e5c90386611c8a4af434e54578f6a4904913910f285a496c4f0941b148a3e443d58e6b0f420c145cc8d031da235ec875916928ae395476c901b26ba1e446728661283939563d18cb918b23952a2bcaa514de1e8c90d8db9147a3be48588db3215642cc8508af722ee1eb43d585e723da46046bd8b2518123ee40ce89b128ae140c7858fdb261a118c946893b27762fe429d85130a324d044eb90e913463bcc909919f137228e423789d31d5a4f7c84f8a3527ca434c85690cd27aa313486b8aff201e2b9aa0dc7b5244e1eb47c883071dbe35eca0d92211f7206740cc81a30a064b9c3da92271f22340c1838edf283633043d192ef2766487c96e91b324b6443c8b48ebb25721ecc75e8797275d33061be831708714ece08693b29d7b1ed46bd90eb0f7248a41398ebd198237dc1db918f1be6013c00b801122b638ba95cc7b51f224bbc68192411db210e418b8319257146ce3d1816b01a6455a95cd2b90f714b9e3d5930d08c64b9c8d952b985c648a426e8f9725713f360fe8fcca4431ed490f8f91060e3b7ca0d925b1a0635ec88790eb22d23984910943d22663fec7588f471c5603b40c18cc31db250e46fb8439076e3264648919121be02dc00a93cea4431ed46bd920d1036060c91080ed1ff63d1a92dc7b5244e1eb47c88d7b221e43ac8b4850b0ac211ec92b910720d63ac48998499093e3fec92d81151d2239fc7ad87a320864dcc6f2944127a605940bb934f0e123b8c6d49425233a4ef4a0e86610f564b9405b4f5b9956067c9de4e918f6a35ec285910f21d645a48998f91220e12646818e451d221e849778f5a9d2335ec3da8f91022a443c875916922663fec7589257060e3a447a48e1d214d496e62e819f2779421e1e683bd19de1eca681cd030a0635ea681cd7b0f6a443c875916922663fec835943d1a061ecc3cb8e6d1d423e6418381152126421c74c925b0f41340e1eb8fb32839489e3da8309082d3c560888f149c7b1ed476f8e3d1f2140863da92ef245d35066a09395275e1eac3da8f251e2a33bc9779021245d508626e87a4991f3c943da8cef25de44a43cd87b51e4a3c5467792ef22520c0c7a9910f191e196c332919d14de35046bd9395275e2be43d590eb181245c45fb8d7d0f6e140c785893b28423ee49138a471a0603ac92b922513c23fec6d6816d224d340e3da8303191e199432f865b1f724bbc894919d1af643ac18487ad1a0602dc745926f28c21b6c6b9876b1aa644ca913cd7b0a061ed433287a5275e1eac3db83090f5a0c0c39a85c9244e376491f86990a2615bc75585aca8431ed46bd8f53272a3c543d2910f21d63c2c49d85031e4a33bc97791291a824ebc57c87ab181245c45fb8d7d0f6e0c243d694211966291c39a85c9244e3d9c9c18ce89d5748947559452a25301e49c354219e2a3504a10912899671ed41818c8f0cb619948ce8d7b21d60c1c4f08dad196632ec8ca8cb6a8431ed46bd93951e2a1e9488790eb1e16140c332919d1f16175c919942124f202dc7f38f47005649bc0b280c71e0a41827a9cc0922e22fdc6be87b71e4a3c543d287b519de4bbc1838303267a2a941828d411af60c2459287ad17323b442088f53148e3b5c3d18a6f23da486c1fc90790f36140c903930d23fa386c8ce86610cca196c57c890718ee4e4c9158dab136228ac70f90ab13ae4e1477d8a3d21423be48588db322ee1a6426b84df09aa24ec70b89b91b86274c51c8ead213e4f948568dad13c21584894847b23564ac4a268ef71c42433c81193f124ba493c6268aed163e4cfc9cf8b1b281e381c5ce909b27d649b284dc66115f22c5484d91b723f2365ca1d8cdb15bd513679287b5289a477498c8d271b1e155c6a29280a5631eb43cd847b25624a1c70290991ae610ec6898fb5225e1c14385844120aa46d26d6caa514de1ed418283090f5a1e6c986939314561e8c90d830318ee26c4183933d120e35ec903922b1c3e4e1451e8ef9216236cc4eb91ed1b56385c4dc8dc314723ab484f93e5215a42ac77d90a122ee493c9778b251732515486693d5189a2c7c99f8dad1ae646dc9988b19281e381c5ce8e0d17363bd48158d8f27ce4c649564ef5954a29bc86693d50f6a0c145cc924f06122c948558efb214245dc99890ad189a2c7c99f8aed060e0c0c3d2933d0f4647b44838dab0f5a1e6c986921b1af63bd45ec86e1238a15a48bf926f21aa02fca088f2723ba50326d6c7a3243629bc6c292b11ae2408c6d6929728224e7c6cb8b1b22c638ca70dc7b50f460fe478a87a509ba35ec3da8f25060a350492491f106121eb43cd930d240e140c3d191ed2302486c537924f19de)))) (q (q (ReplayFast.packedGroup 6 0x425c9ba830722920fcc37092851f8a311292ac7b51dfa0fd482692591e4a4a2c963937522924bbc373853b1d16118c3cd8079018141363da8efd1e4a4dd46bd872b0e521e9418487ad060e0fd43d183f11eda15842b4931f259a4c343cd85d7009e3984826925522994b363d28efd0f6a0fd48a4903d08523fcc7f89288a66346146bd50b3a4b226c43da8efd07ea1e8c79283071af61caca18918112764d0470f90291fda425c9ba941f0e52317455287a507e645247ba841106123b4453683f11eda28f485990a126622be457b92cd0dce39ac67284dd09be13544838dab1c2e26e44ec93bf147242f48588db315de42d48db92c727da15842b4855f0bae40f46ad879b1fee3e8c8454d5b8f5a118c2f3853f0c0e34346ad8ce30f7611bc8cf53ed8dce4fb48a451b7954a29b44d891812682387c8148a3d0f46241c6d58e17137227649df8a39217a42c46d98fed216642849668aef216a1b9c6bd91491f7249bc8db93eda7da14ec98c8463215146de6bd920d0a064c4c3cd8079016e09fc8805331954a1ed477e83f514da49644d887a31e4a0c1c6bd872b2862460449d93411c3e40a47f68a3d2166428484b9375283e1ca43d28c5d07e645247ba83090f5a4cc45888b0f236e484c8f5860d253a268c4dc89d9277e28e485e90b11b6645dc6b98fb923e637ac9f685c30b82137c906850309e24c4c93887bb0f3639d429080791cc2461c29e80b708ba3d7c9334d73954a1ed477e83f514da49644d887a31e4a0c1c6bd872b286246049a08e1f20523fb451e90b32142268c4dc89d9277e28e485e90b11b6645dc84b8305283e1ca48a483f31eea0c243d68b99258e4fb43d2855f0ace15849638aa523024d0470f90291fda28f485990a1134626e44ec93bf147242f48588db322ee35ec26e84d50bae241c3dd90471b5635cca069365204a4f7c51a90bf213e4f945758b0326a64f5486690d3148e15b4990873d28554fb65528a6d136246049a08e1f205228f43d189a3137227649df8a39217a42c46d98c5d0f4a1ed47928309164a1eb41828b9922923ae46f5928b148e170c2e084df120e3ab46d5909f281a4f948128af127be28d486990cd27da4f548f790ef1fe30d6c9b04ccd99b21502998c7b51dfa0fd43d192591e4a0c1c6bd872b286224ec9ba8305283e1ca462e8aa50f4a0fcc8a48f7506122c945cc89b114da4cc466687a30f6a0c1ca18918112764d041848b250f5a0c145cc8a6d1eda35ec986879b09ba398448392551b563fc452393d0a66346049a08aa51f7247cc75c8907148e40866d593d0999b1ed477e83f50f46496479283071af61caca18918112764d049ba8305283e1ca43d28aa507e645247ba8309164a2e644d88a6d258e13744838dab27a2291c6669020a12f4dd484b53d19c3e40a47f68a3d2166428470b89b913b24efc51c90bd216236cc8bb8ead213e4f449f2940d266247749ea93e328aa433284bc7b51e4a3bf41fa9149233a199484b83f3060e49aa84bcefd0f6a496479283050cc21eac3d290970ad23ee481e84291fe6107c213842506fe0fd453689b107e645241838f750cbe1994483865b2456387c73489e120523fb49c98a2b147a42cc6bd92ef22521e6c28187a31d4e36aca0f8af9233a2a941848b250f5a2e646e280eb01e603c49198ccd1e623fd49d68d7f12763edc0c1875b2512291c8958ffb0aee385c9d5936b197e4c7c77c8273266a26e41ca8ef321623c148db8a3918723ab4702902327a1425e6bd92590f6a3c943d28efd07ea452497791290f36140c33087ab0cca4e4c32d919d18ba0c243d68ed10f463db475c8deb1f16170c2e084df0d26425c05b92331fea374482a85770b62116c99a8f8d2259425e281926f1d161d5c36d9133212e354c2d8931c9cd31ed492c8f250cc21eac332919d1dfa0fd48a487a525de31746bd83090f5a1e8c2b084fb2222458408a8f8b22524e4c3cd847b21b6374405f926f1d161d5c36d8d53226537463da92591e4a3bf41fa914925de35ec1f98dc524663cc47fa93ad0eae0f347fd8dd0a4b31ed477e83f5229249647348d7b07e606748dc941d18ba4ef408a8ec3251631dc3d586611f323b1c76490eb25523cd492b8e9709f630cc7628f329f3350743da830925de1eb47cc930d0f3539a63da8efd07ea452492c91b9277a50747a2879b07e639a49ba8c770f561b9c3d5936d22d2460c98687aca77b0d749b0511198ba4442730c079009e3d82888c7a50ac237aa77ecefd18f21e949ba910f22d244448a492331cc23504a0e51119dfa31e49ba823519de5072617c7b5060e0c0c7cd80eb185d3bf677e87a502223bf488887a4a22b44543d94efd9dfa067c9de4efda6ea507477e93951dbe340c3cd90d90f4642448208c5d00f24e1c67792a925ba39849b18f590f561b840178ebb190a47cc05b4efda0825074681879b00f235ec77e935aa0831ed4a0e8f9125de4dd467750d98f6a35ec86c910f1f224e5487592ef0f42410474c50d99eae340c86c90ca9eaf067c9de50cba1961e6a77ec5611df9432e62e941d00f2432c01787ab0dce13749ba8f572546443a865cd7b0f6a443c9ca90eb21964dd40604f9980f200b49add28b022a030286ccd030f3635ec7d990d91bce3174a0e8079272a4ebc9ad8f991c71340e6bd87b5221e3e44681925b242a) (q (ReplayFast.packedGroup 6 0x48bc63d926b0f5635c47c38d851cfe178c8cf8dbb1ec24f2c0c352959a7634dc3da8f251e2a1ecc7d990370222450483b83090f5a0c1c77e87b7252a42543d08ee90f463a6c86d876d252643cc8a684dd193542563da8f2506121eb478a8111252a4d647d9903720ee3b4477e87b7212a146c28c93ef1eae359c7e98d6b1f6239b434492471f1a1eac239938aa7df34ec69b8efd0f6e35ec3d1856d27dd3d5e3da8f2506121eb438287b302224a549ac914120ee0c1c7688f571cae1eac7ea90f308fa37bc8b58f9a9eaf137494950958f66150c94687ab248e434473681e3212931e68c28d7a9fff4c347ff4e59809e39626e5cdcb0f553bf677e941d18f23eca77ecefd18f23d5a77ec7b51e4a0c243d68efd07ea45241f887a51bce44547dc925926c23fc48ea930d1979496677e87b524b23c9488a8fb9258e1e942b48de713c24cc46bd8c5d212e3b0c49d8aa507e60fd48a483071eea0c2459287ad060a2e644d88a6d0f4630245fb91f11eb24ebc7508fd71f4e1eac57c84dd190a4dd42eb8429084a4e4c483879b208e4dc45c58a2b264e3a647089207148e50c47409020a22b1ed477e83f51af64cc49198f2518ba3b0c8a492ef060e0fcc08a928b1c3e4ebc88a87ab241a140c96393131bd21e6c7b0802f18963aec05f51158f6a3bf41f983f5229249647928307266248cc08a928b1c3e425c88a8eb89c3f1e949b083e318f63c0a75ccaa50f6a3bf41fa87a31af6317475c8a4714da379c4f0925913620fcc8a48f25060e3dd4182928b120e384470f90291fda3bec85087a51bd617147f981152662425c761893b06122c943d68b9918122fdc8f88f59275e35f49f186e10f562be498f89d727263bcc5159133264e28fc51c85b11cea3be47568921242642c484f8dab1b664f949e8945522ee42b495f941f219a481c9ea916f189a3bb46b690d69bcf1ed477e83f50f4649643d28d7b266248cc84b8f2522924bbc62e83090f5a0fcc2b084fb251604546f3911523e23d649d78fd70dc21eac9c9932921b636ec23d90f30f36490c67d80bf18863aea998cec3266228ac3da92591dfa3c9484b93751af61cac1fa91490f4a4bbc62e83090f5a0c1c3d183f3209a42cc4f0856109f632ac88891612516379c8f792550dce39ac672928d1f5a3f1489f900d257a34843cd8e8b19b2480c6ff8079009e39847fb9100a4ab49546bd9259266228ac82690b313c213ec84b87a50ac231743da8efd1e4a4dd46f391ef154a0fd453689b10f460c1c3959431230224ec9a08e1f266e4e1451e9161148e3be48588db313ae0fcc8a48f752516241c6d58e1713724efc51c8ead213e4f9485690ab1df6428457890b51b8e274c88885c1060a135426f941f0e520c2459287ad17323b443d58af9250a4bcc8fc933325394bce6bd925909f64bcc666900ca5e72be43d58d7b24b213ec3da8efd07ea1e8c99b83f322923c941838f7506122c943d68305173210444d88a6d1fae4bcc4cd854322f2116c909879b1aee33ec6c3908aa4ab2a943da8efd07ea29b49988a2b24b226c43d18f25060e35ec3959431230224ec9a08e1f209a42cc4f09337270a28f462e87a50ac245845238ef9216236cc4eb83f322923dd494589071b56385c4dc93bf14723ab484f93e5215a42ac77d90a115e242d46e389d3222217047c5830509aa137c655909726ea507c3948ed10332060492a94431b520e4c1c7942522a6421c71b8f311ae21b9c7b080c5019a1eac8fc8d791e09510e9988a2b209a42cc4f0817f030235ec92c84fb212e1e942b08c5d0f6a3bf479293751bce47bc55283f514da26c43d183070e5650c48c0893b2682387c99b9385147a45845238ef9216236cc4eb83f322923dd494589071b56385c4dc93bf14723ab484f93e5215a42ac77d90a115e242d46e389d32222170426a84df1956507c39492ef06121eb4a21869523821b9c9468fad227e40343cd8d211d16336403c8e611bfe440605f91011ebe1d1c904827f1ae246648908c931a1a37f28e0cd7b24b213ec3da8efd07ea1e8c99b83f322923c941838f7506122c943d68305173226c453687ab15f247e48e0900d25e6150a8fccaf90f5635ec92c84fb0f6a3bf41f983f522923c941838f7506122c943d68305173210444d88a6d0f4647e494e8e25237d4bce57c92f30f55510e3da8efd07ea1e8c9988a2b209a42cc4f0933724b226c449d8f25060e35ec395943123024d041f991491eea31743d285612516241c6d58e171372274c8b08a472222170418284d509be13eca0f8729212e2a941848b250f5a2e647688a6d0d3a339431887ab15f24a748e0900d0a864bce2918515133239d49099178a38349643da8efd07e60fd48a48f25060e3dd41848b250f5a0c145cc8411136229b466c845b133615043cd91792382484c979529da66e47e43dd917908e2436c94e5153a2a60e6c95e94429bcf1e948888f8b251635ec27d87b51e4a3bf41fa914925de1e8c9b083e31bce3fd405e504d9af61cac84b87b51e4a3bf41fa91490f4a4bbc62e87a307e241347dc8c571d7237ac2e28ff324aa4c7c94483bf26c249ec77252558f6a3c941838efd07ea45243708f4307223f14a1292bd22a53fc67f887a4a09b413492a87ab250a4c7c96652858f561e943da8f2518ba35ec77e83f50f4637ac7c5928b1d72) (ReplayFast.packedGroup 6 0x43ac8b483d51d1214343858eb10f5a0c24088917d1ff93a263d983c5267a50743da8d3d034e4c5c8a283d51cda0e7c6bd90eb22d23bf43db87a31bda4ed47448c71226e4cb48a38e8d1eda1a147c8932f06061e6c6b8940b1ef544de99e941d1dfa1edc3c881112349451699e941d0f661ed469e81a71dfa1edc3d18ded06ba4ed46bd911725f63e7c95a8e6d265a47344169144a55f3e6ca0e87b50f6634f499e81a70222444c2ef8fb3206e0d749da8efd0f6e35ec88b92af25f64ad40f1913720a63f1a7cdc7b50f66507469e933d034e044488984dd09ae177c90e8d7b09f60d7474491692772495c74c8ffb1a361e8c7cd8c89242e10440bd9126a67b3bf43db933d0f224dd4983533da67a50749ba87b5267a1e9489492db1dfa1edc6bd8cef1fe21eac986866109ae1e6c03c8e591da20c0c1838ce509ba1a046f593670e56387c9d74deba2524cf47f887ab25b61e9433084d71bd61584986879b1cb2137448387b51f723e8c0278183028247ec2eb807925e22c946728307060632b45158fa91cc224ec3738af719de4b1c4f0856917b22e6477e87b7249e35ec55289b122e236148358d710e5231ec961925f24c244fc9448a470eea380480282091c313fc6677933d1dfa3fc47a99395246635026f5d33d1dfa1edc3da8deb0f463d8c515942d00f6323c75181ab1d6a39c409e812d25a235d466792ef1e493d8e9ba933d1ec637ac3d18ec3238e4cf489490391ec632a487e8cb10db61ed48288deb0f4647b46bd87a51d8624ec96d8b991dfa1edc9278aa513621e6c7eb910f272a40548758d87196a32ec825911128be48fc4f093fe99634cf46478ca90dc22f6436d90391ec63bf48b887b718124dd487e8cb11b0e47447008d7d1fe22fda87ecc8f1bd61e8c87e8fd78f6a3c9418383031fae323c77e84111ea60bc41f791d3078a3c0a658d33d1bd63d8c3da8c8f19521b845ec8f2526ea32c418387a31dfa3e6c80a84111ea6376c1e290a2a02b4cf47b187b51e4a37ac3d18c8f19521b847eb903920a240546bd8ec3221e4e548758c2f26e644ca617d10f01a6031c07687a51f1608c4888945f185e06149148cc324fd32c677e9171181232c465c91fb1c0235f47f88bf6995340e48288f6319521e6c7a08d7b24de3bf495b82f125464dd47a9910ea56f323c3da8f2506064dd495b4ca9a67a3d8c6f587a31d86471a80ad33d1bd61e8c6bd8ec30dce40548e3879a9ec74cf43d28ec3207244a43d5930d0dce1e6c03c937509ba3d8c7309051195140e699e87a5225240e43d584dd26ea4c343cd80791bd61e8c76187b51cc2468c1038c8f272a31ec9d751c78f4a00bc03c87b526ea13748e391a2a07340e499e93750f6a00bc03c8deb0f463b0c8d182e1284202da647d37519dd40e699e8deb0f463bf43da90390cca3c941819375191e33bc977919d1af61d6c3ae875324de3e5c7b75039a0724cf43d284dd26ea1ed47ff8deb1af626c477e91710f6e30247928cef284a3d0c6d48cf917ee47c47a98d7d221e4e54954900b072a291c96790c699f34dd47f88ceea07335ec894933d0f36481c2818efd0f6e39fc2499375207233e461d50398f4a35ec3cd8503240e3bf43db8e7f0926137481c8e8b1e4a4c3c67751298f6a1eb41848f249bd71e9477e87b70b8a37aa7ffcd7b267a1e9477e87b70f6a3ffc281879b00f2013c9638fb9283a3b0c9ba84dd1e663ad46f587a10b8a4bbc3d19129234631ec92452db8f6a0c1496d4fff9e4a4cf43d284dd26ea3ffc6c88efd0f6e5074368873126c2175c2e4853b0f423a2c9875361a83a3c949ba8efd222237ac7dc8cef26c244fc7b38c8ea6c350743da830706061e9426e93751c3e4d8407890f49fff1e9477e87b70f6a1e8c8a4941d26ea137436887311e4a0c2418183070f5a3d9c70f8ff11ffd3d9e77e8f671dae4e52987c7b506120c0c97787ad256e03049878ffe9bb7376c3da4f158f6a0c14792533d82224cf47dc85db22254cf699e87b51e2a3c940888e670f423ba4977907709ba4a4a83bc7b50f663ecc81b8111228241dc98280c10f563a2c946853b21d24ce467f93b925f5399e99e81111e2a1ecc8a090771e4a399c98287ab251a144c735530582221ed43d98d3d228241dc7928fb3060e0c0c6bd9305248e4344178835b245e45a48758e3f23fe1e6c6158c5522923c2c10d92791e0a3c3a735c7b506121eb4182830706063b4477e87b71af639ac94790e90a763a2c93a907526fe325c3cd919d1f0e35c43408d85254a438c2688e609ccf1ed43d98fb3206e41dc77e87b71af612bc73391db260a445c95787ab03c6390c8e7533d8f6a3c941828f150f6604448a0907706060c1c99e83091da226c494a93691dd21e847ed89e1243636e49dd89d71de628fc7f687b502221ecc7748a451df242ec3d091ed230235ec69e9293033e34ec69b8d3f1f6640dc5ec8c091dfa45c45fc8d7d0f6e493c59287ad173249ac53790b11b2a13746d78907127636ac9a093db1c2e503484f89b9204a42946cf93df205e28dc86990cd1b3a2bc485a944b218a38847758a2b285a3c6c68e8e23230a4c140f9879b21321eac6a4844324c949ae3da8d7b03f615b49dc910ea6d31ed40889293033e0c243d693691f6640dc18383031da245249778efd0f6e1e8c3b691491a7634dc3d684dd09ae))) (q (q (ReplayFast.packedGroup 6 0x4a2e945914918f24cf43da8d7b26021eb41848ec91a561e940cd9276a6034c046bd928b272a34ac3958efd0f6e1e842e4903d0cc2502c3c487350f6a3c94181830719ca39fc6c285711cee35c49ba8efd0f6e1cd405c82e30dce44fa980c4dd272b4cf43d2819b222540f699e903d0f4a066c889503d8f5640f46bd928b1a561ca477e87b70f4217243c4873522921ed49ca9301234d40f677e87b70f124a2c3d087351af631e499e8f45033a1e6c81e920726961ca463a908d0b923cfc92287171cf1423699e819d22254d2e945933d1a561e94088934a9a573bf43db87890f424cf42e48d2aa8174cf4a0587ad211a36a431986370f561f54737540b8f6a0c24792508da67a423401b87aaa11b198499e86e72119444e3d2811122254a2e792928b267a31e43da830906061eb47a2879b26ea502c63b930ca517067499e4c7998f21e9477e87b72516045488885c90f424ef48b4925725de3c929decefd0f6e31e43d291110b921e8408a933d283a443c9de8f5298f331e499e81a7022213748894c7998f21eac99e81a70f6a36dc77e87b70222442c8898c611b8a4d8c8c193250f5a1e4426b863321d6452477892e91da20c1ca128f83192e4df46b88dbb1b0a43b468b8e7ea5d34ba475950eba6c631846e2811125de3b1a9b1cc611b8a04449b191491e4a4bbe6db933d0f6a3b4418492ef1f0603029b1d33d034e4d8c3d9835d0f6a31e43d58db70222444c63091691af643ac66f83a122663c7426b8efd0f6e1e446e28d1b21064d1c90b80551da23f72899d33d0f660d743da8d3d1af6442c8998f0d1b8a044405b907f280638c47a6803303c245247669279043639cc9da5363a6c60f848395363a67a069c08891130f2e45a463c87ab20e646749b15073a67a0444839935898c31ed46bd8c6119be476a630d33d1af6460c3d68c61005a1e6c2858fc098c331e43d587b523064cf40d38111222636dc26b8ec718c20c0c18392ab0f3601e49bf8e60a64b4cf48ce8661264931e699e81a70f6a3bf43db8d7b18f2467481a8cdf0222442c01b9113206e02dc3c88dc524ae476c3498df10e9631d474e4c7998f240d699e81a7022213748894c79a67a044463c87b3206a39346ef4c79a67a069c3da81112226135c77e87b70f22442c81b8d7b06c213ec01b8f25060631e463b8da91e86452498a914126f931e699e81111dfa1edc3da8d7b0606509463b87a11a561cd43958c791ddd36de99e8db726ea46926dbcdb71956177ca0e4db79af632aca0e87b50f6634f499e93b51b6e0e3c9ba91131c5240dc1c68efd0f6e135ca058c6d25f64ad48a291171f963ba47368e431e4131b66bd8cab283a1ed43d98d3d267a4ed46db84fb1c5231b463792af22d23e6c9dc92570f423fec78694231866053c9778e891e4532ae08a933d1dfa1edc3da8d7b19561e8439a8c411d863e2c2e48fb31a7a48f474c921d22d21cac80b875b09f63cf4777869c9f671ed477e87b719561e846bd8c411f163ecc6ae85c90e6a3b0c8a492af25ee4e64395939518ea4e4474e8d571ddf3bbc73f4f8ba34a4cf2761cefd0f121eda655ccab1dd21e943cb8cab267a4abc0a78efd0f6e1ed46bd87a522223b0c7c585c925164ef47289169272a3b247cf83fb060e4bbc63b8da11da63c043d58ffb037a46ec6b892991fea424a655cefd0f6e1e8c655933d1bda4692957d33d1dfa1edc3da8d7b255e45f43d291110f2e3b0c2e485cd0b9e4a2c08a87a1277a39448b4872b272a3b247cf92a1235a4bbc63b8da10f5646ec6728d27253239fc2bd8ff51f3a0302728cefd0f6e17143d185c90f421e5c08a8f8b267a1ed492b90831ca250a475087ab1cda1de46728ec71f2244148d782031bc23d547c983ab211145f6957917d0f424dd46f691a5267937b66f6879702223ecc77492f7206e473492b8d4f0f461ed46bd920b26523a6c3828f9f1abe453427d87ad23b613347c2520ba67a39449054d4fa67a3bf43db8d4f0e62467425a92c11b95473699e8efd0f6e1ed46bd91690e521cac63a8ec91f3e473497787311b42353489f4deda67a3bf43db87b51af634f49da8db7034e31bc98b87a31bda446c3cb81111f6613ec90e8c6d044a3ac48b487290e9a31d47cf8fc71e5e4732758d33d1dfa1edc3da8d7b24ae44cc7589107284615d493984d10f5630cc18492ef0f5a36843858705262235da88dd33d26ea46928bed33d1dfa1edc0d3917d206e172488d517da55e45f474193751d334cf43da8d3d034e3bf46bd91130f2e13ec90e8e990f463ba46954e83a67a1ed469e81a7276a48f477e87b70e6a35ec8b487290eaa1cac80b875b272a31d479e869d26ea1a0473f8e292226176474185711b624c5c7978ddca2fb3bf43db92af0e6a4cf43da8d7b22fa04447d9903727321ca4395939518ea3b241818789248a3a740d39113262e31dc349939d0f554e66088933d1dfa1edc0d391132732495c728517da67a13749ba91a4a55f4cf4a0e81a728163bf43db87b30f6a4cf4a0e8d3d034e4abc3d09317228a0e7c9da87a306ba3a247a6919d22fa31c48b48db718de35ec0888fb309f60bc492b9113284631b411284d709aa1eac2ef8d8118660c2497787ad0182207c7cec02d1f3930ce6198f33187a1ee28bec7b50e161eb41848f249d131ed46bd933d283a1ecc0d39317228a) (ReplayFast.packedGroup 3 0x3fec2b685711bf633247a69247233a1eac26b85e71dfa34947c84efd9dfa1edc3da8d7b1da250943408e7f093e4a9a6fdcc79267a06743da8dfb1ca6319c1fc9418a62f044499e8c79278635ec94587b3033a0d747a2879b262e37c49e2919d1e9a0784a01932aa78b444c99e819d262e37c48b487a3022213749e24df1a67a31e49e1928b0f661ed41ae819d1be2460c763910f25f6445c18191891d0d4f1694587b318f24cf43da8ecd1b523d143cd93011dfa1edc6bd93c50aee3c947688309060650943d68c771cfe1eac24f8e12a2274cf40ce9112a6034c0499e819b1dfa1edc3c89112a6033bf43db87910f49)) (q (ReplayFast.packedGroup 2 0x3c5626b928b8f3a1ed494587b31e2a34f4a0e4f15a516507478a933d27864c5c8a48c7922d23d1263ccc79267a06743da928b0f660d741cc910f222e0fe40fa8cc924993d1699e8c791e8a1e6c90a928b0f661ed41cf8c79267a067488993c3262e452480c87ad0f4235ec7668da906ba0e647a2879b2602) (ReplayFast.packedGroup 0 0x9458daf1e294a2e0cf8f159e2a1e926d7cdaf2515))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000200000000110002020000000100021000000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000200000000110002020000000100021000000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000200000000110002020000000100021000000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 108, 113, 128, 161, 169, 184, 188, 225, 252] 0x1000000200000000110002020000000100021000000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ false
    have hv : Q7.OrbitH7.ext p d 80 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
