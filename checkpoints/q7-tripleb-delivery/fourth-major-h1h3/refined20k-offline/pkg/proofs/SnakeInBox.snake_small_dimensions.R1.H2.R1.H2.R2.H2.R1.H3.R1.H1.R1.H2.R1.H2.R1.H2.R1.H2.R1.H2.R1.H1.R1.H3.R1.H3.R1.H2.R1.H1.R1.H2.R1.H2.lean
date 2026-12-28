import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c434831) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021f43d83d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x85)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x15787e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1a432825) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c51863)) (.fork (leaf 0x1722844c889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c456891) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1538f6)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xd619431823) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4578ad) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d8af)) (.fork (leaf 0xde1a433827) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ea39452865)) (.fork (leaf 0x17627c4d893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc3582f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xda19416825)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x176ee65ca)) (leaf 0x17a2ec5589b)) (.fork (leaf 0x1021842e821) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13a2644a893) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61dc39863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433829) (leaf 0xb6565234))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae34c63897)) (.fork (leaf 0x20220430841) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc4782f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2b9)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca19422825) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2744d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17a2b45582d) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f636c6589b)) (.fork (leaf 0x11518d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1558fa)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c457891) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x110a1f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16629451883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16224447889) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x102159) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x173ee02a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x10815f) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0x123896))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x4f01e)) (.fork (leaf 0x15e29c4782f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x18ff1862e)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da39471865)) (.fork (leaf 0x13e2744d893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d42a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45582b) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d234464889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1548f8)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846c8a1)) (.fork (leaf 0x10e195) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15229c52889) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61bc3686b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19226444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622bc5588f) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114a27)) (.fork (leaf 0x1822844e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1528f4)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xce19431843) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x124898))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1161a5) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xb8569236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x73066)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x63e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1b62744d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635469893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x102145) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2c45682d) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1141b3) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(finish h)⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15687c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1c61cc35863) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e639471863)) (.fork (leaf 0x1422644b889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac2582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2444688b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x19222424809)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023045e8a1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3a473867)) (.fork (leaf 0x1ba2744d895) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c43786d) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1c629c51883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a224446889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45a839) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x172ede2a0)) (leaf 0x17e2f45d89b)) (.fork (leaf 0x10115f) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625449883) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be344678c7)) (.fork (leaf 0xee1d439863) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ce38c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x87)) (.fork (leaf 0x1de2fc578a7) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x18bf102ae)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd219422825) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1131e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e6f52a6)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xe619431843) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023846f8d1)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19224444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x640a813024043084)) (.fork (leaf 0x1e22c4578ad) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1822fc5789f)) (.fork (leaf 0xee1a433827) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4d88b) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e899) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xea1941a825)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1776e75cc)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xd619c32863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x16a2744a893) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433849) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x14622c41803) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6b056)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2bd)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239462865)) (.fork (leaf 0x1b62744d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622b45282d) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b6334658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(start h 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1857032aa)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c234467891)) (.fork (leaf 0xf21d439835) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x1e22c457831) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ba35462855)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc4782f) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63d479873)) (.fork (leaf 0x15629c51883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c23746689d)) (.fork (leaf 0x14224446889) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 60 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1518f2)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f851) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a625c49883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61dc39853) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2a452825) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c634c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb5563234))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744681d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5702e)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x2b5)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ca1b432845) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ca38c52865)) (.fork (leaf 0x17627c4e89b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc5588b) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f89d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x181efc2a8)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e2644b893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61b43584b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1622bc5388f) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c4778b1)) (.fork (leaf 0x14227448821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x12223c46889) (leaf 0x130830))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x620bc1682b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 59 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17aeee2a4)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe61ac32863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61cc31853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432849) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x79072)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b472865)) (.fork (leaf 0x1762744d81b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe21bc35867) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c48821) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x15e27c4788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x14227c1081f)) (.fork (leaf 0x1722d4598a5) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1887092ac)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ca19431825) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422644a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b232463889)) (.fork (leaf 0xd618c2582b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744688b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456891) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2844e895) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x102a03) (leaf 0x129822))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a228448889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1722d454839) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 61 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12e25449883) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631461883)) (.fork (leaf 0xd219c32849) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c63867)) (.fork (leaf 0x1422744681d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021f43685d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ca1b434865) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c43c8750e41c630851062)) (.fork (leaf 0x1b22844c889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233448851)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde13c1780f)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 113 [114, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17def42a6)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1c61ac32863) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15224444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc56891) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca31452865)) (.fork (leaf 0x1b627c4d893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba334658c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 58 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1776e72a2)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1021842c821) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be36c4f85f)) (.fork (leaf 0x16a2644a893) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21e434867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ee35c69897)) (.fork (leaf 0x12622c41803) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2bb)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3a472865)) (.fork (leaf 0x1762744d893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635469893)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1822844f899) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e2444788b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x184f022aa)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ae31c61847)) (.fork (leaf 0xde1ac3184b) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc48831) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b235462855)) (.fork (leaf 0xf61cc3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2c45782f) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1c629451883) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 60 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x151872)) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1021842f859) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13625c49883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61d439853) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x17a2744a81d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5602c)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2b3)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda19422825) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d236464889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xea1541a815)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(start h 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1816fb2a8)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x115195) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ce19c31827) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10d18f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 59 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a6ed2a4)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xce19431823) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744c895) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61ec39833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21c434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7506a)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f891) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1422741081d)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1568fc)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1d432863) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b22644b889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc32835) (leaf 0x12681c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a232463889)) (.fork (leaf 0xf61ac3184b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744688b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b454831) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x202304588a1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744d81d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021c437831) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c62cc51883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x16228448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1736df2a0)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x10615f) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0x11a804))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021fc3d85f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4e01c)) (.fork (leaf 0x17e2bc5382f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x18c7112ae)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239471865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xba1540e815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x154878)) (leaf 0x1762cc5589b)) (.fork (leaf 0xe619431823) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023846e8d9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a7) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15226444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc56831) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ce1a433847) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744c821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x152874)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c6785f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de37c6784f)) (.fork (leaf 0xf61cc29833) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee37c6b897)) (.fork (leaf 0x18622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x72064)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2bf)) (leaf 0x1822f45689d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239452865)) (.fork (leaf 0x1762744d88b) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17a2c45682d) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x15e27c4888f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x10f1b3) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(start h 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x185703604)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e6394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e234467891)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae33c63847)) (.fork (leaf 0xf61bc3582b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0x13a2444688b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x1822c4568a9) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1de2c45782f) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x108a0f) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16629c51883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3546689d)) (.fork (leaf 0x16224446889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822e45a899) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x176ee62a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842e859) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be36c6789f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xf21a433849) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x5b036)) (.fork (leaf 0x1de2fc5782f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2b7)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f636c698cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62d459893) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15587a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1c61ac33863) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61b43582b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23a473869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457831) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17e2c45788f) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14e29451883) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x14224447889) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ea2d452835) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x153876)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xd619431843) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca354668c5)) (.fork (leaf 0xf21a432829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4d897) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x10ea1b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622bc568a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62744d81b) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3584f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f821) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e27c4788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2d459895) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x188f0a2ac)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xda1a432845) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e639c71863)) (.fork (leaf 0x1b22644a889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c234466891)) (.fork (leaf 0xea1cc2a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x18e31461883)) (.fork (leaf 0xe21a433865) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c71867)) (.fork (leaf 0x1ba2844e895) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x10c17b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1f22e45a899) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 61 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c5c3437b814e0a921bcc721147a1bf21bbcb8d0f3a312c3cb4375825a04bc115437396962e521b8cb8f055e2fac155436f884628e45cb436d972625e40f9897c86d71c845c7855717310d9e1da83b304450d96824905885630ac4750435d85623a7a1adc2b11d390d2e1588e9a86930ac474c4285850a36d21a3c2851b650d161428db086870a146d74341850a36b20c8c1911b4d0cfe0c88da4867b06446d1433b8322368219cc1911b3d0a2e1458d88866f0a2c6c3433585163612199c28b1b050cc61458d80865f002c6bc432d857e3482195c2bf1a3d0c9e15f8d1c864b0afc68d4323853633fa150c2a119dd0c861508cec85470a8c67042c18546337a14accd105820a54661431d858232fa186cb810c490c0e5c285e885eb2e0c1b340ab970602aa16fc9d518d2276216bcb99169622d454742d392ba28144e942cb8e3e1e6a164c79f0e121d8a163cb9711362a8453542c591362a8446642b19d2a000474b429f84262e320c9cb83031e064a018c11f0062049214eccf719f2028631180a117250a6631a8b94851735f41208d7e8323366c6ce818f831e1c8c5c781911731063e5c6818f171d0a266c58be31b190a1e6db8db9038307040e58b8b0e862e32142cda904b636aa089cd691ace34ec5ed8d3c820f041c6a9400b8016358c6a9814b00160af415f8d63022634446908d3300160afc14d8d63022635946a48d4b1a7634f46978d1f058a343a0a5cd2517b2349a089cd531a0e2f3c684400b858e044c15f8d23057a34541588d05054233d40a5828705120a2c14c82850016415c82a8c848017002c6494285850a328214cc29d19550a2e14c8cb885130a2c6644287850e33620a5c29f19cd044e15f82bd05360a841518d371a7234946938d211a22344c6838d0119de33840898295051233046618cbd1962052c657411399a2332c08942c7857e0af414d8d4d1a9e34ec69e82c31a66348468982c599fe33dc5e48cf8858734f469d8d2517aa349a160c2c1195a08d465742c1851232c215fcd1704ae346215ec29b0562340a14dc2bd057e0a6c14a828919a633546668cc1198632f46588149195d0afe1518ce2857b0a8467842b185620a8c14f8ce485630a8467942a399b6000c66e42a199d208f4675429f850e0a6c66b428785160a1c663428b85320a2c65b4299853a0a64654429d853a0a7c82a905319050a7e0058c90853b0a1464f429b850e0a54662428785160a1c65a428b85320a2c653429985320a6c829905119010a6e0058c8e85330a1464e4295850e0a24659428785160a1c652428b85160a54828904f18fd0a560058c8c85170a1464d4289850e328c144828b209a412c63d428b80163222144c285192d0a1e1438289209e413463e42898016322a143cc99050b2e0c64a400b96fe321a004c009184a002a13ac0091846002a138c0091842002a137c009183e002a135c009182a002a003c0091812002a002c0051772001a12dc005176e001a12bc005176a001a001c0051766001a000c0011762000a120c001175e000a11ec001175a000a11ac0011756000a119cb8517022e92115cb8316fe2e8a113cb81170a2e82111cb7f17062e7a108cb730015083e5ab800a840f289c00542039446002a100c8cb000d07f6464800683f7231c00341f9918a001a0f9c8c3000d07c6460800683df22fc00341ed917a001a0f5c8bb000d07a645c800683cb223400141dd9112000a0ecc883000507564408002838b21ec00541b78e6e001a0d5c735000d06a63998006834f1cc400341a58e5e001a0d1c72d000d06863958006833f1ca4003419d8de6000a0cdc6ef000506663228006832b190c003417f8c82001a0bec63f000d05ee31e800682f318ec00341778c72001a0b1c637000d0586304800282bf180c001415b8bfe001a0acc5fd000d055e2fd800682ab17e400341538bea001a0a8c5f3000d053e2f68006829b16cc001414b8b5e000a0a4c5ad0005051e00385ab0009051600385a90009050e00385a7000904ae00385a50009047600385a30009045600385a100090426001859d000103ce001859b000103c60018599000103be0018597000103b60018595000103ae0018593000103a62c6800881cf162c00440e58b120022071c55f001103861bd800481af0de400240c786ee0012062c3750009030e1b9800481830dc400240bf86de001205ec36d000902ee1a5800081730d2400040b7868e000205ac345000102c61a18000815f0cfc00040ad867a0002047c33b000102261998008810f06ac002408583520012041c1a7000902060d2800480ff068c002407d8342001203dc19d000901de0cd800480eb06640024073818e0012038c0c3000901be060800480db02fc002406b817a0012034c0bb0009019e05c800480cb02d4002405981120002029c087000101460418000809f01fc000404d80f60002025c0770009012603a8004807301cc002403780e2001201ac06f000900ce0368004806301ac002402f80d20012016c039000100ae0168000805300ac000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x4645c6821d07562fa427881d9044e05844ed4297852e2e3a28fc123179a2e3a28dca151729145e609852a893f107429241d9973222bc0ec81e488c32e2c428849907c2226430e861708c112765c581a10635126e0c9819f03c90a6614c80270156009401b8517142a2e52230c22704661d140d2429985322e6a14bcb8d0626087414b82e2853308d40138025005200e401b80ab0a2e2e3414c8b8f093e0c4a21ec64f11a2276c6398460861b2e1c27b86cf0d9a2e6421e849c8357126424d830d0356064c119451782462f345c745158cb62da446889d68a1f13cc27e81e4879f0f3c816450d879e40aa24ec413093912e625c8b928a132a7c54e8ba88a0f286c5ca43bf8e7a1c841df450596c62df2280cb4716822ea227fc4170165079654a8b98833b07940ce44fd83f207f447b44fb97161db43bd875e89f30b9c5ff82e289ef2e1c428864d0d2913ce0f481eb11ed0e3e1aa838e88732e7421c8523180214b224ecb99170e2144326843d0d2a05ec36686cf04662ea44548b4115562a62248c4990466226c5cb848b882a130221ecb65168e21b45be441388262e645d48491155a2a5a209cb9903562a3c556841288332e6445481ab151e2aac209cb4717510e3e4518b96834b2e2c3af81a50eb9064e0c98b8a835706ac5cc430d973222a40fc81ab952231e454a41a782fa0c3208dc1ab034e1d6a055c0ab02350c3620c8232833f067c5c543039696127208bc117170d064e0db81a90eb5045e4f7848b08a2111a055c03f007a0104014802b004e045c2098193015613cc5cd40ab8326104c08b80a9087a00fc01e8039008200a40158025004e000c5c6821d07562fa4055829717362e3410e83ab17d22e640c78b9d172a08d422084f1142e22d420683030bd6167c314857317322e745ca8b8b170e08d4007844d13de112424c885111a2196c47d89db0d2a24a40b081d512da25840bd8233044e2e4c1c7830d0e8a1bfc0cb44f3973a15cc5ce8b8713de13cc12a82e289e72e2c5ce844d170e214439f84430ebe06945c3885109a1136e29f824d0a51106620c81fb11ed134632d88d10d2a23ec0bd839888c72e5430881610466229c4d041978f8e1bf20c9c413022e2e6c5ce803f171600f40208029004e15cc204825505c502ce5ce8557080502ae00d8019001e00340558193016613dc0cb4413807200fc014803d004e009402080a9022e00ac11a846317362e5450b8b87093e104c4f7846e88272e1c4f7841305c62ffc173446389a22e6c5ca846308dd134608b8029004e134401f8b8b007a010420444d185c62ffc17344bf972a2d2c1d783c302fa08ca25ec65b16d2276225cc3d718160f62209cb8b172a285c21f83cd09322e1c00188510e7e110c3af81a50832104c453823302f6196c34a441982fa106225bcb8b0f3e1bfc3b24463807a27bc5c34441971a13bc1d5443f972a2e6422088b5169610fc23144b58f421e945d444ad84de12b2257cfd1090e3f4a256c4cf08fe137428144ab97161dbc3be875e8953405c2a69018894f2b9c26044a1924a30c4491449f972a2e3410e83ab09e2063c27382d708022e6463c8965093b22d44cc449b9212243c47d449991f2319447b43cfa04e09c481441a1879e2e1a0cfc19f03421d6a249c7d30fa2089a248cb4114f6112c5d48ac70f722bba233c96508cd12364968ac711f5111e2238b8689172e1c428864d0d2510f621e8b9a88fb1954349446388c62e52237c57908db23441ff444984c60b8a0cdc2270e8a066c3ae43cf93de112442883ce88cf258c11344638e422d2c45a822712c6266210ec21d171911863278a0f13ad114642f825505c911365658ad3172e1074261444b925624b45d44449970e0b9c091885f088f1a4c61d8690887b2e3c21e803d170e028401f8b8b006e01040148025004e2f345ca84470ae615e45ce89ef12ba1114349864f0246282c46889dc888f2f3421e8029004e091c171444590be0ee2221cb8b0eba31343ad4441972a2e6456f88b51696100421fc965133110f601e8041007e2e2c5c380a1081106760ce822688772d0c5a48ba8884b1164605845a879b2b4c1e68c190985100e5ce824d080510660f9823288272e544d08c71133510461008232881f0634273821e881b2474632891a88170ffc5ce4409970e21441e743cd95962b4c1e68b96880f227c5968a66880b311c202436d86da2e4a202c705044e233c44a88f8880714ec295440197320e7c16b43ff92ba28144ee43fd92d2089a0bac1750e262e5a054c0a9171d0fc618d82ec87df107421182d717390fa62938b9c87c3233c1eec89311f10f3e5c389ef0cb61a4a1e6c415098d0f2e1198399114e248a1e4cb9708aa1174040848304550f1e5c6818d09ce0a7a1e2cb8b0b8a1e8c3b243c3933207b44cf43bf84821f3438186fc877b063423843bb85f2095417443b9848e0bb21d8cb95116226621d7c9a118c6267a1d6cadf15c20eae10b8b8c87532d745958ad116e90e9e3fa8398874b247c630892287432e1c04e82f901f50e7e51d8a3d044d0e664978929046509a62b9826903a20b8a1cacb4b17390e3e0f28227148228f45188b9d172e14e4292438d8d2e2e1a1c5c4290aae148a1c4c9ff140e2ea21c3c559171d0e0e4d48382870b2e645a288ab15562a421b6c36d12fa0e0e4d6823286fb)) (q (ReplayFast.packedGroup 6 0x132460784c286ab28045068ba886072da44b5866f13a508665c983eb0a860d541e841dd971e148428982a483b3185c34941d58f7e1f145d441a192d60ff201ecb4b17320f1c5c74025807a2e7401285731735066e46a8226822f25a408b416383aa045e46a89d481cf19544b589d48157405c80c84a9166a2e4a01ecb9b004a00f42bc8b87172a27bc236404194162e5201fc95d172900ae4de89b7046500a65f38218804b00fc5c5803d170e00dc0208003005200ac0128027046a02ac073812702c62e7422681a1022e066c5c38443173a27bc5c5851b07c207745c9870b0a7e09545cb864f173610741db8524833700ac0148163173a2e3427b8b99171a009c0158029007a010401f8025006e02ac073812702c600e4001823503362b841d6821917ce2e3a0cdcb8d171e2e2c5ce844d170e068408b81dd033e27bc24c819303b206940a1851b060611845c98c3b076e10e43a2822702be066a1b7c99d172907765c389ef03b9058e0b18b8e834f0e6447d4163834e058a186cdf31c1106ae71e82bb1c7d069e01e8041004e009401b80ab01ce049c0158b8713de00a401f8b8b08c6111c2f181a7061a110c26884f9062621cc0ee879f033e1c2c3ca8b9715ce11420d3c027004a00dc05580e7024e000c11a850d0355058e0138025006e02ac0738127007e00e4020803d000600a40158163171e2e2c1868b99170e27bc230836f0d46069a1b7cb8713de2e3423086c9158e2b441868b9b15a6130c1b78b99098a2b8427686cd0d9e0ebc2098b8d0832063c10e8312882708cc2708313043a063c2098a1d0a0911865c384630c9e1a521d7c6cd0d9e14020b1c039007e00a401b8027004a00f402080ab046a00ac0738163171e049c5c38b8b08c614c40c981a5033e27bc2238b8d093207641d7815f044e1d1418984f8875f14c40d38b988607118418984f8834f2e544ae8a150605058e0138025006e02ac0738127007a00fc5c580390082000c0148b8f170e27bc2318531088e2e640d38b95169625741d78c3902c615444d143af972a285425f43a3934630e44ce40e7815600fc5c5803d170e00dc02080290056009401383a3173a11340d080e7088615540d287090e1a1c2c39f8b9709f22e6c29d8255083a14ac1d78117014209ec1468b8e875f0ebc5c745558aaa2e3a073c0e7171d15565c58b9d089a2e1c0d089ef03ba0eba2a8c4f3046514de5cd842909ca10fa28fc9811725100e20e8402881b22d456f840c89ef147c5cd41d99732076444a8ae109ed147e214851589ce10fa0eecb8711a2193c47d86950d920e620eac1d503ba23e2287c65512d6276a283cb8b0f3e1cf437f876089ef11445cb44c193de14521d1c3a3171d126e5498c61152d046e08d8b8a89230c6c094448b8e8a119e38286fc88a32e6c2608c17098911165cd84e5091510fe2608b9a8823400413790028747009c014803d170e00fc5c5846301ce02ac01b80410056009411a83a300060ebc2228b8b170e1044186843e88232e2c39f81a50bc6141c433864d082210fc5cd8b9508a22b9c4f78490888b13e418a43a3807e2e2c01e8b870052009c1d1846710be0f342224467804e009401b80ab075e00f45c3804113de111a231c85110be11141e6443d93de10f2228c5e30a0e219c32684110466229c1cc88d1124d10fe28381aa8823058c0bd86c6879b300c17241ab972a10fc31981aa875f0c5409443a3807e2e2c01e804108110c361e68b9a83572e545cc843f15be22d45a5839f08022a64390871f08ce268c0cec1790821039e055803f007a00dc01c8041005200ac0128027046a11445c684f117162e1c001819d171a0ebc5c6800306262e1c5c58b8d09e2147c2988b990a0e08741d583ad031e039c1d189ef09ee05ec18681ab081a22d45ca43af862613e20cecb9d089a27bc0ce818d0432139c5cd419d971a0c4c5cc8b9d170e2e2c5c6851f0a0e08741d58449075a063c1d1864d08c213dc5c9817b076e2e541d7819c88a3009c014803d170e00fc5c58b8d0a3e009401b80ab00822e342788b8713de111a21cc3130891066e24c8b8b033a067c0d3823308c622440cd43af916a11420cecb99173a2e5445a819d0936064c5cd8a910ab210e20cecb95173212645c581a704660ebc231850f1122067411387450eb90ede1db853591a2276a299cfd11fa62ac45598232861b2e645638ad115a62e6c26184e1147e0c32298cb8d031a08642738b9a8a3f2144189844489e30c7c09444518d4210320d0c85108a104661198899130102ae5c781a1023200fc5c58041007a00a401580270a3e113408c8027004a00dc0558527005600a401f8b8b046a00f402081a10a3e2e6c1e68b8713de13c45ce84f701521aac21f44f189f22f321f0c4991716187430b83e1113213c411982270f3e1cf43b044f1893218742784527979a048a28fc4d109f22f32286ca15172913c630b83e11132089c37f823289a32e1c4f78b8b10a21cfc0d284d08343009c0128029007a010401b803f171602ac0d08bcd171d11362268b9a893b3ca479f42999f2a09ac7cb4297a046143208ccb9b05322e742b98025005602ac5c68299007e00f401b8039008200a40138235093a147c14b8b8b173a11345c389ef09ee05ec46888fb07322e2c5ce844d10a206943a2819f03262344507864d0932) (q (ReplayFast.packedGroup 6 0xf822acc5570ab2157c5cc407b80f62e3a28dc23d014e146a0aec241038e061c0ae462d85ee05c413f457f973222a42bf462b80022364457888e851306fc144408b847a024404545898482106c0b3815c8aa32e2c3d185888a8b08f406580a70115119e15a816b0aa21512226c24108cd0ede5cb8485076d111e54e8a9f089a111a0eccb870ca607621f7c41507dd0b261648b8a8c530be41dc42c5800a0b12313cb9d165e28d458a437984820de21c5c38b173901260248033025118965c38695186a0df2293c527024d0f0e1e18b94884b10945cb43bf947a0efa064c2570191188e3cb8b8c8a5714ac5ce45238a462e72296c52d173911c62388b988c231e645c6460f8eca2e2a1e9c3d317251836000888e8c1729a45cb460995222e62303ca99173118165498b9884e309c45ad4603951e2e62300ca971731161613a858481f703ec5c345ff8d262e1a2fec691170d17ee34a8b868bf325fc5c945f793362e522fac9a3172917ce4bd8b92869b00041a645f192fa2e4a2f7c26b1455115622a8b968bdb09040ae43d187a22e4a1eac3d517250f5e1eb8b9287b70f6c5c943d987b22e4a2f5c25b0e7508d611e808a81eb03d45c340ff81fe2e1a07bc0f7170d03e607c8b8681fb03f45c3403b846a00ea22ec45d172d114e2298b9688b311645cb445788ae2e5a22dc45b172d140e2398b9888f711ec5cc447988f22e6223bc477173106b612d81ac84df09bc2814215842a2e3203cc00300f108161028b8a899313245cd44c389862e6a263c4c7173513162628b9a8bd3090437e42a985522e3a155c2ab171d0a9e1538b8e855b0ab45c744cb89962e6a2f3ca6b172d17965368b968bc71d845c545d98eb62e2a2e9c763171517463ae8b8a8b9f29bc5cb45cd84ea2dd22e4c99f172916e64cc8b948b6f2c5c5ce45b596362e722d3cb13173914965328b96891f2c745ce448996322e7219acb1517390c9e2928b9c854708f4307414b8912123c5d34047808e17345c540d1866a03446b88d691ace052c0688d710226359c6b48d730da2354c6ab8d410546349406e8d2682972e1c09a40d18b4e0c9c6a9814b0b6a169c06882a31a8634a41928591053a0c8416085a1063a32ec5de8cbc8b6b169c5c38d3d1a820344151414b9a7635040a582a281a334940688d268b67091c2d8c31505dd00ae7ac802b1eb507fe0ff8b8a8b5f27ac32d82de8b5b0dfc1c082228b1f2e340e38187053d10864e98c6713b10c8e5cd84c9098e2dbc191440f9bda1e9c6f74407880e2e5a025c4210445002600485710b1d00d60258035081d0b2e5c6879f059516ae4df89c1175116862d08cce864f0c9c6ad40ab815640722d4c0ab2035169e1938d5c853b0a7467d45918b22342a2d2c27d17ca0a02043c16f010e09fa2d1cf59135e3d6a2c3c9ef022e275446b822689d323744ea44759cf60a2c73c432f9c9a38a4718432b9e0a24c4783432391ba274a18ccae109d22e62161c18d08f10afe1cc85870465086e10d8b8c857b06fc17b82ea853716fc47c428b86322e3a144c2fd05c90a160df82e48323037c1fe417582a6056447b417387ce26bc5c9410788ea2e62081c2350b69037e0b981751715002e14485a3050a06441508d9905160cac191800b05360af415f8d791ace35ec69282c30206349c6928d691ace33dc67c80df0cea2e1a081ccff1a26041c6928d671a0e040a083cd211a1e347c69a8d49020e357a191c3231a5e0cbc0898d4486570cbc089832b1a9235840058d7a8b470a1c6e142899bae37542d18dc50512371a2d1c2a11b2a0cfc1a38337850e3702150c3370b460c9c6b082a10656352a2d1cd77064e356c6a98d751ad22f746b343278542351c6a282c305470a5469542a1852a0c8c6984295864e168c2d282a10546168414a45a5853a33f22d1c5911a19168666580631999001e74380071d11167e76080051d85167676788dd1da101067c580411f11166e2cd8b971fde2b347f6459b9fda0fac7f740ab815640642a0901681572e5c05590190a7a405a055c0ab1739166681c827520750cb6820800920850cae1918d35065a164415e8d1086470cac2cc829d064516662c88d0e853b33dc14e8b87013e33e22cbcb951d6622dc75a42a5854a2e3a2cac1a1044e23644e94593972e10541e445919a0e02a4684458d9ace35a437686e70465085e77f8f131e2a3c147838ef918223bc2109c8d713de16f447c4077971a084c03b82168b17171c4f784988b1317043b24587913224022c1c8fb120217140f482328b03186c3f9457f95622a622bdc15b046515d62b487f7089515be4bb8b928adb09145d345698ff61ffc1cc42af855e2e3a29ec53d0acf15045cb45298a522e722b2c75f1715150659885411739158e36582328ac3092412582228abf22d44d145558d322e1a2a8cbcb04fd151615a816b050114c62a282b904f9146e125808a80c7179c0318b8c8a1b2e5c26a841f08a9141624184850455034e06980d50445140621b84350445135e5c9889f13ce254459684d192f22e4a25fc539083a14ba254ca67172d06765ca89a3033a266203dc2a5055601ec231c2b70455118604e80f6889b1ba43758ba8888f2a8c54f8a9d154208cc37186e5175110667e88aa51fa5104e4ed8c4313b90ff613d8bc504fd0fae26b8b9a876f05b421243af9736) (ReplayFast.packedGroup 6 0x1eec6f747339fa22b047e9403781f600dc07b47319bda08a46f743a387462e52083cb99020e303423c4357972622845bf83568e5f0cdc1a3472d9bda1ecc6f7472b82e209e2394c53b0a5d1c9e0b8845a82fb147c0be84d08e4b224c306472384be0984111471984a2094c1114717923e317c49047158b8a2b4c37047139e5e3cda386cea3071e3a9237fcb4b0aba2e62349cf7d0d263dfa240cea311423a9223fc48108fd1bf62fa81790b711bee37f85e88df317a411346f78636047a11acf511ec9023604682348deb0c6c1b1c1c905c50d361b1834c8de72e5445385f503f62492224c31508911bc61cc8233114e2492377cfc91fb11bae0b9822a8dd3190421783cf0c860cdc14b834688ff11fc5d346e78e7a1d0411345839c3638c2261c4c31735129e4978115023a12842ed891f17362b9c25384cb037e2e2c56985828dc323ec62c88fc8dbf239c25046dd95962e2a30fc61f130505665c385c311f61b040ac8c330aa91b6e30a82a28db30b8c5f782e882ab23e40aa890082332e4c1b683830c3e046236bc383046622642fc46d5973606fc369cb9b09aa0eba367cb9d04aa1b3629f83268d8f2e4c44f8b3d09a11ae635c8b9a8d8b171c56588f88c6718cc15146c3970e27dc2e38b870c4221642ff46b9839213bc21f456790a21ae22a7c54f0acd1b060ac81550bf51afe18c84ef1235055e0ab85d885570aa45f382aa8d7b1c3c56085248d77212435cc73f10851ade2de81028d6b1d343a582268d6706ec111449b89362e62358c31305dd1abe3a38745044d1ab62df81028c33010c23043a99726186459e8b93113e0ea2355c233073222a449246a9945e28c411346a7912a18322a0c5410a7212220aec25f02b91586111856102b91a965508aa304651a8e211841508522e5c5978334814302845c34029971a00a41d544c389862fd4265404b883e012a230cb87060a1182350cb9d0a7e097429444db89b62e7234fc26704ca088a34dc35106991a660c385ec886310cc21882228d2f0884112822a8d2b02741e9454d86260bf40d882ee8a8315042a68b968d270fdc4fc8b928d2328d451b82268d1f28d4346c8ad0c190ea65c989e709a109d64f6827510b60ea207fcb8701fe2f1c07c468b813203ea344cfb11f8d19267d88fc286973e947c0834a8c7f3d747b7463d9e663d3a31dcf331e9118e67858f208c6f3b8477a45979dc23bea1a4c3490b2d16867218e588b3f390c72f448b891638b22cece171c59166e70b8e3286830d047044287850e37922cccdcb1bc911d61438dde8677372c6ef4321800e167c7864007800e167477b400788ea0c8419d80071d5511d623a8ee2864315f4190863f1ce115f62be863d1cb515f62be863b1c8915f624586391c5d122e24586371c31122e1a085a11c150d0619c83411be90ce614383391bc10a1e19882871b99065e3a58a3104821c8438381968823090451b87d109150d662be8358852b0a5432442c1852a355c160859b1add0cc614a83310b323562055c4110155191620886448c83190432246879f9a3f7a342cfcf1fb91a0e7e68fdc8d033eac7de467f9f563eea33ecf7906b519ee7ab8f6a8cf33d547b546779eae3da233acf551ed119ce7948f408cdb3c0478b466b9e063c5a332cf031e3119861a28eec85633994158465f9cce0ac232ece391c9d194e71d8e508ca33844711400b80163802325c00b1bfd19266ab8330852b192414a8d2c8c9334a46a1432da0620cb21a3d02f06590cfe8189034866f40bc81a40d181a237a218ec0d11bcd002e068800b1bd50a8618e8dce81a3192419b8347067e03441508d968c930c746e94647863a3742196d03306590f3e81283ce815740540554645a02602aa2d4d0110b51190e80785a888233fac20846419fd210422c8cfe70b2110be7f2859086bb3f8c217435b9f0e0d7214ccf8506b501067c1829900823e3a14cc2991f35167e779859d88ea3b7a1a2ceb106890d0e7578342867b3ab419e45979d520cea23ac00708ea167475385971d6d16762cf8ec488eb167476942b19cee0ac2199ce7506650c967398324869339bc19040078c7e0d240038e6d08ea39f2003c0071d1518fe72b863d9c8218ee71586399c2a18de70385a19be20d066ee8339850e3722198cd6d05810a1e2cd828706820ce46c78d6b06610a1e1438dba8b3735542cccd291a7d0a7665e829c86cb32ec14e432d86ca0cb42cc903e865b0cb4823436586ca166c2cc903c8b370cb4822441188223ffc2cd8ff48823104480445918b223ff42cd8ff28b231044803442f885e3fec2cd8ff0885f1044802435d86ba01047c9435d85323e7a1adc35b00823e421adc2991f390d2e1a580411f190d2e14c8f98868b0d141a585971d7d0d2e2cf8ecc868b167476d434386860d142cb8ebc868b167c76543438b3a3b6219ec33d0686165c75d43438b3e3b2219ec59d1dad0cee19d833d0b2e3ae219ec59f1d8d0cee2ce8ed485630ac419d84751d090cee0038e9286670d7419984751d050cce0038e90864b0d6c19284751d010c960038e8e86430d2c19084751cfd0c860038e8c863b0c741a280d11b260cf218ec2871b7d0b06160834306760ccc6c842c1850e36f214ec3250b220a7419082c1063a1682211c42f1732108c5198b968c6b3fdc18c8ff88c63285c5ca43e1986a)))) (q (q (ReplayFast.packedGroup 6 0x10ac216822291431f2c19a489d973a14041934891973a15cc193488b8c42222a447c5c311fd22365968b9c9117227c59e898291133dd414c46118f46184238dc71b0df50fae22b845d01be0fac2e8488785f209f207ac0fd17a603d2442c05b0921220e06c80db0445220644f86c48ef318d433f41b3819a06cc3bc487f86720d0418687311bb121de43b8b950b462e4a43ec9eb13b121ee0928bc102510196032806704f921e67b082ab8fc63dc402042399bda08e46f7407185562e3a037c06f00e609f2035c06b00e209f203dc02100322e3c18a807a8aab2e1c1c68c270aa91d463d1875090ef3d641f68f5a90eb35a46b381388c7f3c146088f06869718fc1a5487392c22e520cdc8d7033521c65cc8485030a041a437c315024906f60dc81bd04451ec63d88b8680db09e4036827e8f2f2e2c2e387968507152c04e82828fcb2e1c69e87e490db0b4c61e83fe84130114112820890d7277461e89d288c70ad42314865970e033c1d0486388e2030c23c485b92b6257c1134593972e152c1a98592829704c4099814b06e91e36334885a8ea7134c3a9411793ce25443c68117044d216e4ae8a090841215e123853090ab2e1c42c884e8b7718c401f8420820717843a085bb0205213e5c389ef0b8e17ea426c95113d627523dcce3d0f7238fa3f7c39f0fdd206606580cd0445128e24384a3173208ac5588818908b3d947ec8f751f920a64420c7df1f6d17364268ac90b9920fe08b89d511ae124a41ec09d09ad20ee30e823290732e642738470906f2e642738478892b12545528b98905713545c548258ce219bc11343d597260d4c1ea4121823e2f440904823815216e2410c9f113ce0f5a40fca050b710f6e18c84e517322d2c30343d597260f6c5e383d4903b0d4c115481b9732181c62586048143015c293409f813e02823fac7f5171906260c484709033000c119481791621832409cb2f163d16561698a0511b61652206ca050819204651a880485532e3c1568bcd0551203e0b2880d860a09e2404c65b13de2752403c16908a9201646a86a690070c2c13c480195be0b5a2afca050abd1ff64f889e707a51fee338866f03351fe6113839f1162235430647f580aa1fce18f829e88132e1c2e384088fe328b43f7cb4b163d198e32d812f170d07ee1958f0e82ab24040aa81fb046518ce331863284872e743eb8b9512ba122211dcded1bde08ec121822a8ac71b242b147eb91a227bc4eb47e984f201fc13e47e7826204cc5d3449f973a14e424f46a18af215cc19a4259973a096421b86a10a0109665ce853f0a5614b412c83668d430d9c35043f787ee234420947e5866204d23b9c53b0ea91da629f83d28dd3283c33489d28d2727c431889dc8cfb2e4c59987728be70e3c356860c8b972e4c3b485f28543172c6ed8b8d1716371c39882a11bc637da1b2c3650dd118d6349867c869718d4349834a86bb0d941ae40418d260102323c5cb0c8d0d262408348867b120419e434389020d0a330c4810cc10c762e5831c853b172c1504287853a172c14340d18b960342003c5cb09020a74003448b8b960a742454321853a172c24083211e4111d614e85cb08e915f62e5829d0af90d062e5829d06810ce62e5829d06710cc62e5829d0661044e2e5829d0225194600586508c830d9432040ab86ca02aa322c3650c8916461b28590885f0d9421746818c6a1a0233fc6350cfd0a66349829886b71a4c7bd835a8fc718d47d347df8c6a3ea21c7c8a1071e2e4a3eec18b0bd918a618a86288fb72e5c115850506a6115a3ecc1ff007208123ebc6ff17291f565cc87c5831a0ab23e0c1d103a6088a3dfc4c717ee132a3dec1ab1c951ee640087fd04651ede570843e8f6303f45dd80fa8be317cc62c85f08f5b2e2c3078c470ac91eae10a8bf504391ea65cd84ef039a10fa166ce3d059a38fa3cecb93013a152c1e846d19ad21b446b3479b8af227623ccc1c906260baa3cbc8590ba11e567e8877f1fa51e4e18a80cf05d11e4614e85cb06720c341a0840f1bb51e3e50289de8f1b235c4f389d48f132e1c07c8bc501f90a0604b82b705011d1e2a587468e733be476e8ee48daf0f3c32182970dad1ab646788d3044d125e55284971731192e428809d170d002e2e5864b0e72376438686ad00151ce618e800a8e1b1cc46e2463597363e842118fa28b97362c06f8d8c86cb18d45cd429d853a1ce45c385cb06c91206240870d17251a4e7bf8f7d0d2627f45c346d7a06e0cb2356c2a101a1199e36b8b928bbb199c2ee86ac8f0f103c6e3478589ca11c23c0cb8b008613540b881fe8eff2b0455f82328efb0fcc1fa8ba68d7b1af45cb477b9122229430641359ad204d46b341ef83de180202ec05d0ef107ce0f981e90be91de6021803a8ee72e4c450862109a11da661a851e8ecb139c2664763916a2a6a3b0c1c9063613e23afcacd0eb51d765c58acb0e22110a3adc3eb172d07c647d81f111f107be0f786028eb302141154757873208cc44d89008e2b24bc38a47558aae14ba164cb8b0f3e1c241648c2b0c1d1d4e2678ba686c70c4c1b147518f3e08ca0bcc5b90de617d40bc82328e933f647ed84af1f7e3f123a3c09d0e551d0e7e28fd4858337b411b8dee852b103c6ed833a82270a5408982c08e77011c2e380f68e730d94023829c8e6f3b9477c47359bda) (ReplayFast.packedGroup 6 0x112a296cb9d0a5a3014193498997321c7c55181e482cf059c2f6432182e214ec22a400792ea25e428580070c7218fc19046d792f6191436b477f892e095c3bf49858dce260e596809d172526065cd85ad0889167e2cf83248dd3234437448a1973a2cbc450497f82d21bca470c48918ee23824a5c89f129525f60b886f28c7f18fc778497b972a25ec5cc901f16a240824bdd01f061640824bccf1b10e63c724bbce37065d0df61c68c2906f91a660b3869892eb380c1278e048f7b2e3c7148e350f79093e1278b8e92db11745f28458926f3f547a68fc51ec224da0f7c76b0ee207ba4b3c8411f91236e46c88db044d1ace18a888305d1070e0e186b28e4f16841a441fd862a220c36c41038cb2236c08141eb83d607f440d45f7862a06fc17e80cf0ae60bba140c1710501080620e853b0e4d07b60f6820110350a0618282808673142c6a9813506710dbe5ca836f18de17da4b2c75f09891f96113885b0c190abe23182ae8663142c19887e48a17349469380dc83f33874718850a83d307a40fc881a92c725145ca49598aba3bf22b7cb9313ee18842b749578a72107424f8c050a5925564b0849e8e4f2e5c26a8726905f3954417494f8f8e1f2411346d182de09ea198c33102261b446a945bd8b7a235c4f788fe92972e4c4f3851e819b235c0664943972e152c26a81710f86012c22d460183921ac20f2c1e518c618024a0c2f704aa0a1249fcb9704560d4c1e4493d970e04bc49a46b78cb21ada49dc3251c8e397228cc5210a320b9249cc083045524de1558fb287730bdc1dc4681926e169a2c4c16708a913465c9862109a1062e0c58588864b1a0419243498d020d22199c6810665197e340865e85631a0415840078d02001a190c681064113465c98b3309a124de62a848e926b2e1c02280fe92672e6c21484c6925b2e6c20a892189aa131a48fc2f70d61242663989da887b283c21e47c382e20bdc38c809504f11c565ce8b6912ba169a370cb9702de121422d42bf87320afc2e286e08de7152c13c46e78a9e2cbc13c4497892a125c115442388462e6a308cb8d0bb618421c3c3870aae1822333cded0f8637ba285c1ab1c8d129e46d85e11235128e5cc860318ea1822226c9e711a2104a1f0cfd51fae10647d7864887773f447e98ab3094504ae59687f0815f0ecc0578b9313ce14645ca8961140a2344209812a86db183c61585d282570eec5c740af815e2e1a05ac12b028a199a057c3b31726279c5cd8521172a2584236853501ba247c5ca896107662e4c4f385350cb2000450288d10a1e089c2368b0716022c2c57a8909171a2e6c2898519016a02dc05d86e70e3602bc5ca818f0e421e1423884a706321bcc41d40af92122e345ca83b31726279c2368b0b160e258429a865900022814468850f044e1b9c38d85c715ea2e6c28580af017617a422680df08aa14343af871507c20db248fcb8b037e0bdc31a491d93ce14d2429c84710a62ea248bc7210801188e2ed87a30c4524565b480ed01d619c42ca483b90762e4a489c7a10f4a0e22488c27f04f60c1c04f85fe9217020422e45558aaa17f406e890a921f2da424987f092170c1c174483b90760db23c2c785173101ee052807a92132e3c28c8521172a0ecc5c9890912c2279c29a478d96d21e3229aca050a6924265cd80dd06c62da44f3846c920f0ae41598ba68873072c21c4905814a21ea1ddc0cf0775240e5c782b5030a0aa21ddc315077523d63e687cf044d23ae18a86d891c72e6427a83bc91c32e7445e85a691bf153c29c85b4919b2e3418981c9078d1a0673583071cd1034634080d11196378a068c0d11bf5232e6f68def1bb62fec6ec44a39fa2128c7e946578cae1ada464c6910df114965cb8711113e12a62928c750951231e2a78b2d07ad2316124842d0fb9208604e830504f209de5fe82768d9b02f406083d881c3038406383d88c17279c4f88821018a0f4a1decb990aae0ef22f2cb9d06ce1b3202ec1c300b9100e5cb860b18b61792064c4031739026e5c681b5053d01ae115846301360196035806f00ca03221e6cdc70b322e2c6fb8df90e62376419d42e7879a0b9a461c0dd0342274a358c2470d610ec65ca8963076123065c5879f0e16174a45bc8b7172922fe04e8278917b259c5ca488b972a0e0c11988ab0be9217e44a86c48a9315242c2483f85ca2f5c17547e98fd208aa138cb3904e1194e3298e291c6920465cb8b2f095105ee2fd817b0bfd1f8e17c87df84aa0bba33fc2630f2518d631a8579173518d65b482e487d70fac5cb44818c6a12021adc35b09010cf61ad867e864b0c9419e431d863a37ea340c0d11bf912063ef8680868b1f7c7dc404180823d747b94343868612041a28eee8fab0d0c775455d86863ba2020c0410fc50a667bb8298861715745c74307860e2e2c185885f170d1efe62b883e8dff27dc44546959726152c34a42438aae090a2eecb8f16961bfc3ea40cd8e82177202ec0cd00b91a3e4b1868e85872e642ab82c28367016c0d9463392be18ca252c9691021128e25284a28be317c45c947ab8f562e32239c7bf1735035e5cc80bf01ae11ca29ec5770a7a2bd429445998c8e166245dc9eb0c9e2762345c68b170d1a863508b9a91731224459c57917350496052812491530c545c748a79696123a404cb691011229659984889147)) (q (ReplayFast.packedGroup 6 0x2e1c4fb85c70bf928ce5ce8b2d1465200e06f8802901b05c44064a338d220cd2485c90b08a911364a2844c946317745ca4a2b831a2e3a514c039043d289e2498334944b127433a4a23836a1a5c10f4a2180ba088a50fca1f089a2e5250fc9451729287639a86670465286e42487110ba5282e4a28a091415163e18f858e90070c1c4014a198f46178a440c9f7110122963af84ca87472e541c183a30465149659e8b971596149210bc55d042d01962318065045512664fb85c70931101e5cb8acb0e0a28dc203403d807a0c7c5c748379732063441b405f838e088c02f83c6845f08bc115437b863e0dea36bc1910ba119ee31884bc86af2e743e588a4812f025c1ab42179dca085c77f89470cca3d44339867b0dad200e13b8802925b06d449640bd818e02f450c429b91ae0a6a50ccb99031a11da50bc7a706d9187e4a2861e942b0c7c1e34921836a24823a1cb991f8212bc3a1415583360552509c75f099517e608c83830bf1071e0e681c680e32e3c03884f1025e118a14ac2950e1a26a21b4cfe1085d09760c188368117097404543598ce219bc402409786b20da2032c09700c9056e47b815b0bc52846183885101ed283e5c78557031a0a923e2cb8f0aae1f12505c9e70336276a14ac59913520a5448747e38ae6033c3f14a07916e16e2482c12d1209041e5cc8183090a041a37dc71d0df5280e27787a9087e071e0e382228fc7072418d87e29403122463c833493fb04b409249fb9c8e0cca4d3c55d134d27ce19889f286330c645cd4339970e34f419c456f98d615ba4fccf130ce527d644f832093e716644d4483b8ae625445ce46d9913e23e231cc0d90db1172e778832b0c71134641d88990b95117e26a81710a96117a19fc9f709a10cb619f832c8d7f018c35f49e593d617dc3974657a01a14b429d86fe8a3f178432b417d82fa055428f42999ec20a62138cb4504e11c5e3ea8efc8a8b099c2a2461f935a187a378c3990de2176c38b49c1832e089a37cc6b50df120163548805044d25d60dd89748d1b12744a389c085d706fc4a08bd705d50c0e502891506061a4434682268aeb0bdc4f2434797322d2c2ba4337866e0d1a4f4c71f0c11279644185b093c7306c19349b182260cea4d3cefd131f3c4c4a3498d8a7e027413e498b9dba225a226ca050899166e7098e1b0b3626c211fcded047e37ba44bc597065626922fccc370bf106e60dc88968f871c3c2f5465f802a00343e143438cbe0d0a158c2b10685198632f8660879f0ac4330433f879e0cfa19bc3cf066d19ce4c5867292af262c79e494793163cea18ec31d131d0346068898e8667398c199490f9bf22632470c95d121d0fae4dd83ea912f09244d345c18b822e1a34cc69917151a364a3868c8bef037444b45f384c617da2c9c8e11739051e4ab8b9c816b051c05a4427804200742c940f381e604242f941af884e06ba363c6c717250df61be8b868d6f235c35b41e583ca2e62100c201172d1c6e39e871a85eb22dc17a41f983f22e3a1aec045025e089402a807886930d741a4413d831e1822050c12f01410246048854480af015c09e812293c32e64551871d03c9277e29d8326939f3d947a18f508a37025428d491f8362247a36bc7791eca1b5a4e5ce470b3d07e671481f893933d0c7a649c7892604aa4e2c6a50c0d270e32a8659044d0bae17b825505d51cae29d872a938319d47a887791eca222437fcfbf17322e5c7d684190ddd16861c186fe861b0c342cd435d891606ac2d04297885e0d7414b42d985b20b7415242a1854226321e6c3cd131926467888990937f06f42d849bd9ad204f46b349bb972e11745f084569253226449488fe933304fc4cc49b5936a0d222b4c1bd05c906be0d7856893730c7c08f49b78c621bda4dac99d0b41054e0a985fe83f707ec4c849b39df226921dcc315077126c65c781ab1c8d26be02182229357398419944979fa2125c7e949a99bee26320c5c1b90315269e0b287dc934b3c3c4c84629819e18a24d1cbfd054d0d96789867513161de479d86831ea20d924d0c27b17be09f24cfc30d1c392676186859c908b3c3c4c88f3686cb21141b2499b800a1632192ce5d06491b5e444868310823f247ec842f0dad26660a08ba68afb15f41a446ef8d062104377836493273f443bf8fd28d331e7c38585e28c47188c5c6456984ca1a621d3c569074d16ce06782f90b65201e5cb853b100d0c861908b968c7318dc31c46cb814a08aa312c1690bd907be0f787508b831704365862492db25b45cb43a391560e8a384cb8b0f3e1c24307497b97161e8c2e0856492f30e2c5cc48978cb611220a9c15307191a3644b868c8d8f188436345a9848e1e6214bc0ab0b520a5a095c94902551e1e18687870a1525d60b288c4835b095c1194185830a06b2397c945140a276a14bc3cf052e1cba1f0cb991f7e3f141f046438c860a5a45dc64f1412276a43fc945141222ea285c9750a1621fa3c8c9750a161e421b2c97b06c918e64bc86388ce725e4339449d92f21272143c50b050d122e2858975091511d628584748afb142c4ba857c8683142c4ba83408227142c089430d92ea0c32328c9750ca1002e4ba800b1c2238921e7c97b079d0a5e4bd8296932325e4792498f92ea383a4c6c9751c19262e4bc8f268d8f27dc3634575916a181a1d3c575074e) (q (ReplayFast.packedGroup 6 0x196c5c38079172e02ec5cc8415037e0c4c3348035008a2a6c0c684e701ba20ec1ab80bd0616097441c85b5025a023405280b1110a059a05dc1bf0e8e02ec41d8b92812f2e4c1db809712ba2e5204bcb871732139c05e822b079229ec4fe4079837e2a5c5cc83130cb62e1c01a86710cde011454d8b9d105a20d4519869100f22e4c5c3809d173a2e542ee837908c6153c305846c80f31c545ca406581ba247a022ca97173201945cb841515362e7445e831309ce20b441a81bf0cb62e1c01a80bd152e2e640328b97082a13540c684e7037e011432d8b870cd22a6c5ce88bd0626037400f89fd0c6201e42268b9480f32e4c1fb83c8808b1a5c282822b0fae11ec0b68459084a025a01ac22500aa04bc022803500f102ee5cc841509aa139c1408171041202f434b818480cb2a6c5ce88bd152e2e640c684e7105a037441a859306162a9416a866f0ce2196c3488a33170e228419a8b9308ce153c407893d00ca02f425d80bb0366088c05382d8954b037448f4a9b81ba06fc2b9854d0bee2e1a54bc0dd152e15cc0df831b0fbd2a664ef84c90632180a0b3c2230096059a54bc82d0cde2e74338839f14ca2e52519cb9d12a228ca36cc9e70db12a061a9817307a129065ce8539082e2902392c6ad0e49268e4d182a48c5718ac5cb48a79696229c62a85a6945f2e3c5cd895d145e2e1c48a82f4945f27bc32c85349443037441682ec85eb1e4c5fb8628812f023c04b82f493c72e744f18528942b2e5c20b89ba941b274c43589dd01ba27c41e449bb972e08ac28289ba9407196c5b38a0d0fd527d65c586af0ba11f7e17b87de8f532e6c1c087a893bf2e6c27384290991252e1c789f48faf0c7c030821e8f23155c37c4765972e13541db43c9970e0dd4510822a817b00845cc818d017a218c2ab82430df2153c1e44747860a1d1a133c26504ce16b2364c1b50ec9142e3c8850b17151a764ef8b9c86170c2c5cc8b5117291876326861d13ee1b242e388510d3918b629d82550c591dce1cc83a4863b0c746f680d1053a371c6e28bf91bdd195e32b8b9c8df31f5c5ce45f981da1be2268cb9313ee134202fc05f171915d62fc8b928683091c2ba410b849a1dca082c105021507e61a081f890470d04411403d807a2e32496ca031735248620e8b9a8e131c245c54817942a2e323a6c921173508ee517823a8e9728bc40b45b589ce24b22c7c58f1719147e3a6851e867f0cfc5c9452392962e4a219c43304ca1f7228bcb9d0a2e148a1bccb9d0b6a31c419a4093876a024a125c74b06f10236065808c8123092c048405d87020172375c6eb1eb10a565408294914f229c5ce496b803a006411746db8046007c117447192d61b6a05cc0b1017211c254ac04701ed203e2a78b2f1306203a3acc45b0eb20812500cb9b087e2fc42654515973a2e6c50083351732108c28a4a93945a229a548c25b00551f5e3eb824318ee169a513ca27173924e610d803312712a3e3e0843e82cb037c0b28442951b28045ce437386e617d2544c30710a20ba2286cb970a962e5c1a8850c8a93121c544447b973211ec5f5847689b313642a442a7812a092c13c406980e601a415349bb86a626ea22fc415045614141a9845e8dd73d6c43b86ea947305cc11747598fb21d624b6cb97013214144b641df97161c0c3cb411183c2077c07b410d972e105423f8424821704b40868111021e042c51c4a8b825a1a2a544c0df084908de1128236950b0c5439182e2879b2a145cc4033843600cc14f438d909617ec1c685c30c361a9214ac29507990abe1578b8e8a8b1a445ce4093812615122d7cb690b5d2a1e5ca8a05169622d44ae86fc950b0d7c4714467848e0bdc233475b959e1d6a541c54f165e14b201fc631007e21aa540c9a9081e0f3229bc5ad0a6d28fe26e84e30fcd22fe17c853f04aa22fa51cc07707560124115470990b21c2240bc895102d0ff61ba814b14710aa65cc8a3f045501d65c7846304560ff403a82a894ff2e6456f84a286f31f441bc48058e0a2012181c8db0605208e0fc832484bb2e64115850504b91b7e41181288c1b2344502846d115a1b7c30642ab9ec60aaa53ec04701f9204e3e5881294f718c41fb4a7993e20b7a2afc55f17292046338866f034118ae388881083430e7c11381a10c5516be4a885ae944302643d847f992ba1fe2051c5ad14410236051808c8b132e5c26a8589172d29de5978691163d0f265cb84d50791248627789208fe32cbc4ae87f08df31c8437c4a75860a118c032816b07f914365cb81710a1929065208b9c94e72da45ce857716d214b2537cb8d09de01842c742bf91a20afa14ac647171a376c6f18294830b14141158463030907e619886471bc626a40fc4a6d97161cfc16447c98b8e2b2c3b342a38f920a8a535cb8d0436218c34b4a69973a14ec20b8326911f24bc44749b9814e26e2533cd53026a11d24a9cb8713ee0762353cb9b082a139c26445cb9dba172a1d4cb870c3a17f2160cb9312a60ea211dc8af0d4d08be6f68def04762e2c2078b8d058208ba532cb9d16961c5252cc95d172908de11b85648f032e2c1828780921324243f54a5395e62be424d4a4b972a27bc32d88730a691e4e17c82470f25291e16f89dd11b323644124a458f8216ca521c5c50f5914962928b969483155c1f44a3f8a0a28e61af847a8bfb) (ReplayFast.packedGroup 6 0x23f447d838f0ff9201e412881100020e3c4038222911f2d2c5ca4885819e0c54482487d973a0d9c367483d819e0282380cb690e010f165c587510e7e212416482330b8a0f1441dc56501be1d7c22a47f38fe62e72416c5c50ac90a0e0b7846305051ece41687be82a3054448d449591a21bc20bdcb870b8e05ea1e3c1c10e7e0f1a0b3cfd11fa62afc24a8ded1bde25ac0b3899317161ecc3988b8c847723444b4823a8de70274379483981ba196c1714835973615cc547452f8a7e15cc214852e8d7f15cc5224637934a264431f86368d572e3403084f50f0d176e5cc836111c501f603e842485ff0bfc2f1421d87320e9456f85db0d55086e5c6821d0d7e086a40fc8ad172911060308440902f012c3694813813a14c237fcb8b01de03ac56585bf13e9146e06c851a8caf0c2c5a5851687f70cdc2bc832c85770aec5c74009862a13941fd855b00110e2e7f08b9b173a0934806838b0dfe107432b480f973a2dbc126860d08522e6a3f9c4290c1905ae26a816a8e9b1d345cb42e7837e0b9a0f1c1e30fad1f965c68dd9081e1d622b4c7bd1355138e17b856887d325144b08b930a7e14a460e83e889bb2e6448b81a084ff13742718ba682d710744a540e793de039a04dc18f0e42026a03fcb8b02d601fc13f47dd91621f923ecca910dd5129e45a8adf094d030e5c68b9905860ef406180328f8b2e5445a881e816f28b440940ad816e02b43fe47bb97320d7c241847a8f6325745ca466b8a76105c29546658cca19ac31f8efc86770cc419d47978cb628143f54787971a06343f943658aba19b477e849d06c9173e5cb889b1542173a3b3c88f125e170c1db444790b61a321c6c44707191d666f189a88b9f173c5cb473586320ff2391ca2d14c900760108023003a2e5c29c8a148e2b027c41e43179696252458f430f861e0c5c5d344a989522e5a389cd53087a34f2122c2450f4e2e2a380c82505a51be64f5872e8d7338d4725466797322e745cd85730852199c34b8b8e8d3b3bc419589b28d2f2e74131860c8ccf2e4c5ca860581ba251448e459d83d62e520b3c66702cd165670981ab0af911ae76e855d08d5158e2b1837c88d73eb4778832b1dfa19b42ce44698a9e260c1e942e192a221f2162c423063211a430342058846063c235860483d70b842ca808301ba033c3468b86817f185c0cd4083928a1a5c5c94067973222ac0f681eb058900ce5c7818d00661f145078067017d01fe03f808304090df6425837c8d2f25744b086ce80f701ec5c7468d93de14d227ec4fd171505460a8892489832814260462b8b461c4a306cb9d0aae145a305c2290f762e2a0d9c227033606ca2cacb9b0846037406d80d90a02228c5ce8b9916d217f453287d30b29179e38085e68bfb2e743e88a648b9f173c62485e68baf275c63789d48b6b1c443b3459f891606ac2cf459d9e261a3222ec1710fb1085e5cc82170e3e29fc22e43dd93ee0f72079ca3b115e03ca1bec61b06f9166e18c84c88b272e2c357858595961c443cb42db85c20b6c06e8b9b019e2e1c5ca89ef089a281429a8b93098225522bdc8750e6a266c1174543873e229a27ec5c70ba113664a4894d0d3912ee0368758895b05a43ee4467971621243ae4459844e1ab428f43fd838210fa1dbcc5b11f50dde38889f486af15cc4ef432f94ca2e6217fcc4f0bb107365c681cd00b6205a175c3f509b1025e1db809700420f2216ec0dd13a50b662b982ea852b2b7c4bc8b9a851f037c0b8844285032e5c20b847f08b506de0db88f709fa15ea137cb870d8621643108c3b0bf909865c585c70eb9097e5c685d70f460dda10bcab313d107d65cd85ad0d7106b65ce830b0a56098c5c74183973616b421f41678e6a06b4117414b92ba229a088c2ff0b09035e01580030dd502fe49c8183045502f63af8319099101ae3388b8f05022e740b38b99172a02f40228b8d105a03744188835037e01ac337865b12ba28145c383f705fa02fc37c80bb0d22119c1bc809d0b66091c1d084610792261442b856b0ae2183451f814b01be04440fa87e7119209bc0c780d6817f2e1c5cc81bf172e135420a83b7079200841a98483012e25b421285470a861ec40888a3f099211ec2b880bf095a1f9a05dc0bb173901ae32d8669008a376418e800b1a7a0cc43238de3052a38843298b870502402c5ce81671f822e645ca80bd171a20b406e88351aa6299c18a81350f0e241470e8e37065e3db44ae806b0846105435183791fc22e5c7d68e1308ce166c5968e29092e06ac37583331e5e16747a18edd0b3e0d0c10b406b972a0a045ce82fd00ba097c4ae866f05ba15c42b580dd062a24140b38b9909ca02f4416883504c21a4445086f906f2119c2a7898300d60ff44d08863051e21ea130cb9909ca2e5c3b282a91376153c121425f82ce2e6427280dd037e16c412f82610e4616b42158a008503196c5c78b870be505b63af83ae82cf05b45ce81670be62e3a0d9c85b0e9506161cf8a6482db05b40b385f3171d05b65ca882d14ca28ec51e882482cf196c5c340bd8cb603745c382fd0cc624d205dc691165e0de2058c3990941025e1db89ba811b2b2c315407998b623fa022cb8f048e0112032c4d50d4d011654b8b99062620b406e8835037e2a6c5ce86690cb62e1c01a8079172e135420a8097106a20b454b806505aa))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2c27e45898e7e07043c34503884628b43a64331866226a448788cb0675038607086cd0a0515be2a78b2f0a5104ae502812a8ad30c2c2ab86068abb1c9c117899c864b0c3449d8325098706ac261442b93521c34089436188560d843c245439732139423d453782be066a297c19b017907565c58acb03a914861b3850a8a3f286c5c5451d8b561d42289c3a50f7914465ce85730d2d142e2ab824d0a5d098642c826089db0cec4ce41d58b7e0752266ca0512be274a24aca050929130e713899c895b171c4f788fa89232b7c45a8926890f139c5114469971e38a40d58e3113f5044e08989a9121e232c4d8446182e6378c48787e51b8e26c21aac355172511065c58dc5081e27ca1aac89f167a15bc363419d8ca206720d1c39d074a194c3de81a283331fdc0bf81990ffe2ea41aa85ee850f05cc14344139e2a251a208cf1512ad0fbe78a867287d33c4c4ab43e38faa19921e9c7d51dfd0f462ae86648667392419943259c920c9218ec31d1c3d0f1618e8e2080170c7400540d181a2387a1d2c0d11c410e76068800a86fb142c70e4331866216621bbc3310c8d044e089859884232b2c10840c381862e3a019c033171907e60fc859e815b108c05643738a862e721b6c81717350d661f48b9c830b06145ce435795022e4a084c1090e490d1e29b8b9a862f1cfc43088471085022e51e808a862311045c6430995262e72181c72317390c063358b9c85ff0d5c5cd42fd965a11a2175c37d170d092612484ac85cf2cec2e641ad969606b2046c08d172d0b5e18482ea856320045cc424b849e28820a5c14b1739042e20b810a81eb03d45c3423b8d022e7210ec8d30a3d086617c85730b3a1802108c7110d4a227c59e8a70841f1cfc3a885b4840f23544ad874a83bb23443c741d5971621241bb419d8ca606720e7c2fd05cd068e4d582b0833b15a41584179971e38a40d5865c82e7044c323412783920be42b9859d0d61043e5c78e2903561ae2082c2ff171503f65cc84150f7503c65ca88b506e503a64a48b94817b27bc32d85d6816f0db45c540ad882a02b41f74025804a196c5c340ad83460d1a045c721100101de2258ba915aa249203ac73f0e9e1b4c5c5404389aa070c26640378e421042016c8e511e6104a012cb95111e010c0168b6912ba28142af8811148e27c403a80dd172a010c05e865b12ba223c2af8669005a20441c78b69140a291c4f8896f01e202b45c981f3104a000446c8a87173622d40458025016e027401b407592de0e3c34a403792de2e4c29c838f083a2a0410c83d107c60fb401b890b09a6133c47383c5171a071c188807500c601844914075971a048c03b84ed0fcd00de1158375000603f4119802f14da048c5c6831f171d0096290851300862e544ae888f0abe00b44088b69140a291c4b78b930a7227c41c787c5015219a432d8b9b083a22d404580dd013a1e74540821907c60fb4012801b00e900961158375006e1e241808025005e0d644038127024603a43a940f1972614e418388490c962a2c54083d3006e14843f440ad815a25745ca40bd972a25745c580ad80862e6c26a802d083a2e5445a85730116223c5b4866f0ce2281441288d910220e7c000838f0386166c056824f0f961d1c4498b92815b0c5c3f78a5f0b12028c49288e708d900b65cd8043083a2e5445a808b111e037407680f102121f4451e8b690cd2257450283170fde05cc5ca895d0f8a02a43e880ed01e22da43f7855f140a28f4120841d116a15cc46883ff13e225c405685ad02f209045b48b9512ba28142af87c5015210742b988d113e21f4407680f10fde25c41038211015a16b45c9820f147a2a1c45a87450df604ac1cc821d15aa2b6c1d2885300c61bdc24880bd005a071c1b383510d2902f60878adb0632166c05e84d5020a0eb400281d5105a08ca0bccb8b09aa06d42cd812b0e3a2a620b9cb8d15be1ad42fc87211002037c5308763090e06a40ce845b0c2220aa056cb950fa203b407887ef083a22d42b980ad02e62e4c20e857308c202bc1a8869482e704ac4968061172602bc34d839d0ded04ae0a88178815b28f43e8841d0ae61c7405681cf0e6a13dc16b40ad8e3a28f420e85730df617a45c581a909aa1b24529404396d2010a038cb8d15be188c165823280872e5c5ca88b51736022c44780dd008619a44ae855f0f8a02a4038824d171d01c61ac8a0512ba24542b981090482271c4708b930a9e260c52d83f704962e34056851d0a2214041eb805b02e601c2056ca050ebe22d426188dd0b5a0ffc47680ad124a071c2cd4043972e2e54021812b0fa61f4418140439726010c04e853f111e2e544ae87c501522a1c338866f172e28b445a823b11a220141ac86af092617a416386fb04962e3c0c7823307322e3418f85c503ba1ff2230c7b715be071c5c6404397162e4c5cb8a2d172a03742dc80ed0212090432d895d11c22a1c50288d10a9e260c1fb84610086011c1b387fd08d224bc1cc838f0d4a179a2dccb97172a22d44ae83588247048c31886de862f153c46f83171725022e5ca8a05172a022c5c9894916d2223c11e867111a2104c2af85b912de1fbc3e88810914f01844dc45b98abe25c4209408b972a28145ca88b5172a2574006801306ce223c06e85b90152022a194cb8b172e14343c0822286230c4419487528ffb) (ReplayFast.packedGroup 6 0x28c09081e3072224ca040cb9909ce06d45ca8b6916de2e7403284f7030a086421488dd17260b0c59e889f128a279c35e817c80672e64273803301c22e5450288d1018619a406e8c430ce219bc1398429171e06342ab82c3077a0c7c43188b7094224c4208835d011e23445ca8a05173210a427383bd116e12840c6855710c60c7c161844d172606d4133878b0eee2b941d387c30732095c243822b00b602042198520811f246c031808e818723445ca80e101860b4c5ce8b8f172a01a2061cb95089a2e4c5cc8b69101e2e3a047c129090d01a62b981e480672e6c5ca806901c22e3c5ca80330d2e2e742f94069889a2e4a019c0e1172a10c45c78b99089a23440cc81cd063e00cc3388273012610a4061403391a228145cc84e7031a06d416984210bae2e7443989f10aae10a41de803314d6023c04c806907b110c60708b69173a2dbc5ca8b8f03c9079e50288d10ee503860708b8b10921c4437f8b9511a2066413980e1172a1e5c5cd81e70ae509ce5ce87cb017508665ce8b9b173210a43f987a90431055e5c585c502ad03864198b8b10922dbc27e81e681872e3c2ab850b07662e3c12683670ac2061c13982ac809b196c3cb844d0d1a2dbc2c08b9280672e3c2ab818d0d3e283c06180330862013407044c5899e1384264411189a6151c1fa811088af0e3c22b44b391ba11ca0bcc00b02f111ae76e8ef10656269a15fc9e7057d112e772869c88572dbc4ef4411926224bc1ae877e84cf2d84133413d970e19340a1813c842b0fa410a8410876f35a43768d6685473bc438b82a285cf3b9c77c81fa857738fc15d8e3c83cf079c5cd81c8858b2e645ce84890d460c2c43142a38656263a0f3c1e7173a2cbc3e58b69172a25741bc85150c4e28dc46e87008213042411342a1887e259422884230b9d08a64ce822884cf27b417342418c5e184c15142298e4e172a112c889201a1bba10cc5db0d3d079e5cd8b8f170e08620e2c4c903c6060a0d1c7e70245066633784cc830b1d7c4ef4151928a1682014c029089a2e520a7c1c1036a13f20a6c6371e6d05266f1842a827b05142b1409b958e1592014cb951732018c32d89ef173600a45b780bd029a23544a781eb0ae62e740c2878d12ba11c425e80a9136d00a65ca89ef0cb600a44af853480532e645ca83b7172e1a5c80684191f5a3f845cd865b1eda3d0c7978fbf1096018c5c780290f8e14bc0cd8829105e13f43988edd06561a344ad885b0bc205242ef85d51bb63bc46a9831f02e604f46f189a9034500a65c78b99172a0edc5cb8697173a2e6c32d8f2f172607243cb868d11a2292c4ad85930bc2026c1208029096614fc53940299bb6002c5c78b99172a2e5c34b900d173a3f844f78f6d00c608a4014866b044a08846e382a10dd6099a04dcb95076e2e3c5cc8b970cb61a344ad85e11bb6002c2c9879716c21a5c5ce8b931496281446888b514062e6c0e48e29201a3f847b68f2f0136053c18c8151124a06ac32e8199084607140f38f5b0056261c55182c484cf0a741d2865303cd09065cb865b0d1a2e6434b8b9d1496234445a8797173627bc48c890d0292099c42d86a904821c1c2d6844b0ade15a45278a511201112e20186b10125071649588d1172e1a5c5ce87110896164c4f7865b0cd607140f28854889714242258b390805079e76e8ddb0e622e3c7a18b951b8e0a8414e85130cc211ac13181eb0a9a1a5434741e584c607ac2a641998a7e29ca0a7cb8f17322e5434b8b9d00c600a426281e70d4d026e5cb865b0d1a256c2c9879716c22344501884b173607245cc89ef00c6246448684ef0292259442d86a911f6240438389e1029e1d5c18f809b03ca2a7452881988d632d845b389ef0cb60e320f1c18703c617b2335c84b10be1abc335422980c61dd411480288d4f098c34d43b7972a2e4c5c78b9b0cb60edc346858190e6051a1b2ce290b022e3a0d1c513034626ac1b245e18bc2270234dc31305df07ac17746978f962da43f846959a760cea347c99f08d105264868148827b06d45cc88b51eb61f640158987044a2a8c3d583ad0279191e797898e8c0f269420845bd8cb60ede5b48646829327bc0a483b70b79041e08382a888271c5c20944f19dca13c22bdc99f0af60df22c0c99f0c0d06660cc85808d032e6437e89c489e30f4c2784673834a069a27ecb8b0e2213f2335c7110f91167672a859c8253029409681288ccb27c44ee464b971e118c51845b9919e16e2323c95d03b9070e5c5822303861e02311cb8f1c5206ac4da461190e614d45ca44138e72104a303ce31035624ea300c873148117e650283f68bdf244c37e45e997162b2c4608751148608ca07ecb9909ca03f2197c423082a0cba1bdc6e1127d0db604e876883770dec5c7400f9736004c00781bb06d9179e46e89f113a90826182817109aa06d410445cd9716212453645bf8ebe1a9a2b1c563170d069e0bd81a683bb27bc0ee43219dce165a095c12b17290bb626a832085d30bb45fb82e88b73225434742af971e1b2c15743ef93f208541f745b586621f946e342b5856a1b42230cdd908c113c64c78413042b18fc77c402f807200bc10a40cb814e01841ba80cb09e111765c582f708b916ae0df82f705dd167e0df8340819b171c06683dc8b370c1c42482e487bb066c1ee82268b3327bc45d44fd9716)) (q (ReplayFast.packedGroup 6 0x2e545c68adf172e10545a588b5062a13e40e082cb11a2020c09540c383822b7c5cb84151716171c5a588d113de040c502840d0a1e1e0c3b784ab073e183c3ad85490ec500be79780691e6e11ac7148e551fc23db401740b99f7e2e647d78b971c2621e47d987491f8a0a5c1f08fd5069614cc1dd863b0e5a0b34114402f972e12bc7a18fc11f5e2e5c709837d1e9a1de41c886831112259c7ec82970e863ecc15d802e81633d0c1be8f4d0722106a050c3770b6902665ce89690c4d025e08987130661021619783fa80fb19dc43c87791f661a1c7e28fdb073901ce7ec8f37126e0112031c0cf07e1017630583aa8093104419840458b220b441ea403587be0f945d340339f5e10c2017cf2f172621e41558f591eb621dc31d83e70aba172a00ec01d089a2e5200ec8d1003a2e54502802f16d225745178044805f00bc0198b9717262e2c5cd81b5173a2e3c0d78093065100760198b971732007420a8b9a803b2e5400e8a090cd22e640178b8b00662e5c01a895d1736139c0da84d5064500d65ce8b95003a28243348b99005e2e2c5c98033172e2e6c27381b509aa2e3c19188731482098a00ecb9900662e5c00e84151735007600e802f00662e5c5cc8b8b006a2e6c1048b69172a257450284e7005e2e2c0da8033172e13540248b9307ee1f2c02e865b064501763b28b9709aa139c04b83c90a9e28ac143404981ba0c8a01acb99005e2e2c0198b97173606d426a82fe803b2e745cc802f17162e6c0da8033172e13545c9876509ce2e54502801d11a2131c5c7818d0aae00d405c825d0246049c300402f972a02144ae8b690dd202143e58b9512ba2da44248b9300662e5c5cd802f00922e3c16d805d172a25745b4823d0126229c1b986710b75017602e857314ca28f451d8825140a108202ec1c909de0884031873f0daa01740fa406380c213bc2c781f480bb05740c380df142e1f5a024c02f173613bc0198b97172a02143e5822112ba2e4c5cc8b8f062606340f581c9022200243eb8063014208c4024863107f202a423f805c80c724143dd8b9900c2030c282822b0616154c23d822d116e068a017cb95010a25745b48a0511a200bc5178044805f2e6c0e4808516d221245c78313172a28144ae88d105ba16f45c983f700662e5c5cc802f0032007c0108257013204b43458129079203d416a806305a6011c2df88310ba2069438183990e02207c491402f805e2e3c5cc818d1736139c0198b97172604440e480850f962da44248313172a28144ae88d105ba16f41fb822113a620c4039857105aa02c45cc84e7172e141423d8837116e0c2c2a986fd0a8201f426787e701f203ec02383c107d501ce5cd8b8f039216ca022c19913a600941b9402f971e2e645cd8033172e2e4c0e480850f962da44248313172a28144ae88d105ba16f41fb89d3106201140178257013204b434584b901ea0b3c16a8073008e16fc2ee81a50a820e64219402f91a202145b48b9512ba28140198b970f962e6c1108b9307ee16f416e8b8f0626274c5cc818d09ce0724017857105aa02c45cc84e717262e5c282847b106e22dc18585530dfa1504070813302621d4c03e402f973623440428b69172a25745028033172e1f2c1108b9307ee16f416e8b8f10920c4c4e98045106211b45cc818d09ce04440e485bf043600bc02a821f0f4e08dc05b88ef0301086e5cc84e711a22e4c282847b106e22dc18585530ab6150426287e701c102c63318055145203e203ec93f04b602c403e41818e0612844568700824f0c7c132869f1032016c094408597362e745c7812680fb060410d808500f91046386875887db08d424e88890cee259c24083a708210e76176839c87ab0b1419b412389aa10ac506408f82261c3404740e1972617d437e812301c20fb41ea44319f6610c21f6cb9301320fb425c4433813204b453e87fc87ab018c491839904b608ac1f383d4844b19d411a8779044910461768fd9073b10cc19b43459f660d141ce874906ba1042219c42f058910c67d78b97073a1d2421782c5066e02ae0558687074e12bc7df44259de20cac336441b8ef22224341896706ba3f64208c337085e0cba020cf6100810f363248fd6868b0d1434243bd868a3f2a1d3c8410d090e764208fca87233d4c7b3437d9ea219e21b6c6510cb90d861ce86528017002c329435da01619021acd00b0c890cbe805864285db403432042d1a01a1912162d00d0c85080e4e9820313a90b0e5b48b9c850f2a3416242838fba089a00dc01b0505083e424820e80b301645c74065836a0192139c1130af509261768b968443107419742198caa11c20f2c36d1725075607581d483c725741ac41118ad604420e6c9a3171d06161b08b988117022c5cc417d88360922083c33106f903fe3af842480bb017423c402f805e04bc3fa82d101fd038609780cb80aa048a061cb9909ea041a052c25514d1023e14389a88103127433b40699dba112a02cc0a700b20dc202ec30b140e11ea01ac1b5063e00d2019cb9b01c22e540198697173a2e3c034403381c22e545c780330f1a2e74034403381c200cc5c7805d171e0c7c019806101c202045cc818d09ce2e545ce87cb165e25741bc82c50c4e28dc2438825014a16ec090405d9732139c0c681b50fae088418f806100ba10a447183cd0bb6121c065869f014a) (q (ReplayFast.packedGroup 6 0x214432d895316d2045a095cb8f005e2e5c5c981091eda34ec1bb8e1301a202843de83611c3611a41a18e291c6206ac5cd8415095e3cb47d78edd07a212747f086d50166272c2788b950b4619dc0958d3b1bb2384c0178b9b1e5a2e340ae840f0212028470d837701a21ef42348b8f03563db45c38b9717260d841a18edd07a2127420a8fe10daa371471480b31c62272c5ca8ee509e20cec4f58951095e044c79b898b0c4639543d98a6482573f040954139971e06ac714802f1c2634ec393817d016501fe5c385c100fe097a092c139024904265c6815d173204245c98b9512922e1c081891d030319541cf410997262e544a48b8d02ba2e1c48e865512922e640458103116a0422061c5c70e82030a04dc4b501362ea20aecb8b170e2e545cd8b8f0b7a05720bec00f0daa107c2cf415d848e0c5415e412d84f61694183828e81f313fc5ce40c98216105c12382f703720d04395804f037902ce6ec812d1719007e5c78315048e007c010807b17d60aba003c58d000d0106123815c805f01045ce802f0ae62e6a017c02f016605f40208b9d170e2e6c16c80e1171502ce0178b9502fa01045ce8b970a7609545c68b87171e03245c585c70c0a28144a288d11242279429580b303820c54185855917322a244d68adf116a03e437840c9973a09543168b9b057a0a34064417d805e11345ca415d85ee26fa09bc65b0df101060178b870b5e0102098c9fb09860cca096cb8b1b8a103c276412b939e106a093c65b16d2159a05cc13708fd01060208b9a80972e6456f8a2d131101060178b8713d602e42bc8b8f048e2e54020804b01ba23443974041805e01045c380e11715048e30b863281732e1c5ca88d110d902ae0e8817c80832e6c0178b87008206fc055857902460ee45c740ab80820bdc0df883f048e2e3a020cb8d008200bc5c389eb12a202ac2bc82df0caa2e5404588db07fd02ae7b681271e5a376469d8dc5067639545c68b8b081e384c31180a11c360c947738ef11df207ec79b8e2906ee03443de89ab054601045cc8fbf1f5e0674212849d005e2e547a18a870b460df47a682351fc20a6419e89670d0e02e2020c04105ee06fc0178b87171e091c1dc883f0af2048a020c1271e5a376469d8dc5067639545c68b8b081e384c31180a11c360c947738ef11df207ec79b8fe106ee03443de89ab05460674212849d005e172c31e8391172e12bc7d78b951e86168c1be863b05320cf402083a71f6602ac1de87490ae60a5c7ea86891eda0d2a094c38309a1049e0348b9a824703741708c691099044e7d78b97172a3d0c2d18675046a3d343bc888910f20d12061c73d07b901a65ca806917322d2c5c68adf005e25245c38a050abe129c4b984dd0caa2472034c0690ae600bc5ca8949170e24745c7850b0bee0ecc1da87c080d32e540178b8713ee11bc7a1802f172a168c1958d3b06ee384c06880a11caa06743de89ab084a3bc476e895913f219d45c389f71c3637645c68f6d087a18144688fe11aa62e3c123831502260ba41718b8b060e070420785c701c224a40348fc1150e030c038406986562e5c7d780f5095e106c1928069046903d65cb84150a960cec23a8dc510ea26f426a837a80d301a41f440e1913e2b2c24c407f85162a22017cb9b170e01fc5ce80e11726292c5c6821d0a7e00bc5ca865b13de2344502876702462e3c12684db0a160a54296830b1732108c45a80f50c05048e5b787ea81eb1a041b5885a80ff03845c385bd172901b60df82f70a96135403f806c81c32e6c0178123173210645c68adf1f7e34ec5c98f2f01c22e742b9825506ee384c06880a11caa06743de89ab084a12747788e1b1bb20b645c58dc5081e0cec19282a3171e188c1738b951e863cdc45a837d1e9a0e447b6888906b61a0c7f0838b05da0ecc1da83fb0f820b14224842f01b6220c7ec82590a02259c1858fad01ea128a091cb9301c22e742b982550fe62e3a036c1bf05ee05c422e806d08bd044e18a8247057a2e6a07dc9bd076e1f62070cb9b171e091c4688b87062a038415e857910da2e52070cb8f062a091c4688b8713de00bc5c680ad060e0ba406e8909140a2e52056cb871716040c2e38acb11a227bc221870b080a19540d3408797322d2c45a8adf015a085a025c2f7050900be025802f17262e1c5cd8b9d04aa03745cb854b083a22445ca88730d19012e5c3802f01ba23444f78909140a2e52013cb970a962e2c26a81710a1a06fc17b865f08ba07fc013804b12861c6422a808700da2072055cfaf172e3ecc1de8749085e0cbc05583fa805f2e6c0178b9d0ae62e5c5cd802f17262e1c5c78b9d028e292c1d983b50f821122017cb9b170e2e3c01780e101f613045ca40e197362e4c017850d172e2e3c5c380e109822e5207dcbf7077103862a582470cbe138a017cb9b170e00bc2bc88d110da2e52017cb8f005e038207ccb9917161c7c3cf86090352183a07ac18f0c4903865c68b95048e2e6456f8b871716171c45a8315151223444f78103140a1034250850f09ba100447484fa805f2e1c01784c1172900be5cd8b87005e15e4468886d172900be7978dd91a76371419d8e130142386c5c68b8b081e0c345c781ab1caa24ec1238b9b06ee03443de89fb06563bc476e83610cc219b424e8b93170e00bc070828b09f22a240618b9481c3) (ReplayFast.packedGroup 6 0x27bc021846d1729010e0018b9b03920c6c5c388b316d231cc27c80dd0d1a2e52013c8b3001e00565cd84ef03920132006c5730ec100163a880408007000c0028b9d0ae62e6a002c0051735002607680eb0cb2161a002cb95170e000c4f7857908d9000e0028b9b170e00bc00180430b8e27bc0048b970a962e740528255076a0ecc18087c100a50026004843d170d00260178b971736000c0028b8f1e86384c69d837701a202843de8dd91aa603d470d8b8d0086103c186813106c20d0c0d5802707c63b7477283d307de05f46e28057172a002420a854b1eda01145c3802f172e2e6c002800313de2e3c07c8247015600343d883150012005446e837f096216b440488830d66109c28d80a705e20bec02c887b04da118c09d810c802b00bc5cb8b9b000600145c780ab170e27bc07c8247001a05f43d88b950086171c20a84e5171a284c23984d3099e0054000868d11a2040c5438655095a089c2838398808b3f0407e804500da35a46b38875137a050409f837b04561d4c2a9887080db06ac5c6840f1c26376469d8e290af9005618a8009172e02ac1238043082a152c3e08883012a029c54482b5025a21ec14782b7120e04ec3ed400d8f620c5420a84e5030620e4222800d002a03642748b691509015e055810b0a420ed40e9834680a72e5c20a8445075e260446e875f02d2189447c846508ad010e5cb841509ca152c5c5806d0cbe143402182510b5901165cb84af1f5e3f844c58044800b00145ce8b97173610745c78b8700061b3c1d983b50f8217dc5ca808313de14d2026c5ad08a100160028b8e804f103c18689cb1c522672002cb87087a2e1c5ca895d000a03743464005862a2e6c5cb8005083e2e1c0018b9500a613e43e082470a9608f45cc8b8d004e305c211804d0b562a244ae805717322e543cf808b0562281454386ad07321db42484057816e037c0458a0502062a1c356805701e6089a02bcb8d17322b7c1588b4b172e114c04383990afe01c43c1849080a727bc4ae865b0f7e0882002cb8d1736000c0138315000a013639f81c109f100165c3802f1736000c01385c717322e344f78315048e2a242d58b9512ba2d2c5cb854b00a600bc5cd8315009a1f0405380c9005e0c545cd804d0f82029c43d8b870006009c2e38247151216ac5cc8b970a962e3402b8005173601343e08b8d172a0ac45c68b871736000c0138b95047a2e645a587210eda066c35b828303d22a1c3a8405389f220e41d787bf02f61d7c09380530ac9015e04a8247172e152c05b85650082037c5098353054e09ec27584df08c60bec09d8906809b2e5c0018351171a2e1c0178b9b004e091c18a85ab15122e544ae8b991696152c02b8b9700060d440008b87005e2e6c0138315048e2a242d58b99172a2d2c2a58b8d038227bc2e38041000a01cc390876d0d6e089c32a817b0bfe1d440af804c80e72e341588b9480af13e441c873f13de171c3df817b0082049c029c00503dd013645581ed06dd00165c385c713de2e544ae8b4b147a013c0bd85fb0bfe1d4404f8005056a013431883c30a6e276a027c6590301010641d80b6804f2e5c2a58b8b004e197c2868040809b049402b822a808b0854003c37d083602c4315823480072e5c001800701f22e3a003cfaf00062e6c5cb8f4317262e542d18f2d1a760ddc70980d101421ef40178b9d000e2e64027853b083a095426c81ad008a39544d5819d1c362e342078dd90daa371419d832507c6127476e84f1046a3b947f08fbf0272262c79b8f4d0532259c7b6807c808b2e5420e8b8d170e01d4326886710a2097c36a89f70b8e18740ec83a3096e282a003cb970006001c07c8b8e800f2e3c0d58d3b06ee384c06880a10f7a0d8476e86611726000c5cd8b950b462e747a18fbf171a014c2078d531e5a3ebc70d8dd91c5211a471883d1093a19d40038b87172e000c5cd804d1729001e72a82d9127637147b68ee509e21de411a888912ce1a1c76e8d3b0676384c714862306563efc7d7859700e63efc5cc8faf172e34ec5c38597134a3cdc7a688791f663f143a480451faa0f347e9834b15662ac4003863a80e726947e8807280a7000c5ce8b9b17160b645c98b870cb62e544a2868c809f2e5c20e8b8b0492080406384d502e214ec12a81bf05ee12ea001cb8f170e01ec327815d005e2e6c5c981090166171c4fb8b8d04aa2e5c074853b082a13940858557015e2e5445d887f11ba2c1c57a8b0b114a20d41fe8123019a013c029871b056a04b409482b7000601fc154407b816604245c6815d173601ec01740c987360e5c08f407b97262e1c5cb80e90a7610545c7824d0216155c057807b0192002418a80ab1106045c46e83810b5a016405382b310f6202417482fb04da044c2588a84822f2e1c2e38b8f062a093408580af0156220c54480090aae01ec20a890317262e5407484e5106a284c1fe84cb00b2029c4bd81a50aca134c26782b3057221ec09487a50f4226645d38af316462ca41d4813b0712222c1544113972e0a0422d813b0a0902ce5c38b8d005e2e5c5c9815d02122e6c0958edd171e06ac7098d3b0142386c7148e31082a1b5405989cb1dca0ddc06887bd08d23cb4278836106860f4424e8dd91b8a0cec2e38fe11eda12bc2078faf172a168c33b8f43022608d479b841b13163f043118a3d1caa)))) (q (q (ReplayFast.packedGroup 6 0x2e1c5b48c43173600bc5ca80331496127a019cb8713de212c5c986210d8625140a98b8b02d615d2017cb97172a015c0178b87001a019c0028c431732065c01980eb088d00ce5cc8197040e1162017c00d000a2e1c4f78b9700ce310c5b38b6100ae2e640198b95171a00a4036800d170e2e5c002884b00ce2e6c5c6814f0aee015c5c78b99188627bc27780411a760ddc5c68ddb00920e941b0800d00ce15dc0028f6d172a015c5c78b97173210647df8b871f5a3f846218b6913de212c76e8115028a04f40bd802b02a216346a98b8b1b8e3cbc23a8731020e25dc347802f0cc20f447a188230089010603888d1000a019c5cd8437171a2e1c0068057172e212c0a78577172a2e3c4f78c4316ce2d845cc803306aa2da402c823300820e041b380730616136a039cb9911562e345cd84ef040a0e6c14f831e80e305b421f88dd00b208cc44d85cf04261b143548b8b047a01c2036c1e711a2281445a82eb032a05fc37286e304e201da02bcb87000a292c006800500ce2da42bb8b97170e2e541aa853f13c501065cb814f09de0a82019c38d170d00160338577001a2e1c0198b09171e00145cd8041170e27bc0df85f70a6a2e52020cb8b0b8e015c5c385f700e900165c7806700662c045838b0915ea15dc0068b87173601b45c588590b8e01cc20e89ef16ba2d8c026831500ea03742fb836304d207040e98b8d0096010429c8367172a1d545cc808b000901d65c389ef0a6a2e52002c19b172a2e2c2e389cd0cb2089c00287f880832e1c02589ef17162e4c19f80410c4222643d287a10a3a17c2039c00d170e01b45c5885917362e3c0338033160e15dc5cb808d00a62b2c388889b171a0d8c06e89ef10aa05ec0ab823280db2e3c0338577173606fc0198b09170e2e544f785f70a69015e0e081c90e122e32020cb871716171c42c841d0cfa14ec020403380ce15dc5c38b9b171e27bc02b8033093e0ed41d987c10bee1842019cb9b170e27bc5c78e551dba34ec1bb80731b8a0cc41d28361079e2e2c006885900ce15dc5c98f2d00da18844b186c304de3ebc7f080dd0bee354c1b181c11eda2e346ec82c9081e0cec5ca8f43133e168c05a89770b1a26ac41183d11dca13c424e8677046a1de4444803310f23d3479b88971c520d2202bc00d170e27bc0398b8b0b8e21645c78e551dba34ec1bb8dc506620e941b083cf1736019c2bb8b971f5a014c0258acb0e222e346ed81c1087217647f08313067617dc361885502f62e4c79781570fe61e545cc8fbf0d4a2e547a180db01b23db428080570a2e226c50e8233133e067c3058977062226ac23583d1116a12741c38225075a01543ec407397360b62038c4ef038901b65c989630d8d019e5c3806713de23441ff8b9480cf2e1c0338797172901a656f88b513121c7c211865714fd019e5c38067172a2344502886b128a21cc5c98539173610744484067801a2e1c5cb89ef11a2019c029804b03822e3418d8b9b0ae620e42eb8b9480cf0b645cd405d9716171c1ee80c303bd016602c8b86800b22c43bd838f0dfa001202cc5c302b21b0403c405384c22e2a026cb870c2a11f2025c585171500360068b9b0ae5010e4e48390805f167448f400d972a00345cd81bf005e2e3c17b81eb0b6100be0068b9b05b100365cd8573170e00bc021800300962e4c006853f1496278a006cb9517322e2c01780031596081c006404b970e03845c5400d971610245c3865b13de2144468868d001a0584357402f80062e2c5c3802f01c22e4a017cb87009600bc5cd804313de14fc3b080dd01b2036c308889c80972e1c4f7853f1736010c0018b8b1596171c02e8b8d171e012c1d983b50f8217dc224806701b610dc12c804d00b20592026c911052217b2025c53f064e146c21a843700d9010e02185731735010e0018b8b1596010c5c38b8b0b8e196c4f78b6902c62144468800d01ce1aba021cb8700062e2c02680531736010c5c78b8700062e2c026805317362b2c2e3805d171a012c28580af076a1f041a3805902ca2312021c06900862e52036c7c100cf220c224404b972a2e645a58a2d00ce27bc4688767150e012c11940539726101c029405d970e27bc0018b8b1596171c0e484ef00c20c6c02c883902f6234425681f10d8208cc3858193033e046c2f5844300b901365cd804d170e27bc2b981c90636234441c8909140a2e5202bc9ef11a223e2026cb8f005e2e340018b87173601345c68b8f000600bc036404d97162b2c2e381c10d3227bc5ca895d00e22e544ae81d103a610745c581c1009a27bc29d8acb0b8e015c1b38b990a3628b40d687c10b5a0d441a6881b153e295c52a84430bc621742f781b680e32e4c029889f165a04a4382815a80db01345c389ef17162b2c2e385f700b2110c427817b149a298c52b870b02ea23e411988dd09e611445cd83db172901661838851107d014e5c984d7017e2202026c5731735011627883ec808727bc468846d140a22cc48480dd0ec100365c38b8b0b8e19ca001c04d11a22e1c00180bd1729000e0218003008a00345cd404580862e7412a800306362e5c5c38b9317362e742b98044809b010c4688003172e2e1c0268053026e2e52029cb970006010c0268b9b001b2e740068605172901365c98b9d0aee095418d8b87173601164f781c9093e20e43084043970e) (q (ReplayFast.packedGroup 6 0xa2024cb990fe62e4c2268b9b173a098c5cc87f31726168c7968fc1003a395433381cf1e860122033cb8f172a021400388b300ce03e45cc406782860474565806717362e7420e8263003a2e34306802880cf2e4c16089e7113e084414d86a8800f22cc5c7800716d21e4a003cb8f17360214459801d171a2e741318007022a019c0038b8f010a22cc5ce826317362e540438b93093e0ed41d987c10b65019e7d68b95010e00ac5c987f31732019c621819700a6009c2f94067803a3db4042808717263cbc4598b9b173a098c3f98b991e8610647df8e55009217ca029c85b0115012676e8dd902f20f3c5cd8b8d081e3714029829d1a7a1f94024833b0f7a1a3c1b28066811709040d94007810a2b2c0478007116602145c78b9d04c62e6c56587110fe62e64045889b058e12a42118a8307660ed43e085b281172e3c4598b9b173a098c042801d15962e3411987510b8a083c04580ce811f0afc5c94007916602145ca8b9d17362b2c388801d171a1074003808f11662e3c5cd8b9d04c6127c1d983b50f8216ca047cb93167a279c4a2808f02321cf42e28a18811f2e4c160852313ce227c0aa408b95961c44144875d0bc607042cd4087967a279c44f861e810b2e6c0428b95089a2e3c17a40838142020c230406787a2019a042cb9b171e2e4c5cb8579010a2e740a383b3076a1f042d9408596d22e3c17a40839a7a16646a9407997361de403c407f945e0e7a00ecb9b171e007417a407d9386039c2c3407b89e224ec04b858280cf2894278806680f3259c1d3805700ba021203bc423145a1b3a033c23500cd01d64b3805680170c740054073878a002a024c049078901c603283c480d308d402185a300d101b6190814c80d33cbc422406791120d6c341804d07f6259c02b82c480930ddc02480a080cb11840b9814880bb3f641ac40599fb20b4202bcfd906d1013e77383d2809b3f84176404b9fc20d72022c9f906f9010624e837c807f27e433a4033933e25da018ca95170d001e36a8006805f026c5c5402980d22e6200dc0230035009e07781d4803f2c845a18b1e803337b46f7823f0ad900565ce8b211686123a007c019003d003604780a080132e745b48098800f28144688399173613540df84c9063212544928b8d116a01945cc40038006091c5c74005973a001c2d34003970e000c0028b9d0b7a2e52001c0031729001e63b848880072e6c4688005173a25745c389ef00122e2c003800307fe1a3445980dd0ec22e3405688a9151100265ca8b87000a2e744ae8b9b037e0bdc004863501ba1a32004c005173a2e545c389ef08d9001e5c38005173a2e544ae868d170e27bc0048b8b10b2171c026800711a212340028b9d04ea2e545028b8f12ba196418a800f116620e45cd81c103922e34006861b0aaa1b94371819502ee10ec2e4400f970e27bc4688005173a0ffc5ca400d971621641648a0511a20e6424a84a1186222b41e582270e061542004c005173a2e544ae8b870d1a2e3c4688005173a2e545c389ef005222cc1ff4007800e2e1c0028b9d172a2574346400780122e3c0028b9d172a25745c389ef01ba193c32c8655062a003c5c588590b8e005445989d1139a0b8c0e082c9000e2d2c02783bf0506089c0f983b1116202a437e887b0ea208cc05b86ed0aaa1fb401340079caa34ec004800f08822e1c3278d531716371406e80051736005445986f51bb20cec5c7831505c607040e88f6d13a22e5432c8655081e00345cc8fc1095e10542728f431c520d940038a130b5a029c06440079a760ddc22083a5171637145c3833b04e625dc4d58edd1dca0f4c1b083cf07a20fbc7f080531f5e171c42c89ef00ba25ec0f88f2f0f7213c400340278fc216da00ac005172a2e1c5ce89ef08d9003e5c78b870c9e0c5432a865901ba00145ce8b9512ba0034014800f06e62e640c58b9b09aa0ba42b58571082a139446882f3007e11cc2d680a710de047c01883930a8602e42824009971e00145ce8b9512ba2e1c4f7800d171a00240198b8d06262e744ae89ef005e2e64013814b09d2140a004cb8b10b2171c0268b9b03921aac5378b99001222cc37a80d9002900ce5c68b9d12ba037432c865500c22e6c46686f5173222cc1b9402f9736105446886d51166175a004cb9d00120dca007c8b30daa003c5cd841f03f9009e4598639004d001e1be8d3b170e001c20d898b046a1c9c7ac8f5b10ee03ec51c848a801b00145ce8b87172e2cbc4f78b9512ba00bc51a8b9b001a22cc004869111ea195410c8033117100365c38b97001a014c0028b9d171e2e544ae80290d1900ce4cb879a805f2e3c0028b9d172a25745c38b97001a014c01780290d1900be5ce895d165e22cc350800904761f343e788f5033612944ca886a80530374475400d970e00145ce8b97171a00345ca895d005222cc5c7831310721a32014cb9d0b7225740ee86590caa23d405d400d839606c4025400580ce15dc002800d16d22e6c5ca8b87089a2e4c525849e801b00bc5c3800d000a019c2bb8b97172a0d545b48b9b00522e3c3f98069173100a6033800518862da45c389ef172e00345ca83550aee00a4308853f064d00a65c6800d170e2e5c00280671736310c4f78b95005e1c3c2118429173200a455184030c2214f4185849b0e3a111c35b8832805f00140338577001a) (ReplayFast.packedGroup 6 0x2e740508002801f002c5b4800b1166000c17c85a9171d002e00580871729002e0018063001e2e4c003800b007a2e342078b8b1bde37b43d787b50e8e2e5c5ca8b9b173a257400a4017918e031417e400f801e2e4c003800b007a2e342078b8b05ee37bc6f687af048a1ed412a88bf00de075c1fa83f313e22e6c5ca800704aa1d1c5cb82f7131a033c103857300ee14fc12a89410fbe01ac04485d703c614a446b87b313b2238400f8b270711003e5c9803d171a103c5cd800f00320ed400b40199726002c5ca8ded007a2e346f787b50f5e103c5c58b9b001e21cc00acb9d06122c9c5168015037e0e24210806b171e18a2007c09d000e2e2c17b8b970a1a152c03f865f0385002e5ca8019001627c4236400b807a2e345c98003013a001c2078b8b05ee01b401e8b8d1726018c5cd8b8f081e2e2c0018085037e001c17b8813012e0274067808d00060064067803d171a00a45c9800f006a018c5cd8b8f081e2e2c04281bf000e0bdc409809703561d1c7d6809d1e5e37b40f08edd0dce3d0c714807d1196000c0038e130016059c4b586db0dd60c747e08b8d081e371c4688f6d01061ef4330858313f60f445128079111208d403d8e550fa2019a03ec335146a28dc468807d02660e82036cb9712fa01fc129806d173500d60018007081e2e2c12a83b50e8e2e5c00b4019801e000c0038b93007a2e342078b8b173a09541da8747172e005a007cb99001e000c0318007007a2e342078b8b05ee2e4c5c78813047e37bc6f68245173606fc00c877d0ae216ca00cc03d171a37bc6f68245081e2e2c5c9800300c62e3c00382f710262e6c5cc8975010a06fc117809d047e16cc2b88019006a0f641a780d3012226bc046406f972614fc04e81e507ae0314037822e812f103c5c582f71bde37b41228019061e15c417782bc80c7091c5c74029972621cc5cc8b9b12ba2e742b98028807b2e6c0018b9511a21cc45c5840f00c628146f6803c80b725745ce403d83921f8c18d8b9d12ba025c1858b4b007a2e3c5cc820b00b6091c0dd88a2812f108c04f85a680c72e545028ded0e622e2c00180a1173a2e540e4840f0db625ac18d806306162d2c01e8b8f041608341238863055d018e04a800305f2072418d80a504962e540318b9301422e744ae88d10cca027411c8005172e04445c782470a62025c43585710fce2192052c00301422e745ca895d084102865ca82f90ae6095404b8b8e813f0be40e4824b13a5026e4ae830880c7000c0318247171d018e0e48a1f05f2018a024c0030092005c5c9844d172901265cd82f5171d005e5cd809b000e22fc04c801703ee011c06f8b9b0fc62e340248b6911a22b2c221881505a62e5204dc2f5171d01265cd80491736004435f8b8e809300245c740179736026c024809f0ae6004400b843510fa29642fc8b94813f1afc5c7409b97360bd45c7404981322b2c04e82f904aa033c5cd857301ee03842c5838f03ca0ecc525804881332e6c5c585f3171d025e0e4869b0f31022604480e301ca2e9a04ac0070005023e435866501ed023609983f3020102162b582d681032e64273842d031101fe128897e80db2e5c5c5850d0385019e2dc870080a7104c31f898e805f0cdc459832c805729940cc807e804f3b74036401d97162b143d285e280132e74049850104c615cc35f80170bc9001e5ca80091726001c0434009800e2e54029895d00ce1f2c013800914ca28f451d8825140a1082004cb9b00122e54029806712ba001c0358a05084100265cd8b99003a2e340038b9500a6019c0138009172e12bc7d78edd1bb21e346a9846100e637144d880711716103c0198661109217347e087cb1eda08840158081003a2e340038b9500a6019c0138009172e1f2c1108b8f171609d4424873f17321e344ae84e5110a02344f7865b024e171c33d84bd062e21a441e89ff005e02145928242811b2e3c033801d171a001c5ca8053004e00245cb80fd03d6257450283f700350206778832b089a19b4797868f08d6020403c88891e8608d2015cb9717161cfc01580d70b8a1e8c0b78565090a03fa00dc2f9048e0e8400d837480132e2c13a88490e7e1f2c4ae8009114200143888a37168602dc41289130841009e5ca805300ce25740038027004a28142104027804e2e54029806712ba001c5cd806b140a1082013cb9b00a62e3c0138b990aae024c1318573097e02bc35f402780a62e2c0338849003a2e3439f87cb172a25740038b970e222b2c01384670ba6023c13a895d16862c0c489802d0119023e53b866f140a1082045c0df0885019e0338b9a810b21c41544067971e0bd2029cb9b173a2e3c131857300a6127c1d983b50f8216ca029cb8f00ce2e740478b95010a001c00e8b8d172e17cc1038197104a099c5c580270e7e2124565885b129e014c28f808b08421aec2f489130ed60e12047cb8f1732019c5cd408b9716009c28f8849129e1dc44214085973a2e6c2b98b8f0109021e50288d113ce25144ee408585f219fa033cb9d08521442024c7c105c9001e5cd8b8f000e2e2c459804916d2073c067404997362e3c0038b8b173a17ca014cb9d0a7e09544f1400791662e3c0038b690f25001e5ca8b8f010a001c3998b9b11663db45ce826300ce3eb40248b8f173a019c2928b931166098c5ca8085003a2e340038b9b0fe6))) (q (ReplayFast.packedGroup 6 0x1a4002806f17362e6420a801300022e340068b930a9602740f582f9022200bc05182b30016000c034805b013a00045c6865b0ce219bc03f808b14ba0a3c2fc80308017002c06f805b00022e3439f8069007a29742e989130841002e0458a49051e011c046827f08e6179c39d40098006007c5c982f900c61bca003c00700062e4c2a5809d00120ad41234009972a028400180011bb2002c6a9806500e601c45c6800d081e004c6e289b100661a3c1a18e29026a3cbc69e81f907c6001c2ca804f00a6010400a8003172a002402d8b930a9602742fc855f06ae0dd44324015802a000c09a859503f2009a00ac0430095004e0018b930a9602745c7805d003d00365c7800317262e2c2a5809d00ba007a005c07b172900065ca807b172a006c5cb80010152081c04380148003006c5cb800d00362e5c000854f001500365c9807500172e5402d806911a2026c03e819900fe024a000c003171e2e640c68b9b09ce2e5400d8b97048e024418f805b007201a401588d1014228142fc809b05ba000404180990022000c0348b9b0f22218c21188a3039a00d402880168003000c5ca80010142016c2fc8a0500d2234416e809500362e5c0488b9901360064005800301be2e3c0c68b9500362e5c123831f00b601a4183830504da1bfc15680150f21002e0188039171e091c015832b1e8638a470981ab06da3b746a9817301a2043c3308ef10cda34f4006858313f6256401f8021092e008c3758fc11f5a2e2c6e28acb06721b640058f2f0e6e0114422833d1e9a1a0c14c80128033000c00d8b97012a02445c7824704f20be2009c96700ae004a000c00300362e5c04a8091171e091c016800300c22e3c5cc818d1736139c5ca801b172e091c048831f00b601a406f802500062e645cd806900722e5402d801b172e02445c7824700560d7c0c680a700020a4c0c28081003100060018061171e06345cd84e7172a006c5cb8247012a024418f805b00d22684156827d17161e4418383c70092004437f80b7044e00040e380290f4e1f5a012c121054a0dc431880770f2209b406e865b0cde209c008880b033600940478031009a1b742e8402d84f20be200cc819003100ae0018b8f063e02542318a75013e09f40c88005060e1bfc04d801480372e54226800317262e3c5ca80a100b617e44688069140a0b745cd801b000623445ca8069015601b404a8b8f1726152c04e805d00b617e450280390076025c015808506ae093c405882711e200b423186d680372e64273818d082a006c0018b9917260d4c241879d018211da01cc03917322e5404388b5140a00ec004805b11a22e3c034807b00da01e4331831f019500e65ca807b00062e3c5cd812f00aa02bc3188b9500b60c7c0c684e700d2234405082dd0d261e2401c821f0391012e7b6804a815f2e5402d8b8f00d2149c06e8a0508410216338866f010902b60438084801300241ca40ab8012102a033c00900cd01660048058801f002400740178012005a015c00900550016004800481430024050409f8012027a04dc009013500de00480368133002404c40978012025a048c00901210226004808881530024181403b801200ea052c0091465021e004808681270024513408b80120de2042c009010901f6004807c80f7002403d4079801201e203bc00900ed01fe0048544802b002400a406f801201ba036c00900d9016e004805a80bf002402f40498012012201ec009007901d6004888c80d30024161403580120cd2008c0350011002e7098b8f1c5206ac0054009973600240018573171e1e4a004cb8f1736000c0088093001100465c9844d1729002635f8011001101167788edd06561cdc022405d82e20c1413b880c80972224240804a808b181c034403f807e01142d1864680973ebc5cb8b991f8212bc02540419e5e3d0c020400b8b06002a02cc247102a022c03f400b9396002c4ce404d812a0c7c410818d03b6078410f404b8d0601d4025401b80362e1a009c01300b20172025c013009a012a041c619170d005e0418017173901a60348b94807700ec2fe40a3800e221a017c00710ad004e009802e800f001c0014013865e004c162406780ce2e72015c02b173900260098008809b004c026405980260162050c5bd1739027e3258b9c813716e45ce4037806e2e7204cc7011739025e0788b9c81231c545ce40898f622e72043ca2f173902160d08b9c8107260c5ce407f930a2e7203ec915173901ee3c68b9c80f3230c5ce40778b762e72037cb43173901b61698b9c80bf2d245ce40498fa62e7201ecb27173900ee51e8b9c806b1f445ce40139736004c5c7402593e219943fd89d880272e544ae8a0500262e6400182f516d200942104029971a29bc18f805e803f001c00140138006004c0148b948027007c00982f91726148428581d301aa1462014c029089a2e4c28583b5009100a6001824d0aae10a42b98b970e5202bc2268b93076a2912009c013015601245cb401f972a000c22682f5171d006618f8b99031a139c00180950b5a01840c28019038e088c051821f00762e2c3d380470b122b2c3d68803020900665cc818500bd00562498b9c801f026c5ce400d9aa604d4006400b801e2e342078003001600545b48b9d0131005600180cf00162e6c0078b8d081e2e2c00188b3039e2e3a007cb9b001e) (q (ReplayFast.packedGroup 3 0x1a45ca805b140a1082000c007000a2e5c034866f014a01fc0018b93013a000432d8b9b01ba001c0028b97171a01a45ca80890bf2022c17c806b00622e2c5658058800f00145cb80490022066c0338b94800b00142268b94800b2e3c5ca800d00022e340348007000a00dc054800f0092297c0564005800a00440248007172a236c0334005848e001c004844f01be2e5402d8069000a017c0378b990016000c0068b9500b600045c68007003e2e4c2a5809d060e09f4159881317361054009873f00d2044440a8015008e0074429826b040609fc259401580062054067806914f22842005c003000e00242278b9500b6) (ReplayFast.packedGroup 0 0xb9b171e000c17a8b8f000201f45ca40018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000004000000000000000000000044010000820000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000004000000000000000000000044010000820000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000004000000000000000000000044010000820000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 59, 76, 86, 90, 182, 205, 207, 219, 234] 0x4000800a000004000000000000000000000044010000820000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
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
