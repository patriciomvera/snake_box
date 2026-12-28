import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13c8c8)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb155b2b4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11be3026e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xffdf825e)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb956b236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13a844)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd85a9248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13de74282)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13583a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11f88e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee5d53a8)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x117e2826c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13f8ce)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11d80a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13b846)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x140e7a284)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdfdb836e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12d653278)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x139e6c280)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1368bc)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbc5712e0)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125643484)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13f677282)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf05d9256)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13be704de)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3ac728e3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x103e00260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13766727e)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc05792f0)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x12964b276)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615428)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x138840)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd1d9c336)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1288a0)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba56d236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13e675282)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12b826)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1035ff260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xce595242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x136e6627e)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbf57723a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x128649276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10de14426)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14167b4f4)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb4561234)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x1762744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbd5732e4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142854)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x124898)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1418d2)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac738e3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x122894)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1348b8)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x13a26c4681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12be50278)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11c63126e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x128820)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13a8c4)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd8daa248)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13de744e6)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac578ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12f82e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc658523e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeedd63aa)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b66f280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcdd94242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13666527e)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x5702e)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11d88a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13b8c6)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11e635270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1de3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x116e2626c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e6227c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf4de2258)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12589a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfedf63ea)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb7d68236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x124818)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x141852)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122814)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x129e4c276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x134838)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc357f2fc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12a8a4)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1388c0)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x101147) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c668cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x130830)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee1cc33863)) (.fork (leaf 0x1111a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd9dac248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13ee76282)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144858))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc758723e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13be70280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728e3)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xced96242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x136e664ca)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbfd782ee)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11762744c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf5de4258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbdd742e6)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126e46274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1428d4)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc037e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xff5f73ec)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb8d6a236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12363f272)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd0d9a244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x137e684ce)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6d05a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12e82c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x10fe18268)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123443e41cd839a21e228bc87f0da61d5c39c45138dbe0b9222ac87b04da236c134426d84da21ea03ac07508aa21da0ebc87903ee075a27ec1d710f113c643886130a0a13c2279c39d110513c643884070fde148a277c23b046e0b7a276c0f906ce056a242c23f09090aa638182a90e1113ae07c831a89d3220c2c884e39062207a244c5750af2122226bc30d0982140425d44b98cca1c0a25bc1d711a60742257c77d0efe0b9209ac879078e064409a81cc895b21ec34987ff0d4d12a617184a7876a0e62250c7530eb2223a244c7130911123615586eb09131c5c17a4485847a0b7a241c877076a11f60398198818f031406382e888e71af436082e4834721dc0d188c1033d119e355887a855721f437382ab0dd50eae1d585a688cb0a2414382de87cb21fc35d83e488c70b5c43f84618d761cd222fc27104ee0ba222ecd011a210f6e1ed8b5e88b70f6c5ae445987b62d6a22bc3db16b111361ed8b5686d30da4537444986d229b221ec36914d510de1b48a68886b0da4533437b86f62982219c37b14bd10c61bd8a5c885f0dec52d442d86f629621c1c383148510ae1c18a4088530e0c51f4427870628f2212c3831475108e0058a3288430f3c4f2441f879e278a20cc3cf13c1105e1e789de882b0e144e14397872e26ca1fbc39713610ee61dc89a487a30ee44d1437d932a0f441be898687e30f444c143ef90da10621f6c86d082d0896435822481cb219c07243eb8caa22021f4c87f0e6224ac39a43e790fe1b4c1f2c7570e5d0f8e2b084c70a510f86440864f0f5a1e4a1efc30308861b2421c43dd817621ba1edcb5300022d521ecc7ff07af011c43d43d58f021e0c17243bb90e214a44798526872b26ec4de838b889a21d21c1ca37061a28e21bdca5514ae03ea1bbca451176291a1baca7114e604ba1b4ca630642299204bc473012e21e20d6ca25144622e44ff400b8016284c510400b87aa06b41e789e7077a27641dd89c9072e26e41bb837506f60e0c1c583690016343c68689488017002c4ab436986d225921c5c38b12dd0e0e1c1897c86f70dec4c6437586ea26721bbc395135506b61e783bd070a0e5c1dc89fb13fa27a44f589e513aa275c4e589c5136626941eb837d06ee26144c3898112ea06b44b943d7932a263c058886e87ab0f3c1de8385141e28444ff83d313ee27944eb89c3137622b44de43d393fe27a445a89ea87a30f444b882f912e50f461bb8974879f276c18989dc877b0e141dd89c6870b0ef41e7838506fa0ddc4cb8999132226144c3898112ea06ac4b943cf8772269a1dec39713690eee1dd83b9072a26a21ddc397136d0ee64cf800313410e5e4d68303135d0e561ba838513350dd61bd837513150dee1c1837b12f50e0e1c5838312d90e2e1c583951a1a342c4a34395801625521c5c36912c50e161ba837d13110dd61bd837512f10dee1c1837b12d50e0e1c183851a1634244a243858016254a1c1c36912c10df61ba837712ed0dd61bd837512d10dee1bd837d1a12341c4a1437d801625421bdc36912bd0dde1ba896706ee0dec6828d03127d0dee005894c86ef0da44ad437586ea0ddc6838d0512810dde005894e86eb25741b4c86b12b1002e433894a80130024478800a86bf0024477800a86a70024476800a869f0024475800a86730024472800a800f002446b800a800b001444f80068643001444e80068627001444d80068007001444c80068003000444b8002861b000444a800286070004449800285f30004448800285eb21b4434888a85d321ac433888885cb21a4436888685bf219c435888485bb218c00542db90c2002a16cc85f00150b4640b800a859f19ec00342c78cf2001a155c677000d0aa63398006854b190c00142a38c82000a14fc63d00150a6631d800a852313cc003426189e2001a12ec4ed000d096e275800684b313a400342538972000a119c4b7000508c62338006845f1194003422d88be001a115c45d000d08a622d8006841f1164003420d886e000a105c42f000d08262168006840f10ac00342058852001a101c427000d07ee212800683f3108c00341f18842001a0f5c41f000d07a61f8800283cf0fbc00141bf87da000a0dcc3eb000506b61f4800283570f9c00141a7800e0f940024197800e0f8c0024195800e0f840024183800e0f7c0024159800e0f740024137800e0f6c002412380060f64000410f80060f5c000410d80060f54000410b80060f4c000410980060f44000410780060f3c000410587760022081c3b90011040616c800881ff08cc00240fd84620012074c22f0009037e116800481bb08ac00240d384520012066c20d0001030e1058000816b081c00040ad821e0012053c10d0009023e0858004810b040c002408382020012040c0ff000901fe042800480fb020c002407b8102001203cc07f000901de03e800480cb01ec002406380f20012030c07700090176032800080b7018c000405980c2000202bc05d0009015602c800480a7015c002405180a60012027c051000901360278004809701340024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14ae2958870855b0ab443e4859800219123c8c79111011a9e1a9885887971a9c43d435f86be0f2a300c60110f117f62fe88788dd31ba443e421180020842375c6eb10f91abe357887a8d5b1ab443d46a98d5221ea39cc73910fd1cc6398887e8e671ccc43f4339861a0382157c2af10f90ace159887c85c30ce417042b1856221f227ac32109e92176181806690b70be401447378e6e21fa11ac0050469055e0ab887080bf000c02f415382a621c2272c0fb10da139225dc30d097506760ce8876833f067c43b419b833621da0d0c1a110ed1cbe397887e84cf099c43d47938f2622023cac7951101149e29388708a431484438483f8a5221c2291c52310e11e5e3cb8880904b0d7c42e426f84de21ea132c26510f5208e411888280130024432481d903a220a301c60310f120862d388748f1b1e34440481f904a220a2ffc821110517ee40f8882817302e443740b7816e21ba1cdc39b1105164e0e9887883ab075443c44b7896e21e221cc303087110a62ff8878879b17ec43c432f80120f32194c329065e223220cc30d0b26062425d84db10ed0ee62148419145a06b4517886f1426285c50183b913d2025c4f5441994261062327cc170c9e306241ec8790bfa2444300415582aa21c2121c87f0e8a11c41f442418482090c16f48178c1e112c24f480d825203cc0ad47f790fe1cbc49386748f9f03b40b481648a3f2a9c2b48aa880a3015c028851e817b02f443747c990021f7449487d48f4b1e944c944198832286a3b8c77119a91f163b88cd2872b0e544df44b18962273a3dfc7f70fb91ef643a85d90b5509e65e28279178d1eee57d85dd15f91c6660b871918311d6e100875b01711ee6039886e8caf21fc3a486570e621a1c17242a390fe1cc415186788f6f091c07482488f6b001417447b39672080459b47ab96122c2c57d8afd15de235457346b3978a1acc5e345c78b8e21da3d4c7470e8208e412347158c1a17f2388c0f906451b2612788a10495129e3f5871e88f70804316886f06de011c0ad44238e2a1c44447441f894e220a20ac36b022e0d421f9c5010a120b92100c86f04010f4e0c9819105bd0af615e871910f909ae135887a879f146428d82e4877b0be41f943858a2a1434172438390ea16bc48485aa844b21ec191831b01be19a4112437b898a169a1bbc6c90d8a0b9213ecbc504fa2f1a1b4c87f0e6624c4397400b86ee1ea41b4837b072e294c1c1841f082a002c1c283bd079e28cc51a83d3084627ac512847b1379108e4e189d7084627a451189cb015221ba211c9e513a6278c4fc8a0b1426287220ac41513e6108c0d68a06883f108c0d6841f1416287c0058a348f530dd453e437795222a3c3d48a7f06ee2a023d4c397149e10cc224842b86ea29ea1cbc42b0f52106450f8397083e28323d4ca310832284c50d4419872e282450383d307730df44f7439786fa10544fa437d88321ea43d5839707721e941be47ab872a27023d4c4b113a11e96437898f00922642003cb45000e2d1a3c7cb7f000a2e023c0c87f171a1a645c7477f90fe311c3ad8c448efb1df44408ca50fea329a3bec871194a0d746534771910233443558cce8a3b33c41af8cf2884333e40048cfa883f10544fc842109620ef44ea4415883e14741ca84148a3b12c44e9437594e20dd443c851d14e51d763ae8b7304462dc23aec87b16e219a45b94199833221da289c87f0a260b94344872e8eab21d44178735899a169a396c0ef02d2058a395c16d0076057a258c9cb00ea2732255ca23144a12c425582f48e532efc5e98bd5178a2f1c5dc88e1175d1c9e1fd849a8103056c040815e8e470bd418982e88e431004295471f8fba24b43eb471d8b5a21d2385c4cd0b591c063f587da8ddf32241968c8a8ddb22043c989210f291b96372887c8b4b169443a46e7850a09fc17446e395f62bf42f588748dbb1f5c48987de873f0e7c44146cb90f6117c174803d08a91b0e3b6876f05c9149629288708a0f04bc28388788d631b2c43f46ab907a21d2349c0f703311a46345869105c919f617982f105bd04160028105020608d233dc87d0dd6248437646798dce21f233bc78f110119d639a887e8ce7183443a467199121ec4645466f8faa1dc4440466d90f207dc08984b6896b21fc37084770e5d06d657d81b515f912ce25984b5111d16ee43d85bb06d615b4132815b01ba020417445138dc2144a2d0c87909fe16842fe466b909a13b443b46598d020b9232bc87f0dbe1a0439846558c2617f2327c7250e3e0bd2321c8bd02c119063bd877905c909a6134887a8c7f2ab456140bf817e21ba31ec2d3111918ee377887c839f073c43c463582ca22fc0af40c190de07dc0604633898612ea1a7ccb9069e32ea315c87903e6151a30cc67f0e6d1816060886e80eb01d443745f997d22ffa2e8cc510672314a2cfccdb0b3d02ee43781f70175171647183a08b7f174443b45bd90f211c430045bb90f60dac13445598ab233922cfc55919c516763d587a9111d15e643d836b04d515d62c484ba8adb0dac0af455f8ac6159c447455d8d5e23dc356455b8e42223a2acccdf06a63382257c4af1039155e2cf859d05c9155628287dc8a9b11ac24d454790f206240e6454189f61f82117c22f05e914d64388523121a1482297c6610d4d147e07c836702cd07460e88878891b) (ReplayFast.packedGroup 6 0x248c233498389820b922b5caa70ad62aa24c0c03b02b925fe38682290e0525f60f181dd111912f625e84ba92eb17544ba494590ee175c4a2497b899a21c24bcc4bb05c925de43781f7016d25d62ed888e92e7303c611497196c208645b1496f90f207dc4b6c12d03990b3e43d865f0e1a0b3c35742058a46081441f496b87e61f5a4b4cc7112cf320464849658cce1ffc35742bd857a0ba24b1ccaf06e632c24b0c8670efe1564434842b0b3e11224afc87903be19b24aec6610c921db442c495b8bb20bd24acc1f510dd255e56c8aee92ab15ec2904953888610e24a8c43f0871231643c81cd118a164a1fcc3f90779253e43e8653107619e24a6c44b0c36126a4a5c87903ba07b425b420b8c261eda103c20b040e12724a4c821045a1c7210cc3eb043221f2326c73f0e96167231bc64d0c6d251e1aa8035048d251626c85ce9287200c00449418c1a1ede27b860682af21c43db88f102ad143e1fe83bc8a17143c28582e48cb7191c32d88588f0b140c27f82e485df1e141778882927f144440387d4926313fc319492d89960bd2163c795058e19da495c4cb0b5124a63b3876905c9249e3248858924b1834282860692431eb448fc7af05e9244e096811710e2141c32a4911905e17ea486c20103e61802321c64302bd241628287eb0fc123f610a821091ef063c0c682de91e70bb417582de82a7054c461815491e305a40b682e88d571aac44044a78a0a129a477c883105a1dac2fd48ed805a04c442d48738ee61dd417248658cc221623a3c747059a21f2431c87909ee1834301485790f2143c23c83cc902731ac63d445798c230f422b47b3983630b23d2cbf318191e3e5f98c068f032f2c5f04007800e2ed23becb9f17691dc65cf8bba889b11343c0476196022c5a3afcb01163910d621a8aea8ebb2b54575472395aa2bc2216c42d15850dd61ba8a9e8e432a1454f471586ea2a62331ca85153110be1fb87b317990fde003878f176d001e33183f7085e001c5b446638eba2e821fbc66307ee219459746638aea218c58c45758a3a1e94581451d886a1df45764435886a1d7c56b4435885a1c84562442d884a10d4557442586ea10b454d4375884a0dd454344e7825a21e408b81330e2a21c2014c00f001a0be402184ef005109fe14286b50d7209fc39144dd8a161da418684dd098a15d220ec7610839106e409841a8793215c27340e78792039a1bec37d10e50f461be8a1707a2198c515442586fa109428e8a18869f0d3c3b8486b869e21aa433c86710d523ae6438c9691cb321464b48d7990e3252465cc851929231e6338c769183319c63a48bd986a116a45dcc15185122e66098c28916b305461348ad9826309a450cbe91801227e5f58bfe913b2f045eb489b97862f5a44ccbc117b1225e5e18bd8912b10f45d543db96460f6a449cb2507b5224657c8b0c91172bdc586488995f22c3a443cacb15c1002e0058aba910b002c55c4873942e10921bec87306fa27c2439c9ed1409108667484208893339c210443399d233b2215cce719d90e5e1cb8aa287e30e5c550400b872e002c55243b987e22a221cbc8730856112421983b9072e2942439c3f1151921b61f88a8a884333ac210455999ba15623b8cccd0ee121ae66587708f8b33243e24869998e1f121a7cca3069d219e650834e8c8b327c322477f993a1912258cc9b0961116e621845a88b3310422c45d1987e17443bf8c4a8ba3174462b47b397661e3e3ae8b9c887b2dbc21e443796da10da218cb6b08611e065b3842e8ebb001c3c0878f16ca1d745ba478f8f1e2e0a3c0c78117210f6e59a83da884f2ccc21344179662105a226cb2d07ed001e432844d000e2cac3d98b3a800f001c5a44865962a218e57f87a595d21df6569875f95821c865558435952e10b61ba8a82884b28a41e843758cc60dd421a842d1492289c212437586ea29d2331ca150a3b27b4500439593020e5222ec97f0729108622e84210a3a33da210c42119fd117622e86630a3a33d2331c42119f90d3e1a78cb70efa32b21a7c34f198119163228cb50efa32aa322c34f197d12c62588cb30efa32a2258c34f1979116e22d877f189d116e2e88c5a88b311643bf8c4c88b3174462c445788ae1dfc62444578ba2315221ec43d08ae1d745be44578f1e2e2a21ec781173110de21b843d0eba2dea21ec78f171110de3c08b96886310c421b875d16f110de3c78b8688631e045ca442f885e10c43ae8b7688631e3c5c2442f8f022e4a1edc3db085e1ecc5a1442f800e2d42213c45b084e1ecc5a04427800e2d3a20bc459082e1ecc59f4417800e2d321fbc45707ee1ecc59e43f7800e2d2a1f8c3f1087a0ee4526843087e30dd453c43d187a210dc217842714950f461ba8a76872b105c258839507ee0f441f887a489a3134443a42d790de0b5c3af887a81c30c3409480f301c118de00086890cc619121b8c71f0fba0dc443d452990e215943904067860602240398066899f21c43f584cf0a5118ce18686328b5f0c3409380f501c10f8e1f188708b5b080431b44a98952220a0e9c879039e231c0e943a390ea16bc47e85ac873b220c1d188d3073915762ae887a810f0c4c04343a18742220a1ccc399110521861d188828b9f173c43b45cb8b9621da2d5c5ab10e916a62d4887490bf16bc43a45cd8b9a21da2e4c5c910ed))) (q (ReplayFast.packedGroup 6 0x21a44e8877e906b20d44124a638852246c2fe4a618d1a282a52fc21910b10a0e5e28283178d29763618a5b8c96216252cc0fb126123865e3828117891ece5e288e1178d115e3d9845694af21fc36b872e94ab1a541e746598d0e1962513c12d144d1dee28c877b0fa912b643d86670959240643c83cd1202180a485c5cd1216172a529ca4505ca1a543974a518b06114c4a8447588ea27ac50981ac949f11ac21f85831481293608d811f05bd292e40083850fa911ce2398952922b24542d24a4990ee2b943dd8a4795de2c124e6c871080e27324dcc03311bd25a64f889688e531ca44dc4a0b948e21fa481c87f08ea282a28bc87f07ce240c28b4a478e72240c39748fb91f621f2043c0c7010d0c6e18d80df0645291636886d505c9290e34a86d10e61290636a8453087128fe07a847a8ea30a1c10a82370ea1275e440882f13ad28f606480cb0652031a3d5cb0b0f562b945774a3b83aa22cc0e64a358c3628d251cc41309f313e41e8c3fb077908b61e8822d05e928de199888c946b1d24203849c946721fc3638a318e8a1cc2517c7470e92237a257c585095d236657d85e915f905fe12588d9049105f60be817f11190226044808b05bd28b63a386749457308c6488c3119021164514c9f118e1289e1b5815a944303dc18f4447888e0bd250fc47908ee0b92458c0b7116202e2268c88109a21e3250ec59b1157213441342af90fa0acc45582ae94371d1c3984a099412015e43d803f06d609a402b856c9433183c225849a942f21c41aa8a10942b1f0c00182e890af215c43c4a11806a0552507c03b05d128363328858915f20bc41347738ee6249a0cec877034222bc0ce48a5808e21ba0b0c161114a058a505c7490e61282602385ba940f0b2c4a34a058432192c15649278d02249a4cec88105ca21cc4ce49fb93f621e2501c03b140307f40ad49fd89ee20fa42bc62d10ad1d963b28849104d27ee3168862823b03ac08e833893f30f7403180b693ef13444404587975e21ec5e78bd10d662e6c3be418b91060edc36985fe8303161c0c5887682f72a9c554817b03020ba233fc87f0cfe27d63a487329367085c127484b8192032c446466990e213343f58522895f220c42584ae844719a4111887a91bf091446f824c92c703bc0b481608dd30c8417a463b90fa18ec374496190f211c441e445d9102258c64188eb13a225821dcc45d152a21c4540892307722a7455849b192c6258245ec9b11179115e4d989b108ad12c64b184b08ba326c42e8486d88ba21b2226c971089910c64b88430886f25c421b489592e222521f8c45d07e10e5622e83b886eb0e5422e8374872f11741cb43f788ba25c41ca83f6800f0e5422e8971000d10d622e83950869147622e83950a3910be1ca845d12e210bc5f04715872a117438a4575872a11742ba8b16885b11741ca842c884b11741ca8424835b11741ca81ac910f002c443486792c6219a1a7c963069d21ae4b1886a8c8b258c322477f92c61dfa463c9b3118d23064d988c088b326c422c445b936230dc22d49f39366318a4f8c9b318c927be234846d05c927b607b833893cf049c09582de93cb03e40d049e38f562b3c56c49078fc61f9c447452990e214a42008565120d17a62f485e505e9278643a857f13bf17641c146cf93860b8444646cd8d9a1b3c17249dd86ce03d40ad452b90e214ac483c9070a4923260ae88c902c9276e5e2827f178d23ee3a288fa93b3220c2cd884d1039275e3b289210f29275643c812d13a707cc0ea49d19922324c3388c7918f9273e43883fb139b186c29149cb99121f0c64549c9872a1174212863f085a147c54a49c78e8a11bc39849c58ed6207a4e1c27304ea223239dc7570e75270622f821d04dd26fe0f989bd81f2058a4ddc5850b1a21dc0c581f309f926e643d827917a526de13c8bce935b1564434859f135d161e2c38874910b1fa43ef400b88ba22144da89ad001526d64918a7e936731741778c5e88bb291444084d1148d0e564d98395081211724d9c87108ba00e41ca49b198760b3461c49af99de10824d6c3b9072d26ae09089a986ca0d424d3c1e512f620823e1c7c30f820bd24d2c37306ce1f624d1c12d025e1f5a4afc879011a257a4d0c37306ce1f7a20cc2e5098a0e1443a82e50d8610624cfc881099626763248676813f0b9432084df09ad026e04f809b055900ae021802a93371dac413422184221d44110887b1333201c1e5499790e20b941f984c1040900ae015885a92570e2c22582b087d721f41f588fb889619e231dc8fb0c7523e64c988f9125526561b38350925721d42eb892a932721d42eb84cb0e39264633387a68b5701141b780f90256056a0e8c8790c46186c0e8811310e10976410825d0b551d4610f8210859b0b343a8887c931f00bc42d498d83ee21ba13dc27b05d125b643c81f312d9262e2b082f484531c0c167870d04520bd20bbc17712f9177e553817915510f4657d85df15f90df628f8a950cc506b61be81ad07a125ee0ef897b10e926265e7898797462ee24c2caa70aee2aa24b2cc890f86322a491caa702e22aa246dc96510f50c7e18f88db0645131e43884c70aee20fa375c42b089115c65538571155117865688ad8897b0fcc25e422d95f6178457e4187846208b43754185830a061c16f408780e2021a233c87b0d52) (q (ReplayFast.packedGroup 6 0x10b655e80970e2a18fc4da842c96871d743afc75f082d2d061ae87d6967f23741224b3d8fd61f7259dc7e90ed61f5a59cc0ad05d101562bf8924809b013402a863481d703ac0718338966f2ebc3d98bb0966b335c42a8cd896672f6c43f86d717b91eae57a87aa91eb127c47a84a2957f17740d9887693070fec4c14abd957a060455f49e390ee2b9c57989e294f7042443d841314f52a7e63e8c1f153d2cc6019827702fd2cbe5148c808d1f1a2434782e4965b00e41234b2b91021eb43cb4b2989f61f72593c77d08131d842264039881200e44384b2590f207d453688c4964711bc3a486870e652c7601c849a947311bc3478a389633025c28f887102f627443024b1795f606bc57e4a4783662b3c57e8ad9148d1c1e0fa812103be02341e381d88e0b1c1c4998704961711c45854b0d85ca291442c4a7b94f6119a4f5c0970152284c511842493d32c3404bc9e913d6025c437458f95b62bbc55d41818302163c43c4b15951e2ef2372c87d0e9a112c3724b0f8b12162c1724b0d942606b2585c61308512c0e40087630fb517b631185ed039d2c0647985ae8977146425d4aff8826143e237850e95f321e4307883c95ef21e42c6883c95e32f143738bc695db105c5828b1a95d72f143748bc695af023c1744a9f8ba231b2467cad71039109e3a284268de313843d3407b855a01ec159442788961bc220bc8cf082d0f6e467888915ea0f6c5848895163e227421385f9151e22b45de88bd17a6232c5f38a9f13611136467844c95d3233c2134893919e224a570c8cf07b50fde46783f6800f233c003442f919e10ba56bc919103d2b56165887c95a71ffc3ef49698d1a21fa459c87903e6073244fc3a707522a8a1afc3a906bd016e43c83c71165016602c805b03310c9e07c83268e532e8c5df86c7112e2f9c44f8bfb115a303c45e8c23119611644b489b08d8f2efc39444e391061b1c2714acd90de011c4bb4ac591061b4c40e4ac38ede29ca2f0cb090f561eec2f049d58ede129a4b6c335066e0ba22f4c5e910e922ce43c89d5116625b2560caa70af62aa235ccbc50d722f1a55dcb07159e1d7255ccc6918d9285619b8a1485230814148883e93f71a3c20983ca84fb15fc4fd427b978a2f1c13e827a888f111c43e4ab78ac6159c2504a15866a2852041c87703ea067c0418198888f111c24647138c46208231dc87d0e2618ea55ac07d033d1dd63ba86328c3321fc3ab8618955f21e4097862a914f01c405e426f90f609bc453826a955b16442ca82e4955721ec1b7804704c925e626f84ba92b32564462497190fe1a341f2493786de13aa1aec35d11021fac438490183e604b427648cf9652188c593439792e20e5c4398a9c872f0e5c55a4873954e2aa454a88ce8f1b21cc4bc42538f1a24dc33b420d841a094c172421b8a222402108c21b04212a96438860d0cd113ae1da84ea87f31a1c1fc402b824a00aa2c7c58f10e92a8e0b7816b11191106220843895431c0c4978704921f1f7c48787d4953f2fec54dcc91181e32046118459145128c6540872110e22ac4491471b90fe0ddc51844af8002043c1e98185110612bc43b44b98db212e20fcc871080207e22adc71b0ab515864388561099220fa54cc08f08bd0126024886e952f00e41de4a9387b2056a31dc6510c7507e60fc852a92d71a4451c46cd8d9a297246ac3fb0945073e43c81cf116e0752448c7eb12d51a9e41986a6911322444448afb15fa2bcc57388d515c927c634b87d684571274115849a923b220c2fd891d103d231e52985fc88b722042ce888f10661e42218c45b118d105e20b843087e30fc455a4971872e2ada463c9f1118d10f64f88c72886f10dc4b8843d17592a4621b8ba8951f10dc5d34a8d812e21ba42ac855076e21da53bc09710dd188e311887494a7025c43745bb94a621fa02bc0570b7529c63618a7694bb043c52e4a438216041c34b8a4a88e7043423940878042021a51dc10f14e1062e1da818a93bb290c43f411d81c604724e2c84d10ee0edc4f2497b938a220a0f2c1df03ca25ec41f402b811600aa4e3c9c710fd257609489dc91f3077c0f2897b0a4523b647c887483a3183c0e846838d06257231bc7670c6d1dce11f88ec8e230ed4388409f8246027a3a8c2eb0ea11ba635a86e70d721ba236fc6df0ee528de6448c8b0dde28da07fca3b10f1037606e80ff063913fe2c484c109fe12ea390c86d0e4129062c18a40951716542c88a898d2e1a541724a879092207a05fc86f017e22dc05c4419883221d2542c84d0bfd2a0e049885c94fb130441044599862116253dc69110f513a6441878309d129e6095885b808a216a53bc2e5070a136c2c08a72905b1dac416881e94eb21c41fd866894e7131425d4a7182161af43328a5c907320e441248ab8b0a22aa4d3c09f05c9245643a89151041187e43a861f099a24544d34a6f87ea0ef2520c4431481027e08681090b02027a230c87f0e8a1182536c093012a0b7a460c6c30db922f645e88c094d72e6c5d1428391c20a0c4464605884a18fc49142c385861c6443e40bd90de02f4453860494d31d8c3ff890493e7307c2e8c9f3185e1742533c61314c50346068886e94cb21bc02380ba931715944c5429185220bd2161cc17058630624e8ca251446034443749af910231a46368c8311d6219c2ac89af0b3e) (ReplayFast.packedGroup 6 0x2c02366c10b02461b32449c107172510de449843691432b8421b4895912622522accae1112910ce2ac843288571564215474d8e9a2282574c74d17f92b263a68bfa87e30fc45644397872e2b22563cb2115d12ace5598ac694f72f2c43c44af821612ba205c40b10f129765cf887893f72e7c43c46bd8d7a2cca4b5c10912d51c1e0c48706929f041c53d48a58eae21ec16b88a504d124c64fd887a8e53042c52e4473820e11ca043c01f010d136e3b487288117160426d4029811600a2343c94f10f917b60c085ec89a31344440450f8d0e143a173cb2310fd09f613e8878823b0b9c08e43ef8b2e1da426f893081cb27dc07243ed80920fba106c04907d907a60f4820c823f047c5a64417963e2c6c574841697e7188c0ef85fc92a7114c4a9474f8e9e20d22bac11502220b7a226c57508992e5e6118c0b172d28ee51d83ce97e32ef45e94b4b90de03445a547c3992233143e14beb8d1a1f525f4c62d0afe181a427c19900ca0682004c84f0011102e316857f0799092e205824a97cf2c143af4b85970a163a515cc03181518e63a68a2a8837106c31c4be58eae236a5f1c46b08de0b925f0c1bf05c9298643f875714c12b2e5b58aca92cf232c4b34bdf8c7e1c8a5eec75713f5109e41d842697b721e40fa818911892f663ab868d14152f464ad85ca87730ee45634a3194622b1a58ecbd116392f0e23b8a8896c714445b14b8597862c124c4c9891709291e019824482f718fc0028a4702f52f5e51280d714452f3e34b869514e12e4e0868b92969b02545a64bcd83ee07625e5c471173d2f2651180d916f12f0e3dd8ae697831fa45ddc7630fb92ede20986408ec31d842264b038fd22c0a595cafb15fa06bc595492d925a1bb25dac1fd016d15c65738b05157615c446c41b395f62bf446c81b3035e1ed25d9cafb15fa06cc0d7845e975b1a345ce4bab887a32023b0c7c50ec12dbe53b846b08de1c4a394c58116dd15ae4ff8a810ad618fc002872896d72e6c43d8bb104f22daa55ecbc5178e1ae455e45718ae218fa5abcb5709351ece54a89230a3918165408871152a248c3024587963a1ecc2c34ba997722e520f7c1ef09f911766118bf708b2302c21889f308b92e9e58f8ae8974332244b68c8a973f15fc307860095632ac45634b9d8fb224e43ea4b998d860e143ee456b93fe2a04438863f012e15ac25549b384e226ca5cbc459183e28a42e889ae972b2f3c58e4a1b9436091a302c6630c7d105e54784170c091a6634c887e972721fc235871a972309c411a44f589b21ebc26585d709e92e3e22c8b7294572fec4658c0f14552e364ff89eb10dd2e2e31f8ada8f8b18fc3ae459f8f8a167a593cb270f012e263ae8408970f2f3c5c2cb1d17ed26de4db8b1c96ef2c6c5bb4a2b945626c210dc62d04352e0e00284aa96fb28a46628b7c97032c6c20b4b7f85d2117c11a4b7d990232443e1c77f0f852dee1ae87dc89c7220c55684e296f3036c44648858ec622125bbc41716eb262458e48a3849e228c1264b73919628a44b3c96713611e46644879119152dc650f897096df137c53947738082022c3b94029805a00a25b6cb6b0f1d0fe620683f896d71df43c04b698b02160c17248b1916221ba39ac87510761cd25b3cafb157e2bf2004c631001128ce43f8a8914652d6646585f916b1158643884fb0fd615825b2c88f0c5210ba4b5c10712d52d4e43c8b0f15f116662cc8b529087210c4474b638c5a181a5b0c8790a0a17f25afc76312092d7626689148a4b21c42b284010a492d6e0c081890bf92d6645688bc8e2721d41728581098a1c4c3364b578406127a1bdc44b10760dea4c4cbb110f62e6c13c898889b7143426d8ac296ab0f4c1cc4b5388a6110259ac41314e12cce3258864929f112c4a74b2b957e0ba24dbcbb110f62e945dc89b68e771aec39d46eb975e2e943638bb90e9a161c5fd86ea8ca322043288b2a963318ec22346798c9619e254bc3b7076a207a537c40f079e29bc17246eb981e2c746118bf70dd526b657d8b048d231a4454b48f586260bd2155c8f5135a127a0c3c2ab030e0bd20f6c1ed10f1001e003878095ff1a1428a8afe95c711bc1fe849a95972fe460541ed83b607b40ea48fb8c9623ea55ec6b505e92ae643f86bb0eae1cda54bc413152d1bae6058459183e28a42e88c8118da324463e886b191a156432286eb10d321a42cf4729957a2c62302cb33166a1ca222ecb35087a2ae422e4097957a025c30243db96662cd41ed49af966a26ba4e4cabd012e27224d8cb3513611e06599878091432ccc45045f9966617e21bac09706e9001e04b8abd000d10d604b8abd0869147604b8abd0a391c5604b87148aeb025c55e8574884b025c21241ad812e06b231fcabd0c7d221e55e888680172af40058acb15c5156659a85588b3f2cd42cf4b1d96662f92564cabd15912b1e55e8ac68e9b2ccc5f3440b88162c74127440b8e9a102c24d494f8e9a253a39dc68d0e752346441886111a20e6a58ec2cd16392d460c081891079256e2eb895a969f21fc3a284710e612d360178028969701c405c49ad859a091a39dc74508e21cea217c4710c0d0fde55e8b33012e0fdc3c08b37085d1f0e59a886b13591e464b683130f8513464fb8791127213425a4c7eb0a0a1f5a508c35d0fd628444384b4792da0c725a2c68d0e65)))) (q (q (ReplayFast.packedGroup 6 0x84c10847bd888a1ef2658c35502fd32be138824d048a1a6411d835d127a327a656c7ff0ec6243a48bc57705e9229e3bb88a6809f058c027815a879b10a448b83cc927b24f43ec4cab986632a6461815c994f03ec0ad4a8591062b14369893b150932963f5803510e1237643d836f008e23745554ca38ed62d22616cc2d14610f5e1f383d710dd276644186d3150a24ec4ec4ca190f20f4c536896e80cf01ac03346a1899a20bc3ca404585be279c022816684cb088c3508264993f23cc64ec21d126d326e43f86d514c1325e60888bb117a232c433842110d21dfc64acc91190228a422c8c8794563092623cc4710e9229e3ff868d121d163e0058ae715be163c44489e3158e2e0444a8a8f1746227445347f58fea2202642c6ab105e234263fc2d70da6282a63dc03b02cd31de3f486dc8a3f2ac428f8a3094430ed45104c638ec6318a63ac64914190c960638a3d064903a643d80e904e21b22297c7570a5d22be61085d08d7316344574241878e21e4120858d10e909061e3824110e221fc43c85050d7131ce1c582ac8483090443a424b8d92092a638c2e908be08741374c6f91e20ba40778160933703e40fe81a48cd701241e542418cd621ec1e3887910fe11c443f87570da61a34397417d82fa017a015c241005503b60768c4c8cd70f1c43f86d310fe21e42c6860f0b7a08044b08117110220bc4cd886f008e19aa635cac3151106a64178764810f021c0d481b111191d96369876498cf03ec2e54c5598aa220a621c36b008e310a55fcabf010d319643d837307b2099446ec8dd04cd24f649e87d68937188c0ef849a98c720043ee4c6185be13bc62fc9e710b530b64368a95153a30b257acad913c62bd42f049f590fe1a144fa4b5d90ea186c5ae449f88961d1424f4c5d90f61d5c346866707952cf62838b3c98b70f3c5314c59880e1fcc29644398b1610e262bc163063623c25dac7eb0fad1c2603a8708889b2b9c226473990de01cc5da45df81f6058a07ecaa71552177c07e40b780ea02da344c45f02fd0fa61f487390d12287a41ac743106926ae1aa89aa96a731e46378c7d192621ac21588690c8a2d4c6474c55876a13ca192c21d0649314e43780c705d201bc05e44c787c6131c0af46b98c261ae2489c47112251a8e11186a304c930ce1008c3298a3030c0534c2781da309a1f2c3e510fd1cd662888750e6a16242c58c528e6b220443a860d08961cd2629c87f15122d3a628c6bb10fd207e44185fb103e06044e244c991021fac3b184c88fe317e4456474f8fe21d3a627c2d706d1313608b8c4b91e2059a015c02b05bd31264fc8056988f110c39a4c458c1a133441f44c9910213243d786ec988707f4406420f841e1c12620c21d05d1137e26f84fe987f112c39a4c3d939e0b9261dc2910f292d7e5448b5e9873184c61c4a859106166c5424c3993de17f207ec17305d1034e07e80d288fb07f423e4677807e09a2199c881065b1fac3b58676863b0ccc196888c81a7034c18e48a78bf21b1c5dc88a6905b20b44414417912a105a61bc12d0c0530d60fe84ec948311dc5204c0d8ad2059a1f2c68f07c929f62c48a7c814f04c46064085810a029c0b04c3381f615240ad4c318c1a180a617c87703fa3052616c37d166726d4558425590de0954599845e985303bc613c1731191246e07781668b9317242e5891b10ed307641d83ea94d31a345344c1b8446199c1354c1590ee0ed407c8198864f0ed419349e590ee0ed44f24c138c1a2c3c2fe441586aa10521bec72115620df455948a7972a2c02062c86f018a229a074c0d301d209ba606c12905bd30263b58a1c8e472b3c56c872310e9231e0e588c69133183c35cc4710bf908b65d7887b113a22645e28bc70d722ef435a8a8f045a2c165828ac6980f0bbc3ea4c05942606b2224c15909961122497c3cf17591b9649786e498032f4c3a64bfd88121eec43a443590ea10d45fe4bff8d662e6a5fec7bb08112fee31181df08962b8a5fcc8790326024c4624bf5979e2e72580cc691592303c45c88bd16012f3600d8ba097972b645244ba990f62ec413c8ba8979318b42888b9e89632b94258887688672e846484421886610825cfc60f085d26b61e989ac97130b0c22b425d84ba21d25c2cbc9144926b60468b8891ff2a445de4067831e019a12ec44b0c1e09722dfc8ff0b7d12ce51284b314451c8e3918b84925311e423b8a1f1252192c50644498afe256c2d8422f899608ba215c42b0891258643c858d0c1e25820bdc17b13592e5e5248b808ebf11743af8ba291cf239c1cd4b93823e1d441e9437b90ea1624307837a8d7b1db435e4b8983be044c5e64b79835a198a5b8cbd31591274e039885c8b2f20ec58c44bf90f2044c4e9445d977a2f4c3a688ad08b912ee3b78597097e134c25d459f972a2c7435c877d11b2102222ecbb915922e54607845c896321d456787bb17110d3e6378c7d19261dfc1a784330842167c2588c8f16a731a44094b4d96f21b3a4a1c18f0ae1086e2bf821a90a321444a14285850a1e42599c07111612aee5b8887e8ae321dc0fe848282f72b9c43b857102f62aea591c4710d2e1a545a94b21832a04dc223459988d2166258fc87f06de2f6443d4a9f953e323258dc84d13352c065fb8b96935f10f44d74ae194da21ba537c46d020e29ba009c1910026) (q (ReplayFast.packedGroup 6 0x21d42bf88ec8977097443b8cef1102072c0e381c114a621bc43f84bb002621f466384d50be62a142df8a3f10ed16fe3a88a6c89ab097443b8a53110212ec009887d09aa15fc43a44d59102097443781bd0382071c0e58cef10ee21fc6638a850ea229b467f85bf09aa340a009c87f0e8a004c5448cf49a07011c67d4cff834e05644ad887499f703d4670c36f02b52cfe59f8cfa95c321c4203852084bb097467781cb0382294c50e49c590aa21244e28cff0331287643f868d14c20f9c36b841e84bb097430788748bcb220c1da85c484bb097444084cb10e9097607c887f10f633bc44081cb038206f4529825d15c222042f2882f10e9179643f86d311021dac0d38159038206f454b8a1d034217a42f24ae19106107c1da805d0b8a13bc43e874515c221bc231821f1555179643a858d0e39097643f830d10ea09743b586d3105e163450e82570e3a17940d0425d90ea21fc441841f076a1b5c2e283a110fa1aac5a78ce104b93406427845e99ff019462b4c9582e215dc4384b4185ca196464a49c1982e0ae460c433b85de0cec5a0467790f6117c1b78677138133a643f868519d133f61e780cc849b09c41264cfb86ba32941234cf999962fdc64bc965192d20ae3f386150e9620ac4124bf18ff61f8c3ee427b90f62ec413d8bf0927f1a3449f4cef90ea33bc2c6888305da0bac536886e99ef01241b9855302b524263ea8ced0f2f0dcc0ad47938f2e24243c94cf58e6624cc3984cf3899a14b2678ca750b7532be10b8cae99df220403782ed05d629b44374ca7948a298226dc51909b52fae53984dd194d01be037888295270dcc54940cd8ffe2faa013c0cd004e0b7a46ccb170f6a236242fc49110bd33b628888010fa933ae3f984cd139933a643f874914a6240c4998732920721fc3428902970727444c28b8301f9339e43f86d714c10aae25182aa996b05b465a49798c8225e2672c4070a45338e0238b4a94fb29f443a415587f600e40aa4ce18b162a2266fc4150a0a21c266ec697077926a617189a8947b302c61189af983e0cc622c85d1086226ba195ca3d06560cc44254913825a244c43c4cdb86aa08e4598465590f2141432a4b3b8d0a2cea66cc1e303b1301659b8b948d6b2ee45ca86b5178d28266028604931f2d9c504424d842e09321f4c74707d109be0988041186908fe529872e80430084011887b0472117c10e836504dd0496092823f131d335e18c8c7894131eec46c887700062c5c17448a9941221ea387c4510e2e1c3a048c39713d221b2016cc2d09f628c2008c091005a00420b1c1631152059266ac7df07e6335434b893c8fbf1de434a87de99ab0fcc32087dc986315fc61848f5930a23d407e44e38d2a1a5c2714cd38a0a141c4594cd189f620043ee4bcb831221d45678bca8a5f14bc43d4ccf85ca19845864ccd8302163420f49058d862412037c76b00dd332e32780030579332656b80ef05d12d664388881099a1fac62f83f318751bae5d78bbd112e2d6437549a986aa26a2663c855109a171264aca450ecd26a611c89a8968721dc57287bb168501be417874e80d301a4037885c98eb1fe4401897490c311c443f481b8d56206c4304c6591060f4c473475f86aa1214594442d835a21b41cb8add06ea147c57a8ac7151e221c4458437113a300c54a872d085a0af43ae875e93c321d422289e08f371e6c63c4c5f910213343f582c6938327041744c5b8fd6079261cc87913ce18aa5fdc735082a21c25eeca5b13b526c660888bb117a232c64a89b0950f1ffc3ea430b8616056a48cc849150e246440e46b5972a167c35a8bc4979308040fb83cc8d171a2c35e48e79106239c1cf4b6389f6318a596c1fd008e059a12bc3b504ad26f61b389bc894700e42514b29822e26524e4c9c9012e21c241ec83d0bfa1804100804702b6141c08c88708b37166c5b14b2197ba21ea22dc60908b5254611c8b2c919b29b444c43f187e22a9c1cb8395150229fc4668aa88d23041c34843b794aa254212bc3b71105095612b825492531aec4944213821a084a008c01118bd03c643b80f1033a02b418f4b1b98b621e21f4c3e910fd29be61c88788e831d045fd4449834e1122531c6d31635254e0858a6e8467048c11946a18d42220249ac80716511d9e3b38c7492171ffc6324899913221e220ac23908291b063608952901315fc5e440099012002210dc21b10f1065e0cb8b20901f0dcc407482385da06344f645c5910617141cc474f9106208c49a85fa8b9f242c43b43cd879a21e2033c28900cd099634c82648b7f21dc2df85ce816f080405b46a385ae1a8a312ca6310f11666312874e80271b042cc400f801e004a15ec2bd182d147e28f8c2c86fb0df45184a87950e220a660c43f075532fe00e801901f9296e011801f01f91c0627d870092a3146c1e7851906ee296a370c6e112a1054e0a98870996f32dc43e4c1390f214146094cbd982621e265dc3210c9d2f863f58c62876f0edc0c5893b10392b5e0b1804f15ad16b63128824897b12f434c8414897b1a3443d441b90f21e14609420d8b5a106c106423390e20fcc3f784bc833708cc5f0406180f201840cd407780fe01dc0cd4cb984320ab215ecc1905860af265bc21505591ef63de8874996b00fc0af4cb383ee1caa260c8710c3619a225ec4c11399084e26984bc8423) (ReplayFast.packedGroup 6 0x2f6443d875108ea0f1c64c88d3037607145678875151a02446628b130e5e1a6434a869701b60c3404c82e481b721e4536886e8157220c0488acf162621e4499887f17b221ec3a88475078e326446981bb038a21d466280ab01b61a6404c8a6d10dd036e441887510f221fc0558a4f10ee0ed457383030122002c5678add11122c4c4998903173615645ec8bb110f609e444e8751110211d461583c71932234c0dd81c518f233145ce8893005a13ec5f7886f15b22bd454085f9011a02545368aef174e27fc47980eb01ee2a3c0cc8bbd180627ac5e9895302f62dda04cc87f149e21dc1da8ae700162b744448903173615645d8887b04f222746158a8d18f20bb407580f7104606840cc806508be036c51688a3042e03f417487f7029e2a045188ad915ea2bbc5d38a8f04f62a345c680990aa909ee230863f02f62e045ba827b15d22fbc3a68c030b1d036e16b8455016221ba055c8830122002c5678add11122c4c43c893312062e6c2ac887f17b22ec443d8279113a1d44440847518560f1c64c83c50782234c0dd81c510ea2a3463c8cc5171e048c08586950eda1c6c5ce890f17de00b454085f910de284c56c8af5011a02540498a6d174e27fc47980eb151e2ef45e98c0516ea2e043918a490ad6025c1da80f714422e345128a23034a02ac06d810306de2e12602cc0312a52e3e43c887f070a2e74544830d14da21ba5c2caa302cd24ce4408879110621fc1e386d10daa0e145ac888310f227d44378095012623cc04689ff10fe1b4436a83850d762fbc499809100162b3c56e888916262e6c2ac888108ea30ac1e38c9911a607145468c7910f62ec43a8827914da227418680eb0bf229145538a89173a284c5c28b9b159e33141fd848b150228c4512809715ea1c8c5d38b81151e2e8c5ba86c71806254a5c2c3bd0aa52d664038bac967f2bcc5844b01977a2f4c3a68bb9172a2ba460788bb117a31e422e8bf71996321c4b28b8e947b2fdc51e4ac594ea2aa63618bb4954f21fc67a86750daa2a224fac87f151a240c49989f4950b1a1467a4a578d0a31da50eca4f011616ea4dbc6d10709254e634888115922fdc5808c97199524e64b28cca8fef1cbc3fb8699166107063f481c08b1f2e6c634888117622dd467c858e923321e4046886e8b3f2e8c5728875159e12c43ae8771136e30142cf48f5910606242f2457391062f2c2f28a4884db32cc637426790f609b41338373038d15be5538aa90ade15cc44746f18c4e181a358cac111e9155643f86750fee1cbc3a3869908be228c10b82e911e200fc019805e894b2bac5ca4441842a251a185c44b09490c16182830a86ef21fc1b487450d2e0ddc33a441f90021bc21f7cb4907de2a221bdc685110909763f5855483971cfc33a41c78d3208e45ce41c1994a0d7459f41bd84ba21dc67781cb038206f452981c71106179420f8c1510fa1ac403a837b0882162c43a437b8382072c677825d10ee071c2f2888110fa107c358887f169e0dec5444619807e05b40b3431590ee03e402789e5182a0194664425781f2012467b84ed1739071e437888104ba21dc07c8cef0396071c0e081bd14a621fc50e86d310f60dbc0238b2d062a095c0cc819d00e202cc047845f04ce19dc10e8699047223c465188708be711145ac44bb9232220a18ac58d10e90976529825d10fa21fc35d886f012a024c18a8013169e0c3416f87570d320b5c216c87b043e2aaa18ac25d10fa21fc3a286bb14a619d212ec5f310f6097453042c790fe1d2430c425d858e17cc43d887f097633bc44081cb0382294c36986d50da21b5c1cd88750d56183c3de8a5704ba17cc43d8939039633bc43f86d30dae21d430784bb03820e6c35587bd157a1eec44183a9159e17141d883ad0d762fbc66286d10daa27fc163875708ea30ac5d78a8515ca22040e381bd14a601244378a6d14260c5436886d510f60dcc4978366862b2024616863502b62b6407d8315149210b46778952885b326467483cf15862e6c678816f0859295e437809314ae183c44083cf0ebe2d6453a86c294af21d4307887f0da21b54497868d079e1fe44018cf50e961cfc4ba83830e3a12442628cdd1489254e11e88fc885b2e140b6842c9273023443742c78be621ec43f868d10fe0b1c36a8d04858f294c0e381cb19de17cc43d8d07058e0c3443f8757097622040e081bd0d1e2b143b589390b76220c52b839b10ea183c40480f5067226944fb815b0756012424883bc858f21fc2f9887b058e1b543468d04858f21fc25d81c1039633bc2f9887b061a1d5c12e8881038e294c3478ac50e961cfc67385bb0a2e0e6c085895310ea1aac30785bf0f7a18bc07a82f5067227dc38e82c70fc625d2683c30d10fe1d5c64d868f0e5e1b441e74d058be621ec43f875714a61cba562ccf510fd17ce2f984bb0382072c6778cc710de21fc5628093012a071c0de875105be340c43f880910e917ce43f84bb1102071c437876b0eda220c3a88a6d147e17ca67fc61319fd3396672887083f707ec3574a85950a07040e58cef198e220443f86d30ed61ae443a4cff8a0a10ba542c1c1039633bc2f249e18c1e27822e9c2f512b611442e945f390ea16fe52783cf173d13564008b5e897715fc43a425d897621ec12e887719de22040e581c114a621fc3ab868d0e5e0f9c36b839b0d56))) (q (q (ReplayFast.packedGroup 6 0xec41d6887715ca0b3c14187bb149e2bcc44e8b09174e2a3c0a7841308221b0c5388ccf0cc208644bf86af1396065400a8ba2832b17e45de8bd31592303c45d88bd18f2232c5dc8b01172a32645fb8c0b190e11645148c81192221ac21588690c8a323463e8c6d0ba2307c16182bd0dd226e20a7c6d710f61d5c33a887911ea21dc43a8a4f142630ac34680db17de2ebc048800b159e2b744448b13058e2e6c2ac889d0bf22b9457987bb16122e9c5478bbd17a62b246018c0f117622f44038c79198a1aa42978a71070a25ac3488cdd150228c42458ad9144a15cc4e48b810962167c5d1877d17ee2c043c08c0b190e32643c78459184228a42e88c8111d62d4c22b8c1718320b0c14587250dd228ba00ac29b1701000e634888110f211d404c88830122002c5678add111221d45468cc51626000c00a8001002e0bac3a8821511ea21ec5d7887715ca300c403868d0eae1eec0458a4f15e630ac58482e5070a2e9c57f896b0826253c21b8b9b146233741108a8f15b20fd42428bbd1492326444b8b811746036c5f78285182e3064161864f0e4a0c845758b00800709ec43c809911060adc13d8099110621e400188f505da2c94437400390ea22045278bcf04f6220c0a786ab10f20264546800305f221bc04988b714da293447981d5052a300c61588751102132c2eb814f0d5623b443c8099000621bc0498a4d0bda16942258bef1106284c4b2808d13fe1454048800b159e2b7444487bb15ca2bcc5848b13174e10dc6348475151a31e46628195135221ec403875715fe25ac2098b2117362a045188cdd151e2b6424384911492289433a8b8113921bcc2588c190dd5065661588790132000c437809311060be4479827b073232644fa8194852b188c14a82e110f227dc2d742e1922a124467a429584f6220c17c8879110221d4527886f012623cc0758ccb013222dc0ea86231856300c1cc83b1029e0ea41d381db05061454048800b159e2b7444487bb15ca2bcc5848b13174e10dc5e786ab18d211d45468c79198a0ef4209840d10f62ec44d4889d193227d45cd8a8f177a2f4c3a688ad117a081c5ae8915093628c44fb874515b20ce45f7829507b50ade43b88f505da2c94437428597022e8c5d38437151e2ef444b8c69110231e422e8417050a2f1214ac2fd1911081e6348881088a112c4e58bef0c710656440814f0d5623b443a84cb0bae259419081a7032a000c28a87bb110602445678add15ca2bcc584827b07520e9c43c84750132002c4448cc516260ec44378093116e29340ea85ed03b616942258bef052a292456c8a310fd6262c1fd8cf2800721d43dd888301222b3c56e8ae515e62c244408a4f011609ec0a783a9074e1aac43c84750132002c4448cc5162629c43618003064225942eb84cb11da21bc04a8093116e29b46158a4d11e607542f6839903b6169460183b108962fbc2018207148a26a4530887a840f326414d82948007220443a808b149e2f3c53886c304ce1eec4418091159e2b745728af3161209ec0a783a9074e1aac23a8b130956125c44088750116293c5e78a710d86099c255827b029e21e423a886d0132220c048800b159e2b744448a8d1626000c4378a13011a025404988b714da27fc6158a4d11e6075407583750732188c0ed8ccb0a3e300c1d88ad90ae615541038b9b056e2fbc3a282e0856f220c1d483a718d231e466289a91386326420b8ba1056e28da2aac87b100e1044297449792b60bd4327844516ba28c456c8a49170221bc58988750f76220c0488acf15ba2b945798b09174e2a444408b5d1502002c444843718d2026463c8cc510f2023404a8093116e29b44ff8c2b149a23cc0ea83990c46076c60183b10b4a0a0c4fb889b06720bf46448a13139212c45d286c70e9a22b445e8497135232644b38a2908b2308c6078ac915d22fbc35e8ba8892f31a4440887b0dd61a2c5f7429b94922b64518814d0b5d0a565cd8283174e10dc634888118f22e04548889b1746105c5808c1718320b0c15e8baf052a0a6c15c845f006622341ac8244880722043f4899e85c3112c5ab42078e921fa43248403040e1a7215bc2c505a6033c15b82e084f7053c3558881110621e40c8827b10ea062443b8a4f179e06044768a8d00021d4420c838510f6104c66e88070eae0fd4590865f12b60bd422887bd0b9e125c37d873684f729b4437414f910221e404c888311ce06440a782eb14da21ba133c65d0c8e2c320a7c883031221dc0c8818110ea2a341ce885510de293c5368bcf00021d441c2841910f6104c66e88070eae0f2c1fa865f12b6173c22886fd05ea19d4265849710bd036e3a28ab881571d2c67a4099926621e4441887f11a607145ec887b0ea221bc04a809314da23cc075888310f221fc04c886f01260254479808d13fe24cc5ec887b0ea229b450982d701560dcc048800b159e2b744448b1312062e6c2ac8bb104f22274440847518560f1c64c88d30376071443a8a8d029e293c5e78cf50e8a2fbc2fc826714621fac46080da84cf099c43d80f50b5e011c46e8167043a04fc4788a8113a22722133cb9b159e31e46628af50e462e9c5c08a8f17462dd43638c0312a5053e43d8877076a03dc0d081990636019405480b108be0ba4019805f11e103f6174821d04cd036e2a984f88133220c43c887f1266) (ReplayFast.packedGroup 6 0x118423188a501760d8c425402d985a00b444046a988e2004a34ec69310da0e5c0058b130ab222245678adc8d27284c0d6451d8d2621b41cb800b0d3a1a4c11d851d1622047c437469d8ab222245678adc8d27284c0d6469195ca21dc005888b11121eec5688adc8a3b21b41cb800b001a29fc1be8adf11121564588801081bb2a243f040d381ba034c122444d8a3a1132331cbaf1772161a32ec87f0e9211c467a464980d20ba21ecc3d906e605744618a928c8f080407d8caa8c7f11dc50f8a89141908a60fd8228889b2ff4226463990de011c39c46158fca1efa305c9d117ae1ed4255460990de02340fa80c48a4705e429144b183e6062409684b08c0f0dbc07c858f03fa011c654452383fa260201bc037006a148a158c2b1110518165aa88828bd315fc30486f083f707ec1e5422b880e08aa2ebc50709ee13b22e7cc8919161f0419a86b110e2248a2c3cba90b0e2e522d7ca7708e207321cfc39f04820b8c1d2436d972a2c7459b877c865f13740be42d585aa0db4197459f95aa32da2c9c18912c221d22c7c04706de0a2a2b9c21f126d15b616f802f18c115ae43c85050a3d072e3a981ca80a720bc473404b80a6012c464456185760ad45514555808e15b2295c1170046007c00d836718dd147e43c847114cd14562388a18897f21342ab881c80b71c1c09681f3078e02340ec887100b613dc25f88710a7e316a25fc70710e2016c27b812d03e60f1c04681d90c4621d43f581e50ad214e425f84dd16be162c23b86068a1f019c33e44bf83e604b41b380f905c60ed461789e502ce1c4418d807100762ce2258c87706ce037a24ec6230c1a164a24dc855109217120d3c1a70bd1125e0238a26891721d430d870a890f0dcc1b38b9c830b06144e9447590e21fac1dd43799952056a158c2e30bc9067e5d8887b04f2227203fc68d15a501e603d807906f2067a03cc07f00f20ac222ec877076a1a4a0ebc11303ad112657a8ba6884f2b3c57a441793ce22ca1cfc39f11d213ca206c10b020e33f2201c97501fa21421fecb0f12810fe63058615111d0fd628888010fc10d0634c835d06821b721d4c66516190e8665d82bc86bf21c41fd852a86b721ec333880b1261037e38884eb01be0c52016ca31005a2f820f0c1e107820d6c1af438585ae282a1bac89711362cdc5de4359959e2bd2170c9e90cc5062e0c58a1303590b3e07c8ce0852b183c225883b0891062e518825f0316181416788770c5a0a5443f42cf9462062c302825f0302062443a8511113221fa15bc47114b90a6e2388af8852b14440c08b9f10e90a365a2887e851703e45004285900214445bd417b82f62e0213dc1890c01098e1b983d902bd097e43c8b1317962e02129caf910e9092654e8ab0840f2e9c5638bcb162106ee3c98880831721d4567872317022d0c0c48b1082fb2a243208cec829f18b43db40fd8c5e25d2067c82f031502fe0c484be8133212435f8826812f094c4404065900e1a343ec40158d86317a001c881002a21e4001887110fe220c1e380bf10f621d443c800310fe220c00a83c710e2186c27d8a750fd60264266883f0ad2130401c809711a606ec3a8886f14da0c340328a4517b102fe3468c9b032902665278bcf1181019643b83b501ee03c40d0819900ca02a405880b308be017c07e409790f2220c17682eb14da21ba00ac8791106005417682eb14da21ba00ac879151a000c43f88f510ee005444040918d1a2a2443d830d0ea20b7a02ec7570cc21c0a00ac875149e21c430d84fb0ac214a453a808b0fd613345e786c305ca0eec055826705ea111448a8833156e2872001c87f110621e4001828704f6026443c888300060a1c02e8a4d029e26a464c82791806238c36b8c69110211d4048800b159e2b744448875151a3314589819105da03ac1d088f507620eb443b8ae5123221bc3dd8af313fe073c5848ba7086e0054441809100162b3c56e888910f20bb447a8ae515e621d443b87bb16122c4c5d3843711c606441d083ad10aa21bc0e781e10762076c4e18a4f179e03ac18689a9193209e46018c2b0dae31e46628757058e036c33a8b9b17de1d1c547889b0bf206545408a3115b215cc04b851508261a4466e83f5017e052c2d740bf9736270c63c8249048a097c1458c17082e1bbc51b879101aa1b3a04bcb9b0eae21d443b8bcf18062c4c43c86c314e2333c1338661043225fc38188a300ea098c12f8a13017e025c6448c8b146e033c50a409797022e9c5478ba30d8e2b244d8841717ee0af42cf8bd7012d00565d8889d002a2ec443c887510ee293c4408bcf04f230ac6348a8d15220a140f081db1386188c13c8c2b0a2a05f45f7828d05260a3c3a2844b0e82127c39b849b05ae00e41228359169905f65de8bd30e9a31a44408c7916022b245d18c0f173622ec3a4850f07fa0fe457188bd009212741038c1718320af415c803301ae05f2142c6c314e20a143a287290c96075439b428597de2c045d18b9b0e92249c39b822305ae237213dca6d10dd075637a8426832b201c51c86c30e01053e4418003180630ac43c828700ba293447186d718d2220423a80990122002c5678add111221d45468cc5162621ec5d788070d1a1d5c16380db0cea2e6c5f787470ab221bc0468095116e29b44ff83d311e6075418680eb074223d40ed81e110aa)) (q (ReplayFast.packedGroup 6 0x21dc1e4880d16b606a423283b5073100161718049035621c464d8a610da20f3c44c81bd024a0804238868d07ce1d5c1aa891910fa339c440854f0afa0d1c11e8c3302be0f4c3028ac3073616ec355840f10de230c40c88ed05ea0014478806911b1230e1da88768afb1fcc44c41ab88e222042a7820100921414534865506ce0b8c31a8c3307922b0c527862f0c4e11c43f58505099a1d5c346860f051a02ac2dd873f118606ac2be852c923321fc39d887b05c62fea488c6d1079d222e5c5888a9187223c07e88c286db1dc41b6490390e21e1461e42dd90fe1aec238824308c20b7410644a3806a128a475c0f906de0de222bcb6d08ad1126307882f0892302436c8b1a8d9f1ac4367477b959e255c3bd48e9959e1f12471c92b07551dee1d981b515d90a462228290861705e402f41f18ffe1dea0f5c1f103d60c2a46cc95d0909233e2668c58918720cc24548b78232044c44c431186220c641bc40b780ea02dc4bb89fa83672f5c0d948b38312020a450c8750afe17741d147138d8a1c4a129c18104a51c96084810b0e49226e4c78b268ba31744636489784f22dc2445caef07652046437887700e22042443c3b1075a223223ec47d10ed21ce36b887e90db1ffc62e485f8d321d1c398403f82da00fc02f41c79002071a428c36315a22bd2425c1bd14c90c2e307830a9033278443a4811956a02f23fbc3c119b11fce09689948fdb03e407a887708ca27623f2c36f0ecd014e35580528fc3244444147d9957a09e443d47bf98021edc36047bd96f21f12367cb710d9e1ede59b8bb88f6b004416f479d86e6201c0fe80f900760de22e6c69712f22a222e4c5cd186617223c9c4cd11011e0643887f319c9168e27b850705150436086810f0b4629ba3bec20103ea10a23b4c79d168d178e2f18ab1156621cc17043b3959e21d4576869d0f762b9c3e243af875e0ecc4e145d18ba2332c60f4767808e07dc040475d956226d40d6474d86e60dac3ee4741842e158411a473990ee23dc617473783ee125a393c87f0cb2197222ec18d08b91c964f786130e4d1c8e41e886e8e433114438470b8d26278a381c883078e23d237ec2e10f891bee43f87570daa1cba37ac07508a621bc43b81f503120662378c875089620ec5ae46eb86ce3132372caef16091a1e3468998835b06b45588ab310e62de2329c87d0ca620ec372868680b7221c02d42a58d221a4c444836305491ba634886931112278c15246e38ed22faa36dc84d13891b3e5ea8ac88d8f2f5457446c197aa1d3235ecbd315d10dd654883748d632a445df46af951e0dd234ecb0717010fc61f88ade80170fc40054397872e2b72349c39715bd1a461cb800a8d0327243ae467393922b6a2f1c9e90e4117864f4886c835b06b4390426784ce0b9206fc0df10ed16fe2bf85be826704cc61b4417882e21e225fc4bf1105061600681848b5b30c443c44e58d1e333a258cc3f10e90f6640083d8879312c443b42598a620b4412c880f09ca0f2440841cb839621fa0ebc1d710f102ae055887e8b371ffc5dd40db81b621fa02ec6d100b90ade15b8878817f02fc43c423b90022a4a008c23b0021084e09182128b072c8c43c42c9919e220a0f0c2c903c114763f6874b0b59144e67a887e8467043411944b58b061b020d3c159034d0df634086d10ecd02ee54a83f1077202ec58888a1174e28241be44498db6294202dc88900b50a965d388a080b71124450402d80b622540168a81072a0e5c5678add15ea28c450981ac80cb14445ac405b805a2a041ca8397001622245678adc805b00b41cb886d142606b2016c02d00162b3c56e88890ab2225457a8b13162221d425a851d10fe0d8c3ab84710c1a13dc5f48ae715e62c2457d8afd0dc6178c032886f1106062443f805b1101019643f8a3909ee11c449f80650d1a2d143f287ed0e5e1cfc44782a50c62144a28ecc2d142606b2289cb0f173d12d6589887510fe163450981ad185a11c451c89410a921d5c43f868d10fe11c443a860d0e6612d439784950a2629f440c84fe884f06b4436437d95be2b6c3d5420b85c62ca2016c02d162215642f0839710da284c0d6402d805a0e541cb800b159e2b74444889515ea082c1be436390ee2b943dd8b3e8417284c0d641b596ce32fc56088d8805b21ec0168363084e2a0453f820b036a21b2105c87f0472141434c892315622a7454a8471110221d40e38b490aa2154c3b6820b09f22c3a213c51d15be02ec44a8acf15e90d8e58985590d22002c4448acf15b900b643d8a7f022600b4357869d005a1a4c43683970016109c6168a7f150219cc430859b10ee21bc383836310e9109e56f8889084e2252357c883078e26a2348c39710da284c0d645e1801622245678adc8a3b0e5c4368a13035906d650981ac8177002c56f8888805b1a74349886d072e21fc05d8875005a1a741b181b4817721dc5728691112a02ec616880910e90d8e53f811303be06f44dd806f110106d634e869310da0e5c441802d10ee2b943488895017621fc616880910e902ee56f8af30bc100b634e887b0d2621b41cb800b0a3a21fc43a8acf15ba222444a8af5185a20245738af3161206d458b8bb316ce07cc0de8a7f0226077c0c481d907820f1443f886f008e11c405d8a7f00ce00b464f836f01f20ba40fb811311e231ea05dc87d0e8a) (ReplayFast.packedGroup 6 0xc5a098c13110f50f6e3b18471000a183c024827b0c02012c5cf85e5067a150c18243b397be0eca1dbc7670c910a8603982a110b90e960898119079900ae033802a86bf2b9c44543538ce626d45c5427b830209ea19ec113025a21c45448b48866321fc5cf81bf10fe11c4025871a85ff1dcc28742db8b1a06a216cc8710a7a27f2076c0ed05d108463ff83171101079e002887f009611c4307874506ee1aec39889dd05ae079c5448b0f08e6180403a81bd159904c643f858b173e1444475408f83fa21ba025c5890a322e7a002c0050b12162c43f804b0cb21972025c0490402153c00281810b1a15fc43b81eb11060ed407c884f11922794047804b09da04c408b8c1505c625742f885ef0b161624307821110ee00043dc80a684232c3c437857111b20f9443e888108ca21dc07c835f10de05e42b8821105d1012e276811710e203e443d873508be08e443e85790562087419e82e9009605fa108c21105bd0ace16c8842836b2bbc0da41eb800a15fc43b80f90bde162c2c4854f0402183c024887f151222042438379158a21c20e1cb950d8d04060dd86ab1971001600a8004819f0c4455540c194a606f42fe40b78fd21b0c3eb401590fe1a1432e400b869a13b2002c00500de2202002c00b05fe18bc3138015000a153c100860f009221fc5308c9b08e21a343ab86d10a2602ac1e7873f118e22640e483c1078a18d44408317066207e412b87f901f6100c4478353108a2a8c2e58075016e0404060400b90f609e45d882ff10de18bc00a800519322e6c601854f152a002c5098427153a1d741f888890402012443f8c2b08e2293c44081eb053e033c6628923116e181c6818ce106de18d4077836301f61cac15e8895113a070c2fa85050a322c445408013174e2de45f78b15171617e45b88b97115a303c5ba8a3c838721ec3a8887f149e11c4437860f118e226416d8ac303860f041e2856d00262a24034851305d20b3410e82170ac2237415982d3113d0bfe002854f0402012443b888105fe03e4198cc9b062e07e41b98378862f21fc5308c9b0da224ba17fc877002a153c100804910f623ac16788710392141444c887e85bb2e8c1cd4015802a21fa116cc0f190e302c45689ae83b3276c44d4015910200540f581d9045a06fc28c8a4514c108b64408015000a293c0f581d903f222dc116875708e21a945d681bf0a3216ea116cbaf0e762fbc43787bb19322e6c601854f152a002c5098427153a1d741f88889040201245d683730ffe1a7c67b86470e56020463c8bc7159e2b0c15e80f915b22bd45728aef112a08b458285f9162a22b45b88c0f184611c43ab868d149e30ac1f385bb08b2331420784310f22259c6348a28853f20bc53141f990e21fac26684a713aa1db448141eb88e221f441d86bb0e8a0a5431d81eb088d07662a78005110200543178a4f019e22dc491887b04f22ec42388c991736300c54a800b1426109c54e875d07e22224100804903f20d8c44a889d03b230ac16d81bf0bea141428c8a550e362c442248a8117de2e9c6628b790bf22c545c58b71172e303c5ba88bb17ee321c605836f12c60cc465a82dc83b3153c0028881002a18bc52780cf116e248c43d8279176221bc3dd847119322e6c6018a951426109c54e875d07e2002c100804903b221ec2a78881002a00143178a4f019e22dc238804909b60a7c0df820d06310a7e52784db151206a43b1886f04022264484811f060a1d4418b860483b331e41b7875108f633ec31a89630c8e32d415e81d9037e17d428285190d862c442248a81198a2de45c5820d11ba088c17f83b719122fbc634829e83b322dc44c8ac3119a047c1e98a890ada076428980690282050c166845f05310b7615e8c1e85b70a1c14488b7113206f451f856c853f30ac1ed429985d2085c122420d85ae16ea0fcc60710dd033e30788710a0a1fac26681f914ea0eec1f686c3083a0fbc12e881505a2203a00ac8810a9e080443b8015116e033c3468257037e14645228a60819f153c100801510ee0124475887a802b033c00a82ef110200142a7860f10e214143f584cd094e09740fc83bb05b60a7c10640cf88e222042a7860f10fa112c41d86bb0e8a18ec0f58447099616c414c82dc802b153c43b88810402033c3468015116e095c0df8519148a2982130c68d0a0a095a00acce70029033e2a788770402012443d80cf05120a1c47584710a9e0804307804910e22d844f382ce819f153c43d88771102080402488eb002b3214238860f10e214143f584cd16b607e453a83bb019e0eac2458949087e098400a82f4819f234406783a4901b23fc44b477b982e0b0460c41b595da06d41d9457d95ce1dec43b439b97360e6a1e4cba30d9d0e9e5c58b830ce50c6643d886f08f60c6446e430f861e0c5c0ad439b87321ad44c287c487332e6c5dc86b5172a2f743e240058a9e0804024800506960d141a6833f078e0efc1e1815b02be020443f889908e206fc28285190fa21f4c38d8a4510e2144c43e8a610e5e05ac166887b0d4622944e1845f074e22042768877149e2c3410c807b048e00bc3f64005800a244c43f400590fe0b8c0024347951206ae13382f4800b0124002887b06d630cc11c8471123221f4440854f0402183c20a8cdf0cd229d444c8ac3007206f453c81ab149e16ec16b8c488357))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc1b387eb0d1a025c501808504c20ba41e5831300e21f2c07488710c1a0b8c47b80c3190a0152074c99b185e22842bf829f056221f204bc87b05b21a1a044c39f0d561c72040c5c30b820b8c1b384eb04462a84121406d90e21834171836709d6141c23884e716b6163407c84a90ae23142015c87f05b6220c08e876310de020408b827b078e022443f82db11060474040827b078e0efc1e1811710de011c1b580f90c0e2cb401584dd0a2205a443e883b0e6a01b404b89f7142e102c31181fd076a03e408b8b5b12e20084031408990ee136c079857f04f60f1c43f8035008e08e41b582cb0ea2281c307824d043203a420186250e46180429587d30a3603d410080c7148a02241c283dc81e721f40368a4112e20ddc54483cd189e0c62074c479148a18fa040c11d10de011c3b9876306d621fc16d888310e21834266873510fa0b2c3a8808110ee15fc42984df0a0a1fac552820501d221c439a887d0c1a14143f588770afe030409680a7068604cc13e820102fd03a6108805512421aac0dd821912a20cfc074847908ee2f0c13382f5128a080426340e98afe1cd443e860d029e18945e484970fda3192040c2db110621c439a887d0ea20b8c3818067014e163c13e808081730f1c4d6409790fe1aec38381fd008e0d5401a823906d625c41e680e911e2031c03880c501721d6c11f84630f8e025c3d4406d978624a2015c1fd008e1dcc01a823906d60b2c503824d19620f9c10a827504e603cc0158c4d154601b415f8086820304043ca40818ee621c439a887d05961334306823905b6220c43b82ff0ec61fac2828037107e093404083c70262137429c83f5178610a2040c8710c1a13343f58505107e1d8c16d888301021374400853907ea2d7c5e1858b12810206438860d099a1fac282883f03fa011c39a887d06d6310c040864308ca05e464282e906260152098c23910fa0b2c43b806703fa0bfc023877306d6310c040846505be085447e813111bd05fe16582391366214c43884cd006e20fc102824702fe086413b81bb18a61eb4490817312b6114463388c884871dcc43e846505fe16d4642871c8263095443b411d90fe0b6c441887b0eae15e44388035048621f43b181310d1a0f1c0fc886f095a0474429827f10a615fc43d86670eae18b4270885710161e9c13381fb0f5e174a13fc52b0ffe0d2c46d8cb104fe1ebc1d2411d8ee621ec34682cb006a045c333875710ee03e41da81fd00ce0f9c0c6884f023a154c1ad855d148a0b94373863711bd154e43b83b501f207f44278c350aa6012446f86e70d5912b6437887f0af221c408b84dd09b6161a098c87f05b6220c171835510f61d5c59481310959161e43d8877186a0124436424390f621fc35d82428af321fc534887a8aa70d9c10a8217014e0c5204bc219012d14f643d87cd0fa60f2c33083ce8a2b21dc0c480f903e60dbc0898047023e120c64f806288e721dc57287bb0dc911a623484728a1f11c422380128a071d1428a44f580820492276c03b0dd5129e28183d088830e8c62385b50f0a180a015c36b022e00ac0798b2c87cf019c165848508820b7a1a9cae50ec106d62f08a9d07ce1c541a981b48917220441d8651124224b2071c2e50f0a0f42070c2df0cfa038c070444f8d2a304a224c6bd0f6e1b1a223c5890a32226221dc87f08961d14392871a883b00ec31a440f975e21ec47f83ee807f117c01f82e8880714445f441a7974a2ee42c3400797fe001a0accafd034e2bea09bc13702b21f621f8c01900362bc21f7cb7117fe0f221f6c8830b1a01ba1f3cb330bc50d66227843b0871081e3498359040d0f9622c8cc516e50456171875e8053045401443db8c221f9c41a43a589b226421bbca5514750c5e5f2887a8613325427a427b85c61052136c5e70d4d084643b857f08a217642e441f990fe11dc37d41e785de1dac2e2419980e623ca047c04906e6154c1bc4063909e312a02ac88110e214143f584cd18be30ea025c87f011e0014025857f173e06fc198800510fe023c2bf8b9f037e21fc23889fb10f606f41b7857f173e04bc02a88711012012c2df8a450d2a282c16b8acd109621bc03188dd043a09b2047c87f08e2023c0f38376811f2204307800510fe11c443b827b01f2012c43e81f906de2204307800510fe11c443b827b01f20ed40258049011e066403a830905de0b8c108858b15122d2443883a506f233dc2a187d4861303e4002804b08e2183c2f2858d0b7a1dac41786d30dc22e7c67f8827067a150c36d887083f321ec3468ce7062e16342c58ccd056207e41d28309037e0cc218bc87701f221fc23880050c1e01243008b9f121a150c0978cf712020c5a1bbc97110f50cc643f8a4514c10c261e6866f03e633da108c471000a183c0248601173e150c09782ce841b21c453f89850f7904c6098887f0e8a11c4002804b041a162c5448512841b21fc238800500960ddc16b886f0c1e01241988cff173e180434c868d10e2150c0fb80ce826321bc1ed887f11020b6c07c83b503fa11c443e8131030215fc2c4858b0bca0ac423e88f30612084417c820d11b90f6e43b887f149e15fc23880050c1e0124300804b19fe2e7c40485bf03ee21c40df86d1062216ec53082d711b904c643f888105b611c443e80050c1e012413d8cff07b60ac443881310ffe) (q (ReplayFast.packedGroup 6 0x21e2070c10d10f1031e0498184818b11b425340c3888e21e2008c45d10ed003600680108183203420740b98bc619ca05ac9ef01c502b616b83dc812f0864432408f86560dbc19280ef063d022602088f2810f12945fb408585d615ca040c3350f820cdc0ec406d822203d40b0406190da21ea025c20103e60f32009c015002500d61d881ff05a900ae0b8815e8053291434182e4802f21c42028954802721fc00b83ed002600ac032887b009600d423c847710de00a41978076806b005c43f8013005601b443e83db1076012c01a806510f6144443b886f03fa011c01480610ec6318c26e8801050a290c5f8825d02fa162c1ef844317e601d40a988b113ee0b5c23180090e8e1cf40e0821908b62082030c06510f6011c43b81fd009614441f683b50a2a0f342a48551173a1a5434b8b0f15862a24181806080ef011c43b81fd00c201ce43b80f91285018664f806080db0b2c025803500ca21ec288887707da21bc0fe80470052019c65780610ec6318c26e81c7050a290c3f581c102fa08542c5857517e6183c0ab80c10189018643b802d01f20ed41b78111031a018a025c51110e21fac390853f0a721f745ce876d0ede1a5c5e183fc8057004c015850510e2012c43b860710dd012e015851b10fe14645228a6110f500de0b0816506e619aa015c02b10dd00b6479857305bd00ae43f801310ee00ac346887b0c0e21fc009802b0d321a5434b868d10e21fac3908b0f0c1a030443d804710ee07f407c836f02ba148c0b980c518e100ae00b887f173a004c1f684710c1e144c24c848f092a19a4251886f10fe11c4289874710ee03e41b981fd0c0e023c1ec887b19ba00ac2238330805721dc1da80f9022607cc0c480df062a0cec069401390fe202400b80370a0a2a041ca83b90d26146c28c802b02322a54491887f0afe0a7c6628b9b005a11c45278013066216ec4378a1317de21ec5d882d70b1e011c5bc827906de227446e836312c62e2c2fc821d018e11cc4258b11172e086c4378b9b1932011c1b7887f1856111c44c88b70a1e0adc28d896317de080419883c90e562dd415e8c0317ee08b201bc02b0afe21fc00b84710c1e293c5cf88b70bd22fcc0f5862f006e1a34544887b158603ec23d403790fe293c055851309321cfc24a8cdd0d861f5c3f18a11120e25d44fb88330b6100ae43f887110de00ac02385050c1a19a42bf836f006e11c45278b9f093230cc6358512806f21fc438860d0a0a19a42bf8a4f0a3e2e7c53a84930d860cf456185b3070500ae43f801710e214143f584cd10f61a3438f89d503f21db4481401787da21bc3b9802b06ce0b8c01b8117002e011c0308037002e21bc023823910fe0d5401a836700961f4c3e885190a3629142388a511416286c1e786a314bd018643b80f9076a07f464e857311ee018a025c037002e09ec1e3857f113221fa00bc02b10fe00dc171886f0ee60d9c43d87570d1a07e402583c3077e005c025887f006e21ec34681f90eae01b41a587d1079e146428d84e50da20fa4042401790ee13ac07c83b504460c6c030808100e6000400b83e710fa1a1c55d854b012d01861b382e310ee03e41da831b09d6088c0fe8355022e1dcc18a8c35137a315c0c7818d11ee01240b7806100ee121405a86ad0112021a04bc589158501ce43b81fd076a03e408b83670e7223dc038807300c60384507408985021b22042c219128d020628585430a8a14ba036c57f00960f1c44c887e809700ac43f8037022e0d5443d82e30d1a07e43ab886f0ee60d9c594823d009614f4036887f006e15fc437877305c60d54594823d01722262036c87709d607f447b82230d0e037a01bc86f10e201b443b8081010a00dc28288710fd60f1c39a887d0ea215fc30687730b5a231c51f808905bd00de02388770afe21c430682e306ce337c3f580c10e4200dc07a8a3f0c0607dc6068496806f0b8c66f88710fd61c8439a887d0ea221dc2bf877305be1194035808903ee0f4c5418037198e01d431685330b8d02262bf88710c1a09f43018201006d021643f806d10ee15fc4388cff10fe21ec4388505154a1d5c04285f709320a32042c8710a0a15fc44c403790e21cd443e82cb008e08e4266860d006e1c841268c2918a6031c13b830a810304b4036887710fe21c42bf8507113101b6438860d00560b8c437877306ce03e40fe806d008e1cd42b985d710fa019c05382df0b1e2cb44118569099d01b6015836705c60ed407c831b0e2221bc2758871099a18343b9887f010a21fc43d875700560b8c1b384eb04460ed443884cd0c1a21bc094806d0afe04cc2e085b50b860204044822300ce2a8443e4089814e030c05a8aa110fa0224165837f18e60e0a036c02b10de0d34036887e810b025c12083c7015a15fc13e808501ce03941c8837f11ee000405a8441055e01ec43e82970b3d0396038857f076a03e443884cd0c1a266c2ee88a10e3a21f43558c55050e1194112882301ca089a056c2e306ce13ac38883b501f20c6c04b83c710f61d5c11181fd10e213343068773015a06041c8837f11ee03a40308077157e0e8c2cf40e981ce218c2a7868681cf280c04282e8815b0d9c17183b501f20c6c38881fd10e2067406f884f015a13dc174803b02ce15a43f5872081cb039c072409790f61d5c11181fd076a03e443884cd0c1a) (ReplayFast.packedGroup 6 0xf141c7838907260e0404d8067114e21ec53280bd0eca212416b80750b22165425c810080cf21dc0c4886f03ee03e4050887b063e2994169831c802f220403587630026005c437895f10e21fac43f81b7110201ac437887d002e019c009895f10e21fac43c812f13ce166c3a8887a836f334403f858f10f50406544889081431fac3468275047d025e033876b0026257c43887eb10f204bc4d189e70e3e27c434a887b155a06a4042406b802e03e4009886f12be21c444087eb10f207dc046806b096e025c023858f06de059c27d80a0812f004c437895f00d621e4046887f03ee12dc438888110f61a343ab80970a1214045228a0a814315a40f240978fd623e438f876f07f6329a035c01710de21f4033801310f2257c43888810fd6133409781270256279c016800110f61c7c3b78c9b1879005e43780a1008e220404b87630ce2004c5898a13084e257c53f81ad0d260d8c5d382a510e21fac2668c6910fe32645f7887d10f207dc0468c03036e12dc3118acf15b22e5c1ba85f919a201fc6158bb1018201ac440876310e21fac266868507c2005a035cb75059600345fb81d90ea233ec3da8465060601ac66a879b020106de009886f12be21c443b8097013e22043f5887f10f204bc49e8a4f151105d63cd80530f29028644080970ec6004c437895f10ee21c43f5887f10f207dc43d87ff0b3624d459e850910f61ffc3468871013e214c03086670eae29140248229061218d204bc01310f2078c61583c1078a234c4378097008e31e45898a13084e257c53f81ad0d260d8c5d382a518d2220464c8bef10fa07dc0468c03014212dc0978127025611940ba801310f221bc0fb808d014212dc097895f10e222043f584cd139905d65cd87510d5e279c2fc830300d22b3c56c8b97079206dc5fb81d91912090c5d0832b04ee00c40ba805e836f21c43f584cd14fe06b456c8b9716ea1c7c4e786c28143300c009887903c630ac1e083c510fe025c1b78c791626284c213886f12be29fc0d6869306c62e9c43b87bb054a2b94634888119322fbc43881b703ba2b3c56c8b9706ea17e4121820d012e028443f420d973609e45d183c902ca076445e8bf711962dd45ca814f04ea1dc42108a950ece1024098820d0efe332c54d424390de02346448a3706560b4c53240a18d0a004c437895f10f20234050826105ae299211dc23b1721078e009886f10f202340fb809710fa078c009886f12be21e40fb809710ee21c444087eb10fa00343a883d301fe04bc09388f908ca014c249861e83c712dc0e9812b0ea20f4a0e0cb9b05b9029600080a50c4621c43f584cd10fa293c2cf83f30756124c47c409797de004c5898a13084e21bc4af8a7f035a1a4c1b18ba7175e21e40fb808d049a12dc5678ad9172e03040f1894b054a06ec2fc887b18f221dc3dd8ae518d2220443f8c9910fa21c46018165012e0f1461588bd038221ec3ab868d04c107065cd8ba304ea2a545bc839b17ee302c0ec817d0dde173c51b845904861f144708b2f04f5025e5f780131626284c213886f12be29fc0d6869306c62e9c5d7887903ee09345678ad9172e030415281bb0bf2300c0b2887b15ca21dc43888810fd631a443f8c9910fa03fc0c8825517362e8c04b801310de257c43c81f7011a093425b80ff030221fc43d87570c4621c444087eb099a21f41d58493092a120447c85090a02291433a4097812e119461582f9117a09745fb839b16f2293c54a86c31269025e009886f12be21e40fb808d049a12dc43e82cb10fe21ec3468877110221c40e085090a0229140528a4f055a0b9436180968383004c5898a1310de257c53f81ad10f207dc046824d096e2b3c56c8b9704aa2e6c5d1887d059603fc5f784270d260d8c5d38baf01820a940dd85f91806059443d8c7915ca21dc634888110fe32644388c2b117a07043468249014a1db43688a0510c907061cd8bf7038109ee4f9840911ca115c1a7427589f62d62130c23314160b9c522425d980631e40e0cc0b02fa116459788e5045a070212ac87b002621bc4af887710e2220443f82550a121404527802884ab004c437895f10e2220443c81f7011a093425b8623099a1e02126c01310f204bc43d887710de257c43888810fd6133443f871f0ede1db45278c3c849321c43f584cd14fe284c5bc8a4f139e106454a40ad814202b4505423b856a0aec44642118e1a1c1416b8210802f21c43f7893d09f6142443b8853013e13341be888516822da41b9823b08a6057c07d801717a1090e60b8c1905720b044be423f9342037a116cc791922324c6448c8b12ca31f419b85d083f32dd40fc401380262202113c36f12c50896478891b05d1084603a8acc833b067421041ff936a09220fccbf703b107060a781c083d704c421541d982ca302c45e817d119611645be41c7915a25cc45e83e4838310ac3bf813082ff31b40bf41bb975e21ec44e8bff0d5d06763bf8152831f204c647418d887a235a0c2ca2911ad05fe5148c8282fb30446124165981e22e20b1c69111110586661886682af330c4354153998621a20a7ccc510cd04ce662886a82633314434412981260eda08ec5890dc500de0b1803682031bb4080411987520b92088c8550ed104362c5846881eb06b41d340f38b0a0a7a074c57d10e9039e459887681cb186c46740e39616))) (q (ReplayFast.packedGroup 6 0x136442987af0ffe1d8c4c84297888a277a135ca9504d50a3652d89850c150836089804704190a1e5d18bb9172a019c440420d950227fc34089d104190a0604586c304cd09fe54684710cd909f63b58a5684d7248c37e41f9980606ce1e481df03072fdc0fc408582fa077c22c8431010905ee441826b1039013e57389ff1502178c56c8aef10ee21c4576817b009e10940c181b282231e3c088427b909a12fc2ab826b927617fa099c9e70b1d037e60581df02fa22f422c8b2f11ca04cc06f413787e204dc3c8426585c2248c58988e90811042644186d3105e17ec08482c90b22165455686590dbe1bfc505426190f22a344ac4255931a16ba0ffc12f022607fa128c0531325008e1da81fd01f20d9c42789e50636008c052424d91ce0a840f54249888a16a2121c24310f103fe08980fe848729b40fb88c4847f022c5278aff005108de43883f303fd08b643c862d056d084621f854c841b07dc1b78bd7044907fe675887083c71d2434281e30a2507e64b98c0b08b210c40f241eb91e617920f2c9f3175623940a7842102621dfc634813283c711ac460417d945605f20efcc0302c90776020828a80470064276401f803e008c11241d990ee03e40f983b5109d05ce077817283a721ec10f823704d506c6638887a835b21ec437804711ba27e462041a18c261414312417382e605720acc6d107e5013e0d68ad913fe2bbc576869d02b2013a0cec61308e21684544418f8f0621fc1ea846f146505de1cb816282db19043e4410990fe0424083846f0cad055e43f86bb14c1054e31d82f482673244338822c811b1fac27d87dc800f2ebc43d800707ed013e2558680804b0094232401390fe1b4c530400d801a220c440876b105e004c43c804f03be044c3a789bb011a21ba088c8af18da31f464981570842054c3228c8d031e2e245d040ff82da01460fb841c809f00344418881105e0144177874f001a220c02785950b222a2443f404f82ee21c444087eb00a20bbc0098879134603e40f9800d110620bc266879502660dbc3a781810b0a16540ce80ff02161b641a488c10592207c54b804f109e044410e8cc8833b0bbc0c0859501fe0d244484177801a220c440882f00a20bbc43b85850e9d026e47f809a826721ec43f868d001a145c4414051801a0144081887e80a3003444180510da621fa028c00d110622044178871099a0ccc10c876b0fd61e54099801310f20b243f0891d10aa06042ca859110ee07cc07c80ff0342213c43f8a8913420c6c1918ad712da13ec36e854100a20d2c19f853f0d92149c1ff899c82c307dc681413584322204266882f065904ce0098879025e04b4438800d110621fc440876b00de2a2c5da410391061b4c3bb84ba81bf05840ce40a18d76214c05040cb8fd62d8a064c4fb160503060ff85e2815f32643bf40ad8d1a2a1a051cb9b079207e2047cb2f19221914047409d8f220e8454f408f826607aa042cc6904b901ae10982f480cf300c060897308b210c45fb806a80630dcc40380de802f0a0c03881b113350036009886f00ce003401880cb002e22044af887910ee0f1c43887eb0ec633442c74017802621fc018886f12be21c404f8017149e2a2200bc01310de21e40fb808d00ce12dc43f80170d76032c02380ac80cf004c437895f0062003443c83c7025e005c033888110e213343f587630fba1e643764067802621e404e8085025e220434c80cb002621e443b8609002e003443f86bb07820f1c018886f008e257c438808d099a1fac3b187dd0c2a1d343fe80a300ce084404782651836032405780e788be0ebc07340a38e86187441c409d802621bc4af88710062003443c83c7025e24f43f58880810b00c4009886f12be21c404f887f010a293c5444085802621bc4af8871010a1fd43f78031013e21e40978017001a21fc35d83c7019602345278a0b026a271c16b8779023229943ea821901460274485824704a20912042c01310de257c43c800d10fe00c4438809f025e0f1c49e8a4f1511003600b8013019621fc43c886f011a07dc018804712be21c40068103002621bc4af8871010a1fac44041038a8e040c43b40859102005c065801310de257c43c808d03ee21fc097812d006221c40bb88770312127435d84cd0ec620d43ee86150ffa019c04241b790621ddc556809882ef032c437801310f200344af887f002e00c402388710207027c35d801310f221bc0fb808d149e2a240568135095e074a047c86f03ee299405e82d70e1102163d087a30421019e43884230c2e122441f4031802621e4065800d06de019c437804703ee02340db88d3078a0f040188013002e21bc4af88710de22202018c87700e6279407c8609010a0ed447980a513ce023c18f82770062017c25b810302ed06de009886f12be21e404680cb036e005c43886f1110106de43c887700e606240428416826b224c4e389a6819721ec43f80170d762982052c0f9076a1c4418d8b388143199c3ab870e812f1af404b8448813730043df80978d6629aa035cc6904b9019e437808d05a6032c53240179102005c009887910de023443e81f7026a0f1c4b7887f12be04b42a38877030212dc3b983d308ca029200bc87d002621bc4af887110f207dc046887f110213343f58017105e1dac1998795043203cc43b8189012e252c25b862b0fee) (q (ReplayFast.packedGroup 6 0x21d401d88790a22201c43f8583113228e42c589051101008e440802310f621d4037803b043621dc035887910fe11c42c18511079a183c3be82530ea221c402bc87b10ee0ed403980f906de011c2a8857500c600845ce402390ea01bc01d821b10e221e42888877100e21fc2c1847104a622045ce82e3004500ee43c88750076141403d88790076141443a887f0d1a030c653805701c501ee43d804710fe15ac06184711132038c43b8bc90b1600140058a89018a2aa44404057800a031201dc5e1152a0304349887510f2183c588806f00d631e44388a810176248c1708b8b0f562e9c02b888110f200ec28c851b0149015e43d8bb1033e09e4303836f008e300c43b8b970afe23fc600887f1856005415c8a4f018611c415b8899116e295439185130402146c395872d059a16ec15e82d711ba088c440887b06de057c5f78b7517361b0c0d98c9906960f0c19f8057161a09a410c8273048e227c01787ed00f50296653887e80770b2443b80f903fa01bc1da807310e221d443f8a6104b61a340618a450302121c17c89e5109e0de4479803b01490b2e43b80f903fa0ed43468471175a121c5ad879d13ca213c05242c990ea21e42bf825b90f221fc64d8a6112222262117c4fb0fd60b945cc84c30a7e11d20f1c87f0fd2078a0d6c1ad179a028a113c87f0e922a120d6cb9b16ea028c49c81b2830f2dd40d94183878e21fc64d8a61136e2d62026c2d7009a06b2086c46f07a101ae0c18875021a21fc4408a4f10fa1aec3a288710c36112c41d80e90fd6063c31d86c3032e2da4172899700d5060e440818700de060c43c81f717f2044c43e887f0d761d1412d887b023e21d4225810d10760a8c33d863b16de08bc33a819107a60b5c277842c830f061c43f418f90fa20ec33c4187821a21d42bf825b10f621f43a2880908e2118c02388b7044e0ae40de80ff03ee06b20c1c87d021a21fc35d8875149e060c440887f10fa0a8c5e789c714e1060e440887d021a21d403782c910fe1aec527818f08961d1461583c7193220ec15181870ca62e6c2f08a9501821a4c0b1810d0f7621f438c8c0304b621ec13c8bb117da31e43038ae506c62b3c378889515b22a0444e847315de09ac2fc8b1517ce22b45b88182830f21c4074861b0fd613345b486c305ca265c2d88213030d060e5ba81828593043443e8875057321e443f80c305710b0643e87450d7611c45ab8b18857f0f1c116887e831f20c40c788aa85731aa443f42af85c60ae2151c87d10761b1447d422f8b5e073c311874510ea112c48a849f16ae08ba150c923081e1b3c3038353174909ee024852e826f300c1e488b518f20a1c09b81c684b7055c43e41af80de045c4d4410d821a21d209aca8d10fe1a3406d410d80de043443c81af10f604d40dcc87703ea163c2d58073024e00b209ac87d10fe1d1435d81af021a220441d813510f621e4037811f00ed04d6438861b09f61fac09a41af82ae21f2086c10d10f621f439d887e821b01bc43b83b510fa06e4438861310fe11c435d874506de03e40fe80470b4625c45a789dd0d2e2d6c2318699182a279442780750cee21d408681af0a062c3c4c183a28373220443f847110fa1aec3a2873108c221dc30388750c1e112c41d850316ae19ec15181b916321be458784cb07be16c428582e504b62b0a037c06f10e908ee28883f916c908363f1820c816b1a3c05a420d8ff60372037c06f07da22020e9c43f0b4d05ee30d82ae826b21f422583e30a4a1232088c217047501be03788748213087446e40df90ee07d42c785ab06de011c07c812703a611f416f406f80de220444186bf09d221fc477882d01be165450589c705ca1bfc36640e990e2186c15040df91061dac271406f90ea220c43f86d3110205ec417886f01d221ec13c8bb101be31a41608c2b17de2c4c63c89ff0bc21dac037897b030216542c88a13108e21045448a0b0ea6300c09a8a810bc61c2c3748ba7113a17e413d8c69185621fc44186d3110220bc4bd806f0b2a16445448a0b18061bdc60c8bef01d22ec443d8279162617840bd887d0582037c4378181108e210409a8a810bc61ba444e85f9115a22f43858ba710e2284c573887918f20084088887f11061dac08441119736336c58a8b2b16e225cc22c8b2f11ca2b3c027820d16ea10245fb8b6b1816044213dcc990dba09f43f187e7173612cc2b78b15084a2dc41af82be826b21fc3698a0b0ea621ec63f882f0ed62a5c43c81f50c3613343f584fb026a14742af852d0dba039441f803904720d540108247059a144c546826110220d2407886ca81d3004c44140df98d22204160888310fe1b4c6158bef162621e463c85e1152a03e4060869302c60b2443d8bb104f221bc2c786070e6e04bc4388a7f1806326459d87eb05c21dac5cd89a313e2156434a889d04f617e43858ba7162a2dc406f8bf701d22dd2164c013110509ee13d88828583220c43b887f0da622040bd8874843f21ec46e821f008e07dc4d1816114da0b04026c04d07b901460bc8050858307dc54489a30fca06b201bcc1913821dec3798aa3006d05ee441884d0b0a05ea15fc98901bd0aee1fd894c81033224645896501010ae611c89aa856b025427a42af8aca100467942ad82260584536856c813721ec5d7809a8543142453a42118c36101c3a48210853f) (ReplayFast.packedGroup 6 0x21d463c80371736005c1c38289071a11945268c03061a03ac00e81f501ee31a45678af5112a227403e800710f601bc011806b10e2007400b81f50ea20a24526809680fb0af403e8387078e00dc46980bb1a02022203ecbef014617e458a88ad16e222f44b98459165e23940a7842102621dfc6488ba100e2213c0d2880900fa000c05e40a38bc2178c3498af500de2e9c589880900ed022614782930102228c34c8892803b008c438800710f601bc035801718061d441448a4d078e234c1e083c5006200dc5cd8279176227fc2f08a810bc61a4c0b18c2b10fe326443a8c7910ee0d8c40480bb112a2c4c5f7889d174e284c2fc80890bc2178c3498363174e00645eb80b9172e31a40d6401780de008c1e3806b11a60f041e28871000e00c401b887b003a028c05b800303ea0ed408f8751022603e41b7804703ae005c0b3801f02de04f40a18141001e0b7c03482e9043a044406982c5065102ee43f808b149e020205bc00710f601bc011806b11a60f041e288710062047c43f8875101201da041c3b50106066407840a3800e21ec0118871003a07d404b88710046044a04bc0f906de186200ec06f00460f1c03588d307820f144388007006200dc5cd887b04f22ec42f08a810bc61a4c615887f193221d443b83631012022c5278b13054a2e9c44e8b151802300c0408bef003a02240118871022500fe5cd8b75007e0b0c0d9408996262e6c43d8c7903ee0dbc023801f159e0af456c8b97030d00fe63481ac803b01bc43a802300d6234c1e083c510e2001c0188877011621fc527808117de300c43d82791762178454085e310122c4c152889d0d260d8c5d383c7006e2e6c58a8c01000630ac64c801d10e2008c089401d802e00cc00e801b00322c4c43d8c79007e2b3c06a8ad9146e2e5c63480a2810321fc54486bb1416271c172864b03aa1ca203dcc2b13fe1c644b98a1308b210d42188acb03c900de43f822708de078a018c87b0ea203fc15681f702260dbc0238289012601a43f2812902be117c10b821d0ac205ac11a88dd05a60ca2003c88100de008c0c18006802f076c0f7400780de008c43f868d00d6178454085e30d26058c4388c2b078e32641e283c118f22a5407f81f71246044c1708b8b0f5601ec5898ba7086e001c30380f918d22ebc0dd815714c21d5c01b8bef0bf22b3c1d9840f03be22f45098c0313fe25cc22c8b2f03ca2394605814f17ee10840d38131089a1dfc4e88432800f001c2f08a810bc61a4c4388923152a0b845c587ab02c601ec5898ba7086e008c08981f701fe01bc43f868d00d6339c61583c719320f141e088d310ea31e443b8ae5172e1eec1ba815714c21d5c3688bef0bf2005c53b827f03d22f8c132862303b60c342628acf174a0a840ef803100d601bc3a8856d06de011c08981f701fe01ac037837902be04a40b78217043a158408882f706520bf427982c511c500c63318bf702fa1164218803101de00dc51581e480630af42f085e30d260b845c587ab174e058c21b8b9706ea17e40ef8ba50cc62fdc0be8459086207946018c0a802f178454085e30d2621c44918a9505c22e2c3d5807b16262e9c0b1843710ea2e5c1ba806f0046055c5f785f910fe1d5c5308ae5022607dc346806b19ce30ac1e38c99078a0f044698c790436089c45f836f173600dc5d78ba301760c84567839903f1001e4388023022607dc037887f0d1a0f1c4698b9d090e00c4037802310fe1a3443880ff03ee044c243872d0eae282c4ff85e11502178c3498923152a0b845c587ab02c601ec5898ba7086e30ac1e38c99078a0f044698875000e26fc3038c69175e06ec56783b3013623fc64d82bd0da2055c5f783ef03be005c2378be314261b0c05b8b6914e62e6c2698ba30c161ecc040400790ea1eec037802310fe1a3443880ff03ee044c243872d0eae282c4ff85e11502178c3498923152a0b845c587ab02c601ec5898ba7086e339c61583c71932234c63c8ae5172e0dd410d8a7708de11ac1328a130d8602dc5678ba517361ac43df836d012e077c1118bef17ee0af43688ca702fa2da4539845901f6134c21881e506f2182c3d28047000d00c643b80730062022414540179856181c5d78bef0e5a01bc1da816b002e0af443f875718f219fc5cd8ba317722e540fc4017802e2bc2040c6b517ee05f422c80808447112c41d8712843721c407f887f00de01ac0fb81130e5a1d5c615867f0e660da45cd82cd01762ebc3a8804702c20ab4536815f0252075c10b82710286050412240bb90e203fc15e85e11502178c3498923152a0b845c587ab16262e9c0b18437172e0dd45f785f917462b9463c8acf04d61ad460181b2810331e445e81e5165e1e9447280810f8501ee4388023022607dc037887f0d1a0f1c43a860f1936298436883cf125e121c03d82570516010402b807311e60b2a03dc87500de008c43f868d1936298436883cf08e202ac1e3892f10061fe4289873f0c1e21dc2bf85e918ea16fc4478005106600ea02bc7f91006326c43f8a610da20f3c34684710a261cfc055860f0afe17a463a888f106600ee43f868d0a260e0c38e8491098a33746534023910221fc43c847110ea00ec10d887700f6160c011851101c622642c5860f0efa094c02b87eb0a2203a439085371209015e43d806b00de1d4402b407b8046)))) (q (q (ReplayFast.packedGroup 6 0x29fc17087eb0c361a3461581f7175e06ec2fc803b039a02540f58b97081e077c02681230b0208cc00c404d80562c4c2f08a9501821a4c037806b000e005c43a800f01d221fc52786c300662b3c57a8ba700b606ec43886f117de17e456c81f718561a345d7803b039a02540f58b97081e2b9453f82e1005207045fb8084808321fc1868ca6807b07dc3a889e7039a058453640198426265c3278018807721c43f589a2806721c426687eb0c3607dc144809300a607345ae8c5f0065003e43a87bb185600ac58985e1152a030400b81f7000e01ac037811317f22b3c01b800f0312064412f8ae5022a326401d8095008219b431a8145150200fc5f7803c807721d443f806f00d6001c00b802b18561eec0fb8bf9006e003c0c881151932293c58985e1152a03043498acf15ea2e9c02d81bb04be026c0c48ae503022ebc08980ff0d1a0f4c000803b17de00f42078a8103be186c3f583f3009a05c40b48145028e04fc0728cf3057a05545cd86c305ca0a1c10989da809b0fcc3f586350092043436182e50fb618cc1b985de807f1a2c01d403d975e178454a80c10d262bd45d388ff00b606ec04d826b08122e940d3844917ee021201dc83b10fe1a3406d844b16dd003e037806b002e07dc003802b17f200dc5d78b130bc22a540608693159e2bd45d3805b15b2044c0f080ff10ea1eec615887f18f223140e7825503da025431181eb11e62b945cb85c506ea300c1d883ad149e04d41418bef0bf200ec1b38115001e04f4036403b9932103c0ef803b13820af444383610e5900ee14380671736069c3a482c708121b441358a8118d20fcc0728a350456071c10489ca806f1d4415640338f2a04bc148402b802e001c035806f12d221fc53086d50da20f3c243802b10ea21fc53086d10daa25a42df8005006621d443f8a610da216fc002857f08e201bc003801712d2144c39f86d5079e02ac43987570c1e015c40c8bad05c60ad41aa82af0fe6119c1e5823d0cbe31941e986ab04a200ec17a86b701f900ce43880e900ae2412015c87700e606240f5812b03b9008e3a587e71049005e003806b10f221d400b851110fe11c42c1880904a60f3443b85e50562301c2a8401780d601bc00b887b0ea221e443a860f000e0dbc601887f08e2008c43d827917622c442f08a9501821a4c0b18879002a2e6c2ac889d10fe11c4615836f0c1e31e42bf856b0e460ae44388a8101f22fbc0d7892305c20d8c2fc8c9917162e9c5cb803e804721dc039858f0c0e03e4053887101d220f42828c130b161a54554401d90f21444673889916b20b8c666401995ca2e5c0e08066802f21d443c800700d601bc43f8a6104b6030c52281810afe0be443b807303d5001e440801710f601bc01183c7003200cc43a887f000e00ac26687eb09f60eec2b4887700d61d4400e8303006d0076037802310ea0f1c43f8007003200cc3f584fb01d2007434a822e806f0dbc07c89e7165900ce011806f10ea0f1c43f8007003200ac43b81f5006e13ec035801710f61d443f588d3023e00cc1da83030daa11ac21f8a4d05be23cc07b89ed0dea053421c8003096d00ce00e809105121fac27d801d0d2e1b0c1b8806b10f6047c037809101261a6443b8083009a047c43b81f509f601ac03787510fd6186c03d8277007a00cc09c813b149a017c59880c701ae1a641c588c108de235203dc01d0d321a5c544809116621b0c049848302a203ec27f84fc809b01a40d8401d8c3600745ce402b89f61fac30d808b149e2fd4544801d918211bc1fd84f90a7633ca00cc06b00de005c43d8751000e008c1e283c111a627fc54a803114fe0b8400e82890266006450980f4803b21d4037806b0046234c1e083c5002e00c4074887f10f606e452786c3152a29fc170804706de07dc3a88007099a1fac00e8a7f13fe284c07a401d8032163c07c8133025e07144d1815d00d20eec34c817902e606c200cc06f10ea008c1e3887f000e005c43d81b903ee011c527806b11a60f041e2803101d21b0c00e8b13172e005c43d8279176201bc43a8023078e21fc00381b903ee011c527806b11a60f041e2803101d21b0c00e8b130bc22a5406082a5113a0064074887f149e1b0c26687eb0c360f1c2cc844b10761aec04081230b02140426b89970b620eec3ee85b90bb617542db895b05a21284154401997de17e43498851174e0064037806b11a60f041e2803101d221ec02381f710fe07fc342823313ea1f940268a45141500665cd8c03099a1fac30d8c2b193231e4015801710f609e45d8806f10ea008c1e3887f000e06e40fb8047149e01ac46983c1078a00c407486c3003a2c4c2f08a9501820a9444e869310a22e9c47f8c0115ca300c26687eb0c3632fc5eb801900de21fc5278a7f10f609e41e38c9918f21c6404088ad04662dd435e807a80332fbc00c81ff00a22b8200cc0170032300c037802318560f1c64c8c7918d206b2015cb7503660af41d087e5025e081200ec1c90afe2d246708a591511005e003806f004621fc1e388750d1a005c0748c9b14c205645544017804601bc43f8007078e09d40fb868d0fd621d430d81131936298436883f3134a2aa423783fb077a33cc024802a800f2204037806b0046234c1e083c510e2001c018887b023e1d4413c8bb10bc22a042f1869302c630ac43f83c71932) (q (ReplayFast.packedGroup 6 0x112c0db818f110100ce58a8987038600d401988bd17de232c38c804c80672e1c019817d0085000e001886e804720dc011405790f221c407480570a0a1db465e405790f221c4074844f1691014e43c850501c500ce601803280a321f425a82a314e1010e45e88cb008501364b98043807611642158b2f007a04c2020c12702c100fe2f080c0807b3244057403b9932053a01acc0102c900ce3608164805b17e40b2402b97161eaa014c68f0055006600c887e800f001c43f401f83d6220a00dc01b003d00861e382ae802f11c41304011834221e2001c06f006621dc1da801105c600b443f8003002e164c07882390da600a401d82af002621c401088750f26220443888750c3613ec009876b0fd620bc07484c107c605ec28e8475006a1dac2c885951512099c63f82f506261b2a01ac755006a124423f8ab70ce900ee001806f002221fc019802d002e258443a401790ee01cc00b402d90f6004c00140119102000c037803b10fe00cc3b5802d0026004443887eb09f602345da89f1100a1a5443a882f0c36133455681d3151221c43ba84c304b20eea008c003006621dc035803b00de00a401e801303ea21fc016827d0b261b4c3a8811f010621d401f8bdb164a09841768011023603dc19c8071016202cc05481cf0296052409e845f08aa017c42f8298807f1dac238882b0a22163435c81cb17e200d4423823a807b00ec0378003006621fc016896110e900b643b81b90c0e163c43c88710a0e00b201dc003002621ea019c87f000621d407988808053220443a803b10e2186c037803310fe00a443d800304821dac41780e90fd6133407981b909f6023436e84750d2a14c455681d30f1900ee014887b00de00cc01d811f00ed00ee001887510fe03cc4404035905221044134033800621d4019896110fd00ce43c800310ea1634014887b006621d4001887f01e62202019c8770c0e163c4388507113221fa016cca301c20672014c013000500665228006802f09bc621802c800f1d5c347872e80072204003806b00de005c001887b0ea2006443b81b9076a23d40c482b103ce0bb45368875005201ac037800310f61d4400b8007003221dc47a82ed14da06241da81e703ea06e408f8bdb010611940f5824d002a239c0348483018e117c17b8307053a0a9c4518b7f0682291a014c8710fd6334c26687dd08ea14fa00cc06f002e01ac001887b10fe1d4400c88710fd600a40c0819303220f4c43a82f90086293c30d8297006613ec1f18bcf0a520a0417a4029803221c443f802909f621d40458a4f01d213345228bcf08ea0a042b38563131611145ae8833106e128450540338d8621c4266861b14da1fac0fb836f13ce31840af815b007203ec29084d70af615dc1a34029803201bc00b806b000e000c43d887f10ea293c07486c30066006443a80e900de005c0358007000621ec43f8a4f0d8621c430d87510a0a2a940de8819007200a414489e702c23182019c033007900a60298054803301bc00b806b000e000c43d887f1726003c43a8809003207da007c87b1726078401a80308007005c003806b00de003c4038041001e00a40c0887510fe1a34026806b001e01bc00b802910ea21fc40480030d1a06440c9880717261d5c527803f05c6121401d82f9024a09ec20c403b87a6119401d404d90e203a43f584fb0c360f8c0bd829705ea293c140404190ee0ed447a81890562079c17582ed14da25a4380887117b614445d6887e807f1784037801700522b3c1cb88750f7606245728b3f001e01ac43f880916262e9c5c98177086e06ec3468a4f032a062c04d8c99047e2e6c5d780030302001c0fb81d1052e30ac01f8bef081e077c6348ba3177204dc45e82c3010e097201dc001042a2cd4110402b84ce0b9417a845100b900a60078807002e001c035806f03ee00a400b81f7001e001c03588750032202443f402990e21fac27d887501d2186c266802910ea202443f4029800625a40e6896f0256049c3ed84650eda1b0c4738b691981006600188c4801f005c003806b00de00ac026887f00562c4c43a85e1152a030400b81f7000e01bc007887114fe03a430d82e1007606040c4820704be12c4152837517de17e452786c3003200a40238a2701f6135c653402998d204b4074887f149e21c430d818109622fbc0c48ae5159e0a5c6158baf081e077c45e8c030052048c653402990e213343f5861b01d231e411b83f3132e070423a89cb17ee0144465817d1816116404e808e803321d400780e910fe01bc0358017007621c430d8181149e1b0c14b8191032613343f5868d03ee00643a8804709de0f4c4f38a6d0c6a010442d86d10cb600e4290857b122d006664c887510fe01bc0038017005630ac54a800f14fe0b8401d85e10182081c12f88710c3606042588bef1626062415283750bf2293c5678ad915ca03a45d7840f03be00a400c404d90ee01cc47a818903d60bac04a8c38803303a436188710fd6186c11b801905c900a6091802903822fdc04240418d861fac17283f30c661f6c07d8796807721d400788710c3603a443f802b002e001c035806f149e1b0c019803d007632644b78095008211945368053000217cc5ae403b80562c4c2f08a9501821a4c037806b000e005c43a800f01d221fc52786c300662b3c57a8ba710e21bc45f7805b15b2) (ReplayFast.packedGroup 6 0x443a400f8e8a1aec33a40098eb20022000c881000221fc001876308e200bc0198017149e136c5448b4910e221bc023800f0a3600642dd82d7009e08040fb8a7a801f21fc00b8a4f0006000426d8a8908e200cc017886f0ec62d24438801f0c1e040c31280cd03c2003c5c983c50061005e019802f003e000443f8003020611c44378035002e015a01ac877005e21bc3038033800621fc3b1800110f6103434681f1014900be00f80010c1e21fc01180030ec6040c238851119da13743e4805d101201945f8828514861a642c1869515122914438887710de21ec58781bd03c2047c0fa8189060610fc21c842f00ea072c3188629017a08ec159859d106600bc03a86f90d4e17ac0d1402f806a00bc10c821509a20b7c5268822805f21dc155824f01a20364073401f80061d8c000887f08e2183c43e865308961cec28187450d76127c41d887b040612340cb886f052a01542318877008e07f400f86990a25007e43e88811076112c307881716ae12341f58b4b003e0c8422f835d049500ae43e800310760a7c0a9401f90fa000c440803b1076065a000c88110de007c43f80030002293c015887101d2027c522802f10f2000c3ff88710fd6027c3b1802c805f21fc0008a4f000600ac43880e9134e1fac3ef402d9512282c16b821e805721fc001801f10de040c015802d008e21e408f811303c207dc0018b930ea2010401b87e501fe0c446708635048629b4232806905d20c040b5816f078a0442016c00310f61ffc43f868d0cce1d5c0fd8001053e1d8c5278853005a048c0858028805b000c00f8879022621fc030804910de07dc1878305000621ec3ff887f0d1a199c3ab81fb00c200040798763149e214c43c8b9d19ce06fc0cd839d05ca2da44c886ab098a1eb4490895b0491007e440887f00060004527808b179e007a013c87b0eae0d6a00fc76310a6290c52586dd023219943c3841e8037293c5e7808b00061d8c27088010206214c43d80610cce060c4c8841108262c343d689210f121e2c4ad8445022624542f685a8800321e443b81f3000221fc437801b1102084430d868500060df40ff84cd019208dc1f98c59178205c4131401b800621fc081887710de21c4015887903c2062400088810ec61fa400d83c5009a01fc018401b8006000443f810310ee21bc43889f517b5000643c800310fe040c016802b11020004065886f002f1d4403340018006220443c887f02060004016802b10e221bc023811307820f1443b818903e60dbc07c81d913ca163c04b801b044a2cb422f8183042e08740b5816f11ba041431e40018002005c016827910f221dc001887f020606245cd81f300562c4c2f0888118d219c406587630fd6133454a803f0e161ba45d386af003e18ac55788c5024e04ac59e859b14fe11945d882e1004e21bc6158a1300be300c019402782ea220200fc017000621fc44080cb10f200ac081802d000221dc0c481f3076a03e42d58059003d000600b887f00061ddc016810310ee21e444080cb035216442ca8101151200045da8aaf00a221ba00bc00310fe040c43b8871017e21e40f98189118a005c016802b005e009c001888110e200b443f81030da606a42c88595151221e40898877031207cc1b781d9012e1cbc1eb886f05ae0424112402f800621dc43c81f310fe040c4388189118a02fc016802b0026009e43b818903e60dbc1da80f903b21d442f2805905da007c0138045005e05a40a18688805b000c43f887b0d1a00b46568880805b000c43f887b0d1a0c5c0308049020621e4015887100d60f14016807280d721dc43c81f310e2000c43f8103022601840248189005601ac036806e80e721dc0f981130f9e07840c4800301f20764188863506f21b9c47882fb0e8101be18285e480db2204001887f10f601842a18b5880d7004c43d405d90021d8c046404d8d0a000c113846b08de05b4320850d0dba1a6c08c40358e8e2a9a016c00310f601840168c9b176d00b60018a43015a1434052402b90fa21fc015804d08d600b401a82a3110100b643f8003020621f4016887910de07dc43b818900ba011c0ab836f076a03e40ec89e501be2a640ae406790ee01cc099405f95ce21dc4ff803f06be0a340da405d90fe000c026846f08d61904015887b0ffe1a34487405b8c720b5c33a4051812604ca026c87d089621fc3a286bb0056186c5ab803d90fa000c44084c90b2d00ee4408763091500ae016887910fe0134441887d10de07dc5f6871918062a5454082e1007e17843498871124600ac0b18b13174e10dc0ab819f0fe221ec023827917621aec61581130e8a112c001888118d219c441d82a30ca622f45cd8b1f162a0de45b8897308b2061401d8421026200f45978cd7059e237443b8b6f08c5013e18888dc809b21f400188310eee02642c8859501022202016c02d0006032c44040358006027c3a28be30576269a016c88110fe000c3b182a3005a022c5f18a4300a100b65678bed009a09e443f8003100200d41bd8b9b16262a042f185e10e162e9c43e8763054621bc02d868d17622c545b886e90d5e300c016871912e630ac22c84310ce2284c0278987170e302c4f9818d00761084098803d18d205fa02dc0031126292a026c87b02ae21f201ac87d0086000c3bb887f148600d2021c74510fd00d643e86bf0006))) (q (q (ReplayFast.packedGroup 5 0x189453d825b0a36080443785bb008e0b5c067400790e200ac000802900360f1c4388003000e007c440400788e20004014801b10e214141e380c30042144c3a3843b00a6080400888770caa162c0c08015067e0d3411c8003000a001c06285bb0c82046416b886f043222a46218047048e01c44fc802500f100ae39a887c800f11c4003401b90e200ac007801b005211c4307880910ee2d440008af7056100ae39a887c803721c400087930a0a11c4307800306d6006c007847110e21414025800106d61e4c278865500a6030c2c580051512031443780470a261d1c44080031512190408c821910e214143078001154a1fac133840112a20bd41a184c6803721dc52780110afe027c43781f7025a24942e680470aaa22043f58005018a131c00d87630355001e00386d1016900a6001810310fd008e14d8878804321e434b8695178632f200fc87909ba1354083810f08ee304a00cc5890b160062007c001000621d400783c7020621fa007c003001e21d4081887e80271d1c4d9400f801e0b8c000400f802621bc43f8875001e293c0018853000208e444087630046000c440876310fe21d40078a4f10a600040098bcf0116008443880e90fd6186c27d8a71023214a4332801f0f12107a011c737025a0dac20a81f701f60d442aa887101d20d5c30d8793013e269c522801b1512199442c801f0f121e9c3ff802c803721c42008954801f000c00788770312126c000801310fe220443a88f500420d943b188710fd61a843d8801b000622043b188750002008443886a10f3e1e4c30d882f0a6a10044eb84450b4a08c4107401b825a07cc193821d0629004e00982e30001004e000812d110221fc009887710ea006c001809f10de1fac43d87570cce1a343ff81fb003e0184024829f0ec6293c429822900521b5c40d835b03ee0c3a00dc01b05c6000200dc87f10f61d5c00088710242000c3ff866710de006c25e83cb00920ad40fb801310ee2204007887501e6008c11e83d3061e1712011c00110e204841aa8994803721fc43a801310ee006c44040178c42008a009c18910f6000400780130561003e00788750006040c43f400f90fa00040078877002e2204378802110e1005e007887710ea21fc001887b10fa02843ab86bb0cce1a343ff81fb00562202007c86f00020f1c43a887d089606240078043005e21f40218001078e0ad420a80170cfa06f4430887f0d76016a017c8710e6a186c4b7887f14ee1aec5ab803c801f062443781f7000204b41e3887d10f621fc2d78757001d007e00188810ec621d42668b5d18be1e54222891e802f000417982f110f20f1c15a8ca08003) (ReplayFast.packedGroup 4 0x4c368886f03fa018434683cf04ad004e0038a6110f50026007800880230064011400990e221e4003800300c200140294007800e003c43c400790fe220400884710a22183c003800f085218a42c180c300062004004801f0ec6005c10680dd0ab6144c39f864d120e0acc1364011801e00840008011002a336c003886f008e0dac1aa8471003e0c4c11c80c300362a2443b851303fa004c076401188e2001c00f800310e2220400884dd09a90046440847110e21414003886f1792011c000836b0f26007c189823900061d8c07484c114d211d401c8011025a22a408e8024802311c4282800710de2f24023801f0626000400180c30022106c5448a4510ee2834613821908be28bc4ee402585ae16ea010c007088a21f438b87450d7619ec440401f8daa0d62003c8810c1e11c400f887d093e1aec3a2844b0002001c1aa82390ca620ec60e82c104960c8414a845f10ee21bc0fe846319c5007e2388001005200841e3801f0b06144c30785110852008c2c585890e4e001c1aa82390e8e26cc100886f068a0d3415f818110ee0ed443b804701f2018a010c01f08e2183c007800115ee202443b82530561007e00380290002007c1e3801b10ee000408b858f10dd007e0008007005208e41aa820a8037030c00084710c1e08e40018a4f0afe)) (q (ReplayFast.packedGroup 2 0x1c43d800910ee15fc12d4009800a21bc0fe80070002000c0308049001500160028013001e0022009c883001e2582004c005001222040028007003a21ea004c22d10ed00160078879001221dc2bf80050006001c030400590f2183c00286008013002436a80128013001c00488791102000408b887b0006) (ReplayFast.packedGroup 1 0x10ea003443f800108e2003c43c40018006040c002800710f6000400183c710f2002401380108013000400283c710f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000000006000000000000090044020000010800000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000000006000000000000090044020000010800000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000000006000000000000090044020000010800000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [47, 52, 77, 86, 90, 100, 103, 157, 158, 215, 235, 250] 0x400080000800000000000006000000000000090044020000010800000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
