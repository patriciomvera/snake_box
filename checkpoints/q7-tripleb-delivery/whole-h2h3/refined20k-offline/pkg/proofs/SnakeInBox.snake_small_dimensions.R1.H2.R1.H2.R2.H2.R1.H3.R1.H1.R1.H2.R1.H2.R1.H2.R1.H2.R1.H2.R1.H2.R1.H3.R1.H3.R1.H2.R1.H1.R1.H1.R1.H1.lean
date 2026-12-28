import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3)) (.fork (leaf 0x2023045e8a1) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c4578ad) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xb6565234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11318f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d452895) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb255d2b8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c457831) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xba56d236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x17a2e45a895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec39833) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc758e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346588d)) (.fork (leaf 0x10a16f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x19222424809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x2022043c841) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17626c4581b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1822844f89d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb8569236)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1161bd) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1111f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11518d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c48821) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x6604c)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61ec39863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a25449815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1de3ac738e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x10d1cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1da2c45682d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11b806)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10e1bd) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x10e195) (leaf 0x106605262))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc48831) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x87)) (.fork (leaf 0x1141b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1111a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb155b2b4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434831) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x10d197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f460881)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb956b236)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110a1f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3b47586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xb5563234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1101ef)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x2023045f8a1) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11d80a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5d03a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2023045c8b1) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622b44682d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762dc59893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xb6d66234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a472869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb2d5e2ba)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc29833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c457891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x10f1b3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbbd702de)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10d18f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x73066)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb0d5a2b2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c437851) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x20220438841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578a9) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd219c32863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb4d62234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61dc39833) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d1ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x112a23) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x11718d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5602c)) (.fork (leaf 0x1722d459895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f821) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xbdd742e6)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6704e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a859) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122814))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619431843) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1181cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf61cc2d853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xb7d68236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394568a5)) (.fork (leaf 0x10f1bd) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11a804)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1e22c457831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x118a2f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11218f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x105159) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb1d5c2b6)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc5789f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da39471865)) (.fork (leaf 0x110197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132834))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xb5d64234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2023045e8b1) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x17a2d459895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844e899) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11d88a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaea1c3cf37076e3ce21c1cf8108e23e0a1c0cf91034a3e4a1bfc6ed0dd6060a1b3c88b06cd0dee5648aea86df1d945d5876a86db1ba4373818286cf22240c14365826a04fc0c44137826e06221b1ca9b15462c621afc39116b20e4a1aec8d1177e232a178c2f1161109ee583827b16b609da13dc27b160d0d6e3728b0c866f115c5864089811215445844335871a0e5403b83b303090cce57e810f082a05aa0b0c8c902c2233a198cb0115521cb2197c10f07410cb658686dd150a29b20b7c16f15f90cae2dc8af686530d2c188c47b08a50c3623f8ab516010bbe46c82ee86070c4c17c82f3853e0a840bb42f185b222c4177c8dd03110b962de8af685c711ec23e873285c32a5c542845a85bb21cc43b818285b32c24456816311610b5e5828af705a20c6c0bb81f5049d0b4e14b829302ed0b4657b831b059f021406542cd846607aa15fc27f050a0612158cfb31f8507960f28df0855f07946f742ad83ca37b2153c1e51bd50a960f28de8836306c467f429d836233f2147c1b119f509ce0d88cf884db06c467b4115822a33c2134c11519dd098608a8cec846f0454675422f822a33a20dbc1b719a5089e0db8cd0844b06dc6674223836e3332110c1b71995087e0058cc2843b0774638421b83ba31ba10cc1dd18d9085e0ee8c6a842b06fc62741cb839630fa109c1cb1879074e0e98c3083c3074c61741b9984207840dc8c12841f078460741f395ea1fea0f7caf109e907ae18582f883d3168c56a876c83cf17d42fb8b1883cb37940008de683bf1cec39e873f0e820624433886b163105ae0b58afc83ab25a44b5818283872c14127803104ad07066238c49037b153c57f41b7998e063c664411599ca339c089c1130c8a2c0408a8b0a82272bf40898b0a836333cc0cd8cf4835f166458141ab996a32cc6458b3b1919002e0058ca11961002e0f281b103ba31cc0ed8c6503aa31540e58c45038606bc0db81bd038206ac0058fc11f7e2f52005c00b17c506ae0d58bf0838307045fd41bd837a30220dbc1b7183106be0d78c288387070c61b41b183ba076c0df81cb03a6321c6448c7718e231846318c5918a230fc61881df037206c46088c13181a30040738bfe83bf30840ef8c1c83cb07740ed81bf193a327c6458c8d03c6320c6388c63189e311c59a8c4883c732346458c75167231da0f0c1e117fa062c5ff41e1836230020efc5d115f10776633819518d1076e0df81d518a506fe0ed81dd037e06e40d88c23184a30746088c13181a30040638bfe83bb074c61941db839631020eac1d503a6070c61a41d58396310a0e9cc2b000630b20e5cc39031a30ea0e1c1af037e309a0d7c1b7035e305a0dbc1bd036e301a0dec1c1037a2fe20e0c1c103863efc7de8bd28387002c5f041c183562fba0dfc1af037230520d7c1b7035e30120dbc1bd036e2fda0dec1bd037e3ef47dd8bd0837f002c5ef41bd83562fb20dcc1af0362300a0d7c1b7035e2fd20dbc1b703723eec7dc8bce8373002c5ee41b783562faa0d8c1af17e606c40db8fb71f6a2f2a0dbc00b17b106c60d58be6835f06bc0d88fb91f6e2f320d8c00b17b506be5f481ab95e62f92005caef17ad00260048b79001506a60048b77001506960048b750015068e0048b73001506860048b690015001e0048b55001500160028b29000d066e0028b27000d06560028b25000d000e0028b23000d00060008b210005063e0008b1f000506360008b1d0005062e0008b1b0005062657a8af1162906165798aef1625060e5788af5162105de5778af3161d05d6570800a82d329140054167901e001a0b2c80d000d058e404800682c3200c003415f9002001a0aec7ff000d053e3e98002829b1f2c00141498f8a002a0a2c7c10015050e3308006827f1964003413d8caa001a09dc653000d04e63288006826f160400341358afe001a099c57d000d04c62bc8006825f15d400341218ae6001a08fc571000d047629a8002823714b400141198a4e001a08bc525000d0446291800681eb148400340f38a3a001a078c51b000d03be28c800681db145c00340eb8a2a001a074c4cf0005039e2658002818f132400140c5800e131c00240c3800e131400240c1800e130c00240bf800e130400240bd800e12fc00240bb800e12f400240b9800612e400040b7800612dc00040b5800612d400040b3800612cc00040b1800612c400040af800612bc00040a5801212b400540a389120022050c3310011027e1128004813b088c002409b8442001204cc21f0009025e10e8004812b086c002409384320012048c2170009023610a80048117084c002408383d6000203ec121000901ee08f800480f3047400240778236001203ac119000901ce07a800080df03c4000406d81de0002035c0ed000101a6051800480cf027c002406581360012031c0970009018604a800480bf01f4000405580f60002029c0790001014603b8000809b01cc000403b80de001201cc06d000900d60358004806301a4002402f80ce0012016c065000900ae031800480530184002402780be0012012c0310001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x83e107828f03a63374130420f9a02341a0f0c1e104e608dc1118cda83c3340468241c1842e0f140e0821303c2083c24d453b9db20c5476b4539927e2be2208c8db11ae104417744bf861e12fa29bcb030f4e1292205c9ff08422c1a07bc18f067e03ec07b433195060cc21e6cb0d08d20f321bdc3b5081507b600081f7067a07b2004c00906f5129e5858aa915560cbc580432986522c3222dc6ad032232d465985f30bda12d406d8af6882f105c0048325092a129a091c19b076a04140bc80fd0245115e586845b16ce115a1b7c36f160514d634a8afc8a67116c586445388a62c3222ec45d16190e861d08b0a8a631cd4580452f8e622c02296c71b15fd14ae38c8afe8a531ccc58045278e5e2c0215ac2b51611127e00087d8834b069456141a98352127a067c0cf15ed14962da8af68a471d9c58145218ec62c0a28fc8b3161114764578b088a3700040f6451991622c2228bc0030a5106860d089488a2b2174582451390b62c12288c18f01ed0ace1598b08856f0adc58442b985722c2215ec2bd16110aee15d8b0880ff063403f40c981922bda069c0d315ed032e0658af6819b033457b40d181a22bda127c24f160900ce0c5803282e305c457e424d849a2c121d1c3a316150eae1d58b0a87530ea458543a7874e2c2a0b6c16d15f9056e0ad8afa82ab055457d4071800601c20a8c15115f5055e0ab8afa82b3056457d450f831e18620ddc1bb160109d613a8b0684af095c582425584aa2c12128c2511609143642a8b048a1706a4572450990b22c1213ec27d160d141e5378b0c89ff29cc58644fb94d62c3227bc769160513d638b8afe89e729d458644f194e22c32277ca6d1619115622a8b0c89d7177c57c44e9831a14e2273c5e315f1138e2ec8af889c3178457c44dd8bb62be226cc76b1605135e2ee8af889ab1d9458142258ec22c0a10ccb0d0dee1c2c536404b80962bea0e9c225043232f465f81ab09aa086465e81ab196632d465f85ed1946329c64881d318ea06bc63b44d595ee32846538c9103a631d40558c768433328410c44d39d5a0fd475744d18ec62c0a0a9c15315f508ee11d824302ed133e57b87770a9a0caa266c34502ed132e01c8184899327fc5d989f68937126c60f4219843232aa1c1c3831f0d131e1c18f848383070462543c5878a316a262cb090fd624a445644c390ae2c12260cf611ec6108458544bf96120c4c18c8b050fd622d225ece5b050e397225dcd8b0e86363225ccead11be3aba25bcb05049e025412844b58d6a06640c484b3800a0612258cdcb04363722257cd991b36362c6c68d7f16a635da256c72d160112ae17b8b37060112a63d38760894b168c3b044a3821e0ea2129cb0504ae2cb412944a184020ad224ec2f308bd0e9658081bb036a0ea4031835882e705cc57e4331950a2a24584820107190c9e46d88d716310c4643a8879060b0c445864291860a0c8c18042799602159c198421f883204a41f4421b96061eb457c4215864e2be40f1c5670bb1077658280f3022e214a0edc2c511be2c220dfc279160d06de1d28b0a8363062c26a41158c4a1c5a056ce5b05223972005c49d094206c408a81cb19c606dc10d8215001606fc0ed81dd198633140f1821f18ee31d465a8cb3188e312405685ab15ed087e6278c63043e31dc65a8c590b822be210fcc7118be31bc6428c99194232b210ac21518fe087c0d58c948437087c0d5821b193232bc0058cc489433404685449d9a3a343a113cd011a11072e113849d043232bc0e5821b193512766608219194232aa10cc1cb192e32540f181d3837231ea0e5c1b9042a32020dcc219093a12840e581d3093606e2250c1c1189912761e28c5c89372c1c24d8af9183a141460d449b95fa307402e8c1a800f375c0038dd88923384c0028e1489172c1c71082411c45122657c8ee7127e3ba2235cf57080e3d621c1c3831f0611ac7c0438387062c32243cfa303523e9210ecfab00123eb210dc215190a08741e281db18c1085610d848703820852243c3c518bd07066238aff189207040448af6890b2c1c7038e0504222c2a0dac1b516010f1662b83c518b111fe5868a830da629ca23ec7e9116911e6492891f16311166000823108b111d60b3818888b307dc0f6444b8e3a2bfa1e3cf37078e3ce221cca0d13f90eee79b83bb1e71046657e8695027204640c4443791562c2209ccafd080204e434a442f88b22c32216caf90b4610ae3d385d8885325544ab8182884f2be42ee81210387179c0c4409d960a095c0e18395071a027403b818486b30ecc1da818486af0d641ab8176884b2194437818882432be42ee81210bb1108e4568b08883b11a41a0845e883723cc47b818888231abc58c440d941a205c4fc4407880e285c582440b81fa0d7a200c69315f90fee1da80fd072500de01b8afa87ef163448543839f023e0c1c18a8716110fd647688e703110fbe40b896913f10fb65a0817084ef09dc58343eb9a7635421efc8d3171223321eec8b516110e5e19d839687b3234c5c588d087af18f439643cb87962c5a1e7cf6b03463db21e6c34108b90f260c487e511690f162b48af8877b39fc74a43b99dea068477b439b9f1a0e6a1d6cb6508b50e7e39b8b00873b0d0422a438187023e5a1cdc3811f290e261c48b08872f11a422e438b8b0e14e21c4c2b916b2) (ReplayFast.packedGroup 6 0x14a409d84ac8cb30f7409984228caf1f7c24f4655847e08e40bb465380a205da328cd350d5a34da327cb0b1e4e0e1c2d88f2f1e821882326cdf3040a37d2325ced706423b62324cdf3040637d230dc3b10c35191e6c5874b1b191916554856704f204ec294450789e22f24283463f8e7618fa0bac543030505160a281751631190e044854d0195038665a8cb301b603840c246418a1e060a30ec1830c3a143a31fc741163118ee7528eba8103020403f46399d763b3a08cc0bf017603c408c463580b6176a317c0f301d61372316c2ef119d18a618782f88c4f159c57c462383b60612310c5b90ae20e042ba822707360a7230dc3af162d1866078811709b9185e39f8188881f103c585461585fa2d7c17c44c39ad235fa0b0c4c3175a142209bcaf90ace233c0b0813709d5184e39f8528881f0ebc20783a88c231cfc2af852889b7136c0d8460f960218dc39e85308c1b050c09e853089af139c5c484d68c172c1450687eb01eb143407a851487932c2417882ef0a960f222aecaf90bca1574275460987e6087a303cb090fd62a5421146058ac613a2238ca9708e22c22262cb09152a1312301c0a7015205da1b4c369070a1172300c0a70152173a2ffc1b1030517ae0d881d48bd32bec0aa8b3d02b5039657d84b70b960552071c0e501c62c5a2f3c4df0361178e09581768bc30cfc19e817686ab25b458683551615177e1288b5704a914ae315852a8bbb11c423484f0837b06f457b43ed8436148a0b7cafd07da05ba266c3430999075e0eb81d9162d176e01e80a9024e00ca1cbc3971619176607e81588baf1e8c58045d5833e06740bb4041960a01042e445d3843608922e8c1d10a45042608485108b9f0d4c1a881768b9b05445a381528b9705e40be81848b932c141008405049d117e234845e89432c242388b0905a60c2c25045c78b3613a2190c32112522c222e2c245048e05da2e1c95912b6060a101c2030fda2c12143c865050e2c122e0caf701a62ccc06645bd810e033a1e2cf3b078916ee78a8f2c8b533c5479442a79e123b74153457b9d663b1a11bc2371d4515b67448ea28ad73a2474e45699cc239da2b0c0071c95156671a8e4a891738d472842a5854a122a2abcd911b4d15566c88dac8aa714fc6bd45519aca35ea2a7cd651b0114f629e8d508443088469645499a2634b2258c2211a4d12466898d2689131224248856d1e1512262448f1689231244153856b1dbd124624885691d91124624285611d69121611b85591d3d08de11b85571d1508de10985551cf1084e10984b11cc5084e00384911c99001e2428213046e001c6fd4485890a38da109c5490426154c6df45498a8e15446d445478a8a153c6c945458a7e15246be453f8a7e151c6b3453f8a7a15146a9453d84da14f469e426d844209b4694422f8b5212a457c4221845e088468a44f982522bea25ac6ad032212d2243cb030f4e167c3b0438b911614fc0c686df0ac60e2a235c94109f10f3e56e87fc837306e42bd41e18372329c0f08487197508be0dc822f08d632a21c1c3cf070515ce2b983828aef0f3c2bb45b98ae615da2dbcf351e8d16d67998f468b673cd47a245b19e663d122d7cf111e4516b67888f208b573b4c15745a79d563b022d2cea91d8116867558ebe8b3b3aa475f45999cfe3a5a2cace571cd9163e72c8e6e8b130a3c72041e59b6607922c3cdb503c916166c48d9c8b07361c6ce45819b12367a2bfcd5b1ae1002e0058d488afb002c6a3457b994e08ba0dcc57b037231f22bdcc79192508767cd821c853b3e6410e42699f363e7a113cf991f3d072e0e58d30841f072c697400b8396002c69941d3841e345a0e5c57b044e0a7413481d3039633822bdc20f1a3515e61078d18843b3e7410e43819f1e0e021c1cf7f070515de7be8382898f3dec26345759ef2131a1e7cf55079d15ce7a983ce89373d4424d45719e9e126a1e2cf4d078915be7a583c4891315b478342af9dca0aba156cee305590ee677083b909123bba1dcc3b91df915b62b5856d1db61224775456d87723be22b5cec50ad33ac42b0ce9b0ab33a1c2abce750aab397c258ce4909231214719428f9c060a3a139ce0104e509866fe8260891737e411b4485800e122c2488df7090a3822248c4911c2d122e2458e2483cb371c0f242239b8a088a10bcdc1042d0a966de8212800f154c15280071b7612c46e64007800e376a2a9cda50aa3363c2a7cd790a93358c2a3cd4f0a8b34e429ecd2504db0884688422f99720782110c4870a7a09b41178cd9196e088229ecd011a05121e652846b98f2323a0e0cc0d03810ac660581c0843b0ac410e84871f51087610e8fb085630ac423584871f4d11ae10e8fae879f0f3c7b4846b1ebd0f3e1e78f728937126c7b3846b1eb9126e1e78f70878b0f147b2846b1eb50f161e78f6e855f0abc2448ef2855f0ee478042ad855a122477842ad87723bfa153c2a709123bb2153c3b91df50a3e14782a7090a3842153c4911c3d0a3e2458e2c84e709cc14784851c1d0a3e2488e1c84e7122c715426184c209cc2428e0c84e7124470d4261891638a211bc23704c2121470542618922386211bc48b1c4d07960f282370962375211bc0071bc5088e15782230962374a111c0071bc1085e15682170962374210bc0071bbd084e15382130962373a109c0071bb9))) (q (ReplayFast.packedGroup 6 0x2bda398c4290e651a7e00a87308af702dc2bd46318b161a7a250ca8509410a4e11c82930c611b2e43a86ca801328cc00446c38eee1b0a158cb030f4e0ac22ecc5d915f51a8e05e86a28c8b1914580474b867a18c232bc8170cad128e36b85430b8d0efe585847b094507d61a881f487773cdc79c83bb077d1a7634e8b0882c3058458245df8bbe2c122a4c5790a9116f62de8af68a4f149c58047499042207c0c147478fd6283428644f1950a13c23a2caa909e11cde36c84ee8e6b3b3c156432d961a25ac1964733830618f4367872a8e63173c2f8472f87fa0ebc1ca4613961a21d454286d30c251ca643a87288e5b21d4586472b8c4a143a283c5071619142e549850a8e530754365ca850da61b2a0d7c347069205da055c0ab035e2bda393c5ab0b591c9640c8b048a0b09b429e83eb03023482165c2cb09722c2202ec05d0a0a2bf235bceb707731adc76583b88e471c741124721939a3ce238fc7a30ed91c7637186e103050b2e75682cb1d5d1c6e010801f01c22bdc34b8af88e331e8c57c47179d4a18e631c82ac8e2b0e1c585457b88521f8c24f428d9cba396c1468b06854f15ec15347058f4213da381c9151215056e57d815b165e0562380cb03044a2e3c27b46ff8a522e6c297447188e22bfa083cb0b076a041c0db40d181a22bda120c241160d1bf630d80d901be0d6237dc09b03091be65808d7509761bde6bf8d9480131ec400446f58742024c1d444af945228cc1934137960219cc09d813685372204442818283eb0a6c0fa82290be10f2e6cd84af1aea35fa1dfc3bf162d0f1e79b8f39078e0f2a108cd8b0d4236320cbc2111615064e0c98197162d03fe07f8afa8de73aec7a08ecf1e5e0ab4378c6b11e391bbe3bc8a1b0a151bb608681b68dd72c2c20a83a887830f0458546e9961207fc15b46d18dca1b2e5548a76856f2c2415e8b33056d1b263d184ac837b1ddc2a68524811302240de46c78db22a1453b44f5950a13d2362c7f707411b0e57b877b15f6010c06646c18ef6055235fc30f053218522f2c51501ea05940c441998196019406641919a6a34dc0c881990309070e2f281c28d7b054c03a81548d03027c0c2439d961a11a41ce405d80ba2c1a337cf270b6216e41c081c11e5e3d042b8857507362b4c340421184222c1a327cca10355188616986288ae7126427b453b961219bc28e42b18b1613620e9c2b11a462bf457d8d0f0302074c6958d3e8383070432744c183821882244c1c10ae5013e29d84c10562013c32484891e5116ae29d85aa854f130429d82a6878b07041e2456f838215ba1dcc53b077115e61588578854b192415240078562192402780071ca1098632482608a8f0ac402785471b5909ce32482728b1319242c446bb8562074a110c04f056208820e5c2b10395158602782b10c9215822a9c2b1009e154a2a2c2b1009e1512242c04f0c920ac42424213809e0ac432482131ced12c602782b109611ae602782b10a8e369a29ec2b1009e14f2136c2b1009e09b20d5c2b1009e06aa29fc2b1009e14fc6c0457f801615fa11bc2b10c92013c11b45b9838216e21c1c1c1070515de0e085768937070424d4571838215c22d7c4c10b5d16b626085ac855b14ec15642af8a763b5415746b789823c32358c4c11e1d08162c885930305080e101820516111abe2c8859303a91a7e3bb869e8d572c0c24387a70306166c11246a982a600bc0ac44a989522c0a353c10f03751a962578d5f1ad11a8e57c80bf0a02109a350c74f0e9606221f3c3e71e911a7e3d3876c81a3034459580ce8d3b14745d68518812f025c0c2440b88162c2a044c08915fd1a6e118823502ed1a6658686e5155213ea34bccb50bda32ca34acb030dca2c0c3d187608d273cdc33e8f3884fb0afc105827c8d07043c0b9437f9606135427b859f06fd19fe7238b071cd239ac335c4bd1c9e38bc71c464d9cca399c25e8e2f0ab1192e1c0857507361a02293c527174212b22bec49904490f0e24c8b0d15a22c0a107c3c31615002e158857d041e3484276867f0015083e107800a89db060468644c19e060d5478242b199aa335c07f8afa83831304583404f95f6013c0e0866b15ee13b4158404f960a0ac402781c08c9319243268b088a773b6476b831d0a76192c582431d863a2bda340cfa1043919fe0e981ca80af104c1f4403788260e82019c057006e00ca33ec9d713aa06222ecc1790bb1046e08d80e7030518463088b008cf32b3c4a98a768cef2aa455a845c8ceb00f401940ef81de044426e44e381ce031c271467389d603b42714613961a2aa4283455b9602156c3094671960a218c50385148cdf2e141ee466d882a0fa2295caff0e7a14aa225caff0e7a18ac225463183f217c230ec1830c62187209fc4f5027e14b22f8c20d0a350c762f88931063a2c122f8c92d161117be2f885ef1631023e14481848103023c040412f825e04d426e41319552159c464411f8262047c26e446f9e563cf20f0c46f035106e67468ea11d6d06ae0dc81ab03c119ae158804b038119a673286679c72393a332cf3713ae3ce2016c0cf005a032a0c0cd35030234da331cafb030a172c02185e8882310440d08b188c3b075430e41b7961606dc5ad83a88cc33c64795465f9a6a1ad469b465d9ac235a232bc9690cad106e756841b1d5d196e06e81848277) (q (ReplayFast.packedGroup 6 0xfac2a8456f9cb639742d688691631131e2b7839b898e0e6a41ece3b1c9d20ee2a8855690733a8441bce650fe23a32144ce5b05123972326c64d0fe11bce69a8d370322065435644c18de6130241ac7a10e0120ce75086b6906336ac10b482d87d635ac6bf482b8ae2192a12bc257160919a633487f084af095c5978254841f3cdc1078f38905307340aa465b81ae196a315c7eb141a18aa413c19d02112096035838c9047202c2b5481b9222206448544c58626283454a84c5097e150c3db8132902b150440848138306128e2b184a290231e9c2548ba309a915862b082130ad2203e25e8e2e901b18943db462b8c5625ea405c5590ad1202646e869c849f2c14189824e8e6f2c345428736900f0c4c17d44cf9b16133c6c64805890a12e4153404f809e0e6c1e284c6900718f428748018a7224ec25547ff96061b5c26847fd8fd610da274c6e309d10cae079832a822b153454a81148cd3391c5838b051c6212f433447fb8c7a1972274c56509d11fe62c58af88d6b16c437886b48fef126c32547e18a9a1f823fac4cf03091fce5818ad109511d4668785048c9b391c5838e3b1c9e193235acf2f1e323d0479587510c951ab635686b503111a8e0e186a30a021f565c484e68fa71d2449d890a8f9f362c6ca411181da044429a46078c0e2edc21b4461961a1184239845c8aeb15d41cd47bf88c2119458b41c18faa0a3c0e045058f9e1efc282466f8faa19ba324c7d5038113063ea84c0809f1f4c3df87cf0c92013a2b4c7d30ad1001e3e787bf0c92001a2a3c7bf0f9e151a2ccc7d30b310ef63e983bc84431efc11045618f7e1f3c2b045538f7e1f3c2a945458f7e1f3c2a244858fa61f3c3df8649090912c63df84b08d731efc3e786b88a7b1efc3e7853c84db1efc13641ab8f7e06aa1f5c7cf07d514fe3e787bf0a7d15fe3e7857e80171f3c0058d5b1ae508de3e987cf0f7e192411b43818faa0e021cdc7d507351fc63e98e7a8fdb1f3c6ab47e98f9e35523f3c7d31cf91f8649386068fbb2c3422e8b5108a916fe2c581c30b7d19f609f82f086cb140c20042d985b20d9230bc73d0c2d084e3e787d30f7e391c109464b8faa15dc32544fd86aa19b4585420f841e065433e44db89fa136a2aac555042d1f6657d80490fb11f6e5868a830e6d1f6657d80fb0faf10140a94511941a254c4fc407d80fa0612080c2bf0bbd03e608080f90a210936582840504991f565858f8909063e2a3e9ce710fa639c443c8e728fa72c2414c8e72879736141e541f3832e053c0f947d18226120c0db44cf8e86072458041dd960a077408b8bb30a250d9638684cf0a4a03cc1b2410981f604223e7cd4b0db63532352cb011aee360c35247cd961a11a414a8454873b2c3424b829507390a1e72d82871cb91ed658687b508a51f2e01a81848f931bc47974045863601123e3c12d0bc5155e2ab82a48f8b08042348394808b011412c47c39b16071c6c645fd8392357c6c68d690ded0bf617f8b6105f917ee65a8cb30bfa17ec58c47c185460bda327c64f0f7f31d40558c768f7b35ac6bf80ac8db71b6c58147bb8e66394a3dccb09124e153421b47b7902e20740c147b596da10ba36bc6d50dae060a313c5390c4e0d723d9c2ef117a2304339430986460c2417d47b1825a04ac17947ad830a07fc19a44d196061ddc26847ab842e36546d5407980f20612279c4f309f51ea607d838c80cf0ad403382bc842f192410b42a58c920a92111c6490445161e324858683cb19240f245618c921582109c64904251e765848a85084513ce5d284f286bf05dc07d85e106b20d7a233c7a70a69118e231846702fd1e5623381a88f232bdc02185c080a7014c02a81b48f1f0174281816a8cbb255c39543c19b320f2c25d865c826704cc452889f0bc9083e1e0820f03091a863508afe8c8f191c57f40ad9b2e357c2a8408f9cb63974056808e80ef01dc1ca4759961223643ac4037806e2c2a205c41308151e363b7879d09ed1b7e5038a2914051b7636e86df03051e2e78c846e884b396c2128e5c8e4b1c944fc47878f0e2c2a1e8c42107a227fa3c4c1130c7a2bf4585841f07411e1e20f832e8f0b11c423484fe8f072c0c56887008c9336e40e88db6839719240e587811a55072e0e58d428f0334d469b8d23169e34822f3c5930bcd1dfe24b877d852a18a22f9c5f30bf206223bdc58b15f11dd65818ad10e011dce2b386728ee32c0c3d082248577022c04882ba8133027c04c82ba859f2bdc0bb8603059d0826104851a8ed7021c064806905750cbe585847b065d1b6e36d8afe8a83166c2cf818282ff05fc0bd8b1689d31504274476996321d04546852c8ecf23245db88ca8ecb3a9479787639d761cd437847619a1e152457d8d3f1a8206043aecd2109211d6e28c869d062b0c54582475584561d52275c7a30b1613aa02ec05d15f11d663f4853a8eab0c2c18047519e7a126a2c2c7a3044916062c285811b1636346c18d7716a635d21b7c36f09aa126458646b18b36167c0ea45af815614822d6ce5b1cba12f44368b04874b0e9458545ab8b5616ba157c2af0b5d098615785ac842f085c1304649839635122d7c6b10b5d0a3e3588f1e84e709cc324828f1c851d361398e3e8e6709cc71e42ad9da20ab2210c4211615120e55a8483160110862108b0683a32bec57f878f03a2) (ReplayFast.packedGroup 6 0x4ec316494985c62472431c63f10c6077a4a3c47b066d25161ac820b0755250e37883b91e5e3c647a0893080ef01dc1c6468784361a1a3b6c7a30ed918361de859c8287050c1cf860c9283180c17c493f8f360c9a49cca85079124ce580871d0d9113860cb83aa89bb13845c884dc8e8b2c3437287448dd72c2c08786ea9073065c3b3427780b209da06cc0d901be0612278cb0d0db213c220bc3b910723ada0ecc48103b2105a498c64b093611be5858f27070e11ba056c3c905de02b21b8c3710755204e16e88128d0f044c343816a925f1e6c27b47218e423cda496c32505f5025638e887e8117022c04a81be92572c0423d810f03691a9e580847b0d4d1bde6b486f71061248e1fc821e92431e8c0f1491d961604141da81b691df357c6b488ef15fd246624c8ad11619245e2908b9109ed24563bb85970a41244e6ca8222837b2bdc2c981bc921b162c3ea411d823a039c214490980920c4c06649058ace14a2394cad10e51240e00d89008f732edc3dc49018032007433148ff9cd216623e7cea10f9d23f62ab84bb15fd154e57f85530976155a47dc05d04f523e60478195084921a632784908fcf20c437ccd690df1109e78985a11d4e109a3b1cb071c8e12f443444398f6e10e2324c2390fcd109e3938426840b0814268445b958a1de427b426995f2328422d421d84d20872213c7630c910e4656b85a3084d055e57d80fd072201ec0ab413f827e2bfa44ecb010f421b34474451381d6144a442ca950cb115561fc8808842f155444282169013012444e46598a9620222f2c6590bca0f722a3c0bd0a8d23de75b82ac91eb1d3472948f39d720ab2443c887084904fe2a68777027d1e560e7879491d32c0431b873d11d10e7e5c5839e91df153c3de48ed83a222aa14ec52b05dd089e113829c91572c0c36687a109b11f3e75d8eb70e6a22aa002c0050f9d23a61cf8b8b0c1d239637c883091c332d42f98cb2837b2bdc49384df037911565b78454822b2bfc36a87770229237e3bb82b091af06ac24848d59cd21fb2469ce990ad5232e02483130195038e65a80e31965187e4ab86e10c3e18cc28748b3855a0aba455c3b9038121ee717851e906b3a9c75d451f89161fc4723855889671b3441a40ad970e147a002cd77160212cc00280ac89d31644274484b909634d233ccaa90cf10b460fa82d102ed1ab669a86ad1a6d20ae1478f2f070e3d042db882a8fcf0a7c2f8476b8db621ea16ccb090e0e0b622c3caf70ed62c22139c58704e507960f282728b13161c2c4438183ca1622134c38104d1089e1c082268b331f9c2cc48958fce3a4a3f6c7e71d21072e0e587ec844736c411147e99a821fa232fc65f161921fe44a8b02902b226458146dd902a2c0a30ec6dd0c39209e4558b02894b129458147d58faa2c0a408c8111605119e2338afc89d713ac57c457b816615ea34fc0110d3d1e4e0e887928a47148c58147fb8692209a0d4c48d03511f8636787fa83bb1f8458440f381e607721e8c40707a10a4e19e82928caf21fc32b42a591660a92464c7b713f5096e12d826509551fd665a8cb30fea0382433c295061e185238cc71909b11b2658085670d91068643381a0918f3aec74c8ea4840f081c28d48c583a21482339c7a30ce5230e093812502ed1ae635c82a49183368441848b7854222da3b6c6cd0ed922e60da8063037522de17981af104d227e3d086cd044922466ca85548f7b227c3de481b87723adc351ce991d41151e57c80bf0d4507ae14a81ea842f151c10b41bd837a2bda3eac6cd1121109e49d881a83872be40e187d5084d22d60d787dc87d70fac2a748b39abe1ae23aac2950ea90fde567881912760fda3e9c50109b9163648a858d0fa522c60ac8b2b02ad074e0e987e8915f012c0b048ad95ae14da3b0c7610fd11fc673387f08a47162c3d1852290f702ac30184d900de21ea455c58b102122a63d08700914f2c340ea888e914b1bc432445fd8c3617f2451c3550676223a44fc8851b292276189825891372bf4691818104251efe15f82588a4b3aec72787351cca0abc29281c08bfb1efc18b400587d600142fe819088b70fac22d8d36908b32d4659884501c10c5e1ca8b3d071d06a62018465062e073c0d448998d9a2252084c1250211225e024840506261a6c12c48958a821612448c77709b1223e5868ad10e6d1da63b48afe910f066c0474885897635da22dcd0f08b62bea3fac0050be5071e6c58d8d038e1fd2440cc8b15ee343c57d8af919421a5c2824827824a209a292c7f1037306e41dc44b39aee36540568525042107266c58d8d042207240e384b290fb362c6c681c9038e0afa028c051019521ee0e887d88a331c443898518894b1e8c252482982f620a2437c28f1e5d197e0d787cc8a4b197c1f5432b86561492421cd0f15f62bf46918181108521b6077851690d700f457b48699c9e2122432c71910bf02ac112485d815608923ebcafb00921f5a42dc0dd0df9116e1f5850508b634d242ccdaf0445148e36687770a45215e5828049049d215621489fe8df700ec37d48539a7e1fa2428c9fb178627da427c42913fd212e25a8d36909339943f84845833617ca420cd951081210e24883ea8a1b012c024850c9083393c6d582171c711e0e3728782898339a42ce87e70e4e3a442d88ea5098120fe1f58d6a8b5b)))) (q (q (ReplayFast.packedGroup 6 0xb3c0a9806b0211022e57c8f49160e01d45808afb12522bf4094888b11122c0c5688419110608f401d8b0510ea2c245df888d15fe1b64045805b01220d9c0c7816f07e61e140c984ff014212541f0891712fa07443898af701461ef4287830f02260564584830f1e920fcc0a3838d03fe07e40c2835d058e033a0acc15902e60b1410d831710be07e404b817681432c0c57f8bbf15a23d2457e8b07110608f457d888d10ea2c2403a8b0100762c14444808b1252024430481f1061e02820f8c97d15ed057e58581d515a23d2435785e70ba6057a0c9c497020505be36c8ad11e9208f457e8a8309fe125c081c3410c11024602d805d0db23d240948ad1047a2c2440e859f0bce06c457b804b118a028c54184ff092e219c053809081472c2457b830f1e920fcc3c280a102a60b1407d831703f20b3a045cb0315fe1b647a48b0700ea2c0457d892915fa04a44448ad10832220c11e887516122efc446816f02f2022c5818aff0db22b443bb891681172bdc18780a3122e040c2a085d303e211c40458185010e064c06741f19e922bf411e8b090bb613fc24b8867014e02420c9c2c70711040e36c8ad1031e3d2411e8af70bb62c24187812908321e140508609092e13fc389850f0d0e217c04b817703f2081c033818481231334304408b95fa3d24094810302de022c15e896f0121057e02e8332819f0fcc584830f010e0e24160817f039e033a0abc1ff062d055675782cb0c45024604881be814712541928300811b2be4281859f085500ee43a888d11062efc57c803b011a2bdc5818ad101461b6457f40a39606256448b408d92a62bfc5418b030db23d2456880a3092e13fa01dcb0310ea2c241008f4907e22be444182330616222c5df888d15a200ec57c8ad115fe1b643bb891680772bdc57f86d90142028c1f2891715f6074402485550fb2161c36081570df600ec4b7818506ba1e14046845881472c24100830b15fe1b641f88233059a02ac2d7881103a22bf457d84f90bb201242aa815509fa1e144b740a19e920f841a28343128101d603a8af916062b4437280ab0b0901d6581807515a20744050891715f102863728b0280eb01d457b8b0303e21e8c57c40759e922bec03a8197110621d45848bbf111a0c3c1ea82fd01423d2411e8b0681430be41e18495091e0f841ed815f1e920fcc57f8b09061e0d3402186a906ee0dcc15b80a10146064c2f4434d86be2c2418782c51e920fcc04f834d00d2021c584830f01a2148c57c435f8712021c1ac8b0a82bf2c0c372815f15f10aae15482ab07290d765848389010a021c0bb818503161ba40ea8784869b061403d8158858b0ddc07e8373056e019c34040d78dfa216c06b8358848b1e442de835882bf0e9c1d5811303661b24581415d82ba057c28441f18f062c0a03ac07515ee2c0c3728ad10e021e8c57c40759616189c58186e511122b444418875177e223403a891715f107861af8339048a07c2067c48f03c101d658180750eee2bfa03ac1d116122c0c56886e510ca0f541e98f49061e0bf457e834d00ea02140438aff15f62be443f818f12d61714314877f07c213fc23f847107f624043d6407583a23d2457e8415005a032c067804b01fe14e458186e515a22c2457c85670f4621fc4b5850f022618cc1c48075058a0d7203acaf90a7201a41ae818507ea01d42fc861901de145c02e8170869b074457e834c87ab3d241f283e70c510d365848b0315a21b9443283d31e920c3c57d81290d52192c0a98179007a2be443f818f12d61e1404b81770b8a0d340f881850b7a021c03482b8812f2c2418780850412034415c8069012d0f4e7a483d507a618a2313cb07111a220c5818ad111121b944548af710ca3d2443a8b09061e0bf43d08225177e08f4313877f15f222ec43f86b10c7a200c27f87390e1e2bfa104cb09061e021415a41f183e208222f3c81d0bcd0e3e0fc838e872321c41c8490d921a2c0a4becb030eee1b5c48b496392c62c2a4bcc197074500ae0b9802b02d525de26a8ba3044925d63438973968e05b24b8ca0d15f60124582496f80ce1bec15e496d841a07b222cc35508b1259e48c8b0292cb2c2c2e7896384161e1a4b0cea70b4e1c9c2d885b9043a15d42b88f411e5e1bc439a895f8d463af2475ca0d13f11346581858b09a1238e47188eb16311bb6585847b0dd90c361868aa908a525165858945030916a60c281fd06690f162d483c492bb14fc418494f9d720ee227ac4f515fd1ef609487bc820705e40818172928f0214068409d80ce02722e1c6d90306170c31286408a4f2c043d1852692532bf4094841902f9218e4a38b0c90c30c7c4a741df90c621840ef46cf8d9e200a414cd690d4a36141e047bd87e6176218ac9290629019646580651211039657d8af7160a01240cc80e48a7f193c2bc8d2b10a635ac29f87bd15fd0d3e1a7834d0c0519164148afa863b15c418e45e596021e8c32245bf92520c3c2f241758c4a05d2272c0bf09ca16fa10bc545042d22c66bb86b88c9722c457d431d8aee192c2ba8919044d0c6618c831c92b71b34112419183222bea4acc77715fd254637284fa8d7b17a435e87ca87ef246c44183f682fb05f402c816e929f100c0f049319e4e3c6c7958f43126120ae793882b1615157629c855c929b1edc2bd818292971f1c1fc83e88c5b) (q (ReplayFast.packedGroup 6 0x210c57c8d0f0db609a458086f70c8e1f0c1ed87f50e0109a65838ca10356343c3b084cb10862bec1a38b0311021d7464682690922348411f870f1b4220c42f58787041a2c2a3aecaf90f4e24323a8c63d12651d3e6af88288e83193c2484723891a124c58b471f801e005c387471995ae0f820d9c48303650e5e14a8396868f0d1c0e984cb108632840d544c18e66165472983bd09810d1e1a384cb0ec232840d5434795f20d1c6878afb0db6193c57f888107b63234583823f0e3d1bde6bb8d5f1b421bda002c00510610d1e1a387188e3f1d7413447198e1e193c3b0470f8e1e2302381c8710e051c3e2ea85ea8e03323427446ff8d361bf618989408df7368442c44cb91de3684418436d96120f7418a836c85af0084011801d08d2145a066c0cd096e132a072cafb01ca049409382d68df3108405146bd819a066435e40a1961a2b4405046c996061e8c26c46a79b0636620f4c0791075078e57c87af03c501d637284fe80c71dbc0f4402b9602043c01586a71256018c03a46c18dae19720d9c11303661b2235fcad1161909f658087a30ace04ea13bcb07057e107c13b827c83f709fc0fd44d789ae2be22dfc5bf16191aa64718eae8c0b1f0c3fa45d794f62a6c2834187830e2c5a2e4c96b03aa0d9c302413788e211a41ae40db8bae04da064c0db010e0322236cb05063601242e442c7961211b416382b289bf137c3a341e98f3e07a21d2cb01021e0e92275caf90a72159c275469586961712343ce9909723a8475d8eb70e6a0ee4157882a8d0734dc69a8d8b1b1a133c3a784b48cff09542ab462b9abe153c327884284ab133c31541fb83f6095233cc4cd0ec235bc34a86a48cdb3a3432cc8871091123e57b8afb0032007402186bd0f210d0e24783428c931e8439146358676186c1c9463382221f4a318c1970f11117e14a845e8c5712ec1088b0100061f0c0c2462790ea1afc584407b80f61f2a311cb0315ae12922ffc6e50e3d17e6115892c8997066426585de8bd72bfc6af86f88bb31b6c36c83048b7f254c2df41a5952a1d0447889cf034914b6269800302a9041657f8a850a9a14b203ac075020a06122e2c3f90b8917362418aa906bd171611680568b7f2a0c1ae45af86f6055a2c6c1d51619161e119894a8b0b044c32e453b961a11a419d886286db147429d8089019504de580836d155204da2b4cb0b08f60cec083427d84fa06122aac3d515f514fe1dc853d91a63ae222ac6d915fd10be5868455085d145e19d8157830a0d640ab44ad8226043c25643ed8db21ddc1f6450587e60dea27ecafd082a1a0a0bccafb01fa05e4325423b833a067c11d44f9825219b2274c50515f5120e2418b0a89cb030c06088e115f113760c185030bfd13360e586bb1a1d07be57b804b03dd131618985be896713145844097812e2bda16cc70f05b1128e3d1895a842f085c57f40ad815a2c2224ac8710b1911fe29e853e88b714f44ae4459817a1392102c205160510ae4418678883302ac38c43f5952a18aa0a3c6d9028d05f60be8afc828704f40a143e792122bda1f2c92115f10f8648a8b0287b7237c58143d5845a248a18fc31f0f290f4e4658af6875b1964584439f88b62c0a1cac88516110e364568b0286ff227c581437789662c0a1afcb0d075a114a1aecb0d09fe2efc277434d8dfe2c021a2c977160508a6114896c8687073c430433396020e7c29842fd89ba2be211fc23f0c690b3648b8b02858b0d4432442c19232217215bc87709d1091643b84a282ab05547564041960a0c2c020422f803a00640c842078046007c0c841f196061b643bb8916825f2c2c19d83be8243048409787570ebe14b20f0c1990b95066e78988a4805b07443bb802c83271e34581416f92a623aa048cb05008e02420afc9530fb505662e68afa814325445864091850a177a045c19b09a501e63a88afa80eb05cc015807880772bec444808b007638bc5828075110621d45df888d0122348457f8d5f0141051e5688630814335dc65081ab0af21d846b48d7f0396002c6b785810d4a162457c8f49160e08f47238ec31d0a2c245818da115a21e9c36c8859104e1b74408837f08b61ccc57b8c8d12d6343c055876f1ca60c3c248877f05fa163c13480051eea13fc29c83bd0aa220c40508a7b0e16002474c8e390cfe3c4c2b78d8d1c9e1fb44248b0b1e4e155c7528e8d070e15642d38ea10ad21c9c75e856b0b621cd475c894282133cf47ba87f681472c2c1d58b45074d024658180910146022c3d38af881471dd436c8afe81232be4441888b10ea2c240458f4915ee22345df80911606028c568830f02521e9c42f83d3090e0d9c0c781091e9208f458341098efe0be427b84ff092a123c1f081d108e202840848af703f20e540678b0a8213240c3de8b0b028e04243d6414788e207445688af710be2c241878177059e010c04b85d8821300f40cc40cf81ae0912051c6d915fd02865418afe812322345328f4903aa02444f88b03045e02843588af881433d244f888c51616254c1aa8f4907e60dec0ea818b13e62bdc18781290bd6240c02580cb033202140f081848123140c57c408b80762c1403a8b0110ea2c24445888d1e922bf4583823d08322c0c5688afb0252022c1aa89f303aa2994585818b021e1d2c1f9815f15ee0c3c57c86b10ba623143c785eb0096) (ReplayFast.packedGroup 6 0x1fb63db874685db0bb4761438d871a2bf23f4c5591ac220a23edc22b100d1a7e71c869e8fa711a43ee444d95fe1b6422647cb96061b641ed47c39c76122a3decb0b07462dbc1d347b9892e25020fdc1fb16091dce3d187728f5b15242d6871b109514be294834d088e14ba3cfcf3713a63ce23c4c3f90f1110962128b05097a2c1a047c08f160d1e560b685988c43029c31043f18c020fc228fc2d91a1d09d6245851f0dde3a3413a46398de2055431c47119a421c4213acf2712c106fe377816d9c8e393a017c1bf16be09d2013c02f004e05b23c0cb0b067e0eca129cb0504fe094a213ce2f0a3e122c74686ef084d095e0fe825685b30b6442987e90f021d022d4c3fb0b5105ae0b58afc8f23357c57f87ab0c9e12ec6bb85ac857708ac583409981320aec1d1478d809a24aa3c1cb09040211a4104476195f2328434b84b08ebf214c27681aa8a3b24d4487890a8a1316b4276854882cb2c2454a851c82c7058c0b285088e9b21643bf47338aa21a9238cc7410b591a063e280770d011c5e6bf891280a3015402841ab8356214c3f4878111ad1c462b18d2b0fd2343c46b41dd83ba2c22313c4b31a1d07763f58a950f7207722bfc57f0c4d18a62a785510b02156431447078a9e15442c086a50c510e961d28b0a8443158c11046ef9cd61fb235cce6b1129166673585988d6739a444a43478e9a0d1a354c74d1ca91a8639983468d3f1ccc72a42239b2e088a327cd97106113362668d6c8af313346b7400b899a002a0e5c1cb1ad915460e58d6e8a9f072c00544e989d2153a2a4c4e90aa112ce2748d6a85b3193c2a4422d8c9e15e20d5c1ab0a91048618784b2808b08b4022409381262c02015c02b15f9047e08f812082631c3416c4015802a04c2020c041160919263548b0c89bb1924581447f8a82137210bc47f042d0f061e08b0286e30dc458446798e322c0a339ca910ddd057e0af8b0c81ef049407b44f389e62c320a1c1431601191e05e86a08a8b2c3445b86a8853724ec14d890a89eb23643f783d887832b543278af90b4613343b085451b4219e431441e59b4213345808d7509ea193c0f28761078117fe56886b10bfd057e568815e8c63368468786bb0396002c6af8d6d0b02079442c88290c9e1d82313c5810c4d18a642c81e48c4f1d7c0f243c187822162302cacf103227e22b1c1ab0af115665808d7509761a9a129c1fd04a515160058d6f0b0114f61b38698878335bc6c183c08a63085417d45219606146e3d1890c89eb35d4580800b0b06160425d8d611ad9129e0108023003a120c4a2446796160ce41d944518526180a1ebc7a107ad113e0e882cc81ef042c07b444d95fe153427a44458a8a11120cdcf130b421c9c38b819a888f2bf410d811312e90fa61f987c707d1111647e88b088870bfc22382fa87e3111422682f8879308cc18143c58e0e14c21cdc3c50735033606680fd02b10e2e57c85410ce50dc654a87fc83d7155c35c86470c090686742856d0a7904c657b8603128d046657c85030f4e135a06dc3710a3502de4468b0c816b1fc47238558802f2be45818ad1002e02dc05a86db0d562bf406d8af707162bfa06dc0170b3602dc057878d0892114412084ab0a72158c44580db08a21124227819d15fe091458484910f1d005e3c6844908a2110c22786db048204645818ad1002e07ac58481311606112422886db15f21e5457b831305f22504432819d160104c65828817103a1edc0ea818f15f2132416687910f2a14e457b887512820c6409885d515fe2bec54286c70ede1de411f8afd0c3a12bc51483c906c617dc0d0413196021e8c098863104f107ae00b8b0315a21e3422484510db609040f58b0315a2112422882410f6e063c57c84910f2a2bda0f5cb0503d601543c28af90f461e545808af7033a1bfa00bc241002e11440fc869f1615005e5818119002e0044568878d0892113c36d824116120fc45818ad10db61fe4290877715fd0fc657b887515f20b341f88ad108a2110c22786db04822ecc40e87b703aa13242108b0b041a1a7c1d082030226143c57f8b0915a22a14363876f0ef21c44253851d0f062bf21f8cb05060621941f88b0115fa1e3a208cb010f5e18f413c411995f21e7c57e89f313da2c0c568878d0892114436d8241059a1e443ca83f10f4e121c29c8af70e0218a430a8b090626189c57f8a85160a1b1c3b78779102e2a6c551861d0792044408c850108ce1acc208479f8892113c120860915f51e560f88afe8f23112422884ab15ee07c457f478d95f6207c4108907089e1b6c3c68af90a6e2bf411f8623160217543c7cb0b041a1e1a3c6caff120e0f8457b462396061c7431147898466125c1f443f18db602ac3f943358db60f6c57f404584020fc419c8077066a0afc022478581560892350c0c50d410276210841510a101062028b0904021ea4185804105a60272278cb0d10ea13c23c1c4af13fd05ae4b9816a8eff391c58383470b2a203c39947478e8e2c123bacaa912091d7e41488588ebb1ddc4358afa89f7120c21e84fa86fb0df41c2824e8e030c6430a46a98baa0c122f5cb0106661e9449f458f831e1eda03cc0790aa1022e045815481272bf458583bf065e024c01544cb8d523ab21d9cb0b04160ecc0514491861e25021a3c58f1c8e394a134caff194206ac3b084cb1102))) (q (ReplayFast.packedGroup 6 0xee47568eaf0342076c473808b1015056e5808af900ba031c186856700aa2c1471787a3045a153c6ba84bb0b062c2c583841f1c8e3b0c0c086db048a12e42f58f7702b6368421583810ede1de4687826905b238e407486a91c9e1a843ca8e990b3a357c3c28acd028621243598ea51d761cd4157810309763d240e083b91d6e3a84747880b0aae16b43a08d230d22140c3f0815282b7031c116826902b603a416c8d0e82b72c1c0818d0f1abe0c3425c8af7160e219c74180551c5e061c646822d0a9e35d458084bb0b060b642a8874f0b121a841de85a11e9238e457c8ca10bd63ddc7238ec31b423a641f5813d0c9a0a1c144808a82a710a421c4143960239742b781df063503a62a8874f0df5022e2ab88450a9101ce3f7818900d7050c1fa405596022be43d18b0b160e0c3406386db045a2bdc02e8631009208ac045805d061a2c2c583841f082a3d241158af7009218c45808af90f4608fc7238181018e08b412284b90bd63ddc03980550c0210ac0e88d0f05b215443a786fb04963a0c14a831f03ea1d54248829111860c94035815302b60ffc0bd407389722a54580856715ee328474c822b097a0c4c76186db191a08b443383030fb61854741818f00e601b429c82a3087e36846af86f50742072c0cb85590ece234442c88d9108a0884429871f027a38c44a680e90d921ecc0e886430a55022e5848e85052a219c18f81f50eaa12446af80ab00aa36843c2842b118614e4192806b03962b440e8867302a6056c2ac8f7707fe022c42c824a82f705ec454424b96162c1c74c84bd1c8e09a420a8f490f463b0c09e8e3108ee0154583822b00920a7c1af82df118601ac13d824b02a511de114876a88c72b1c56681de88133cdc79c87210d26274c2f7431f88120c7a1f5ce99037e3a3475288070f9d0d7e15082f30d36176a186cb0b018e2bdc1af8b01033e0c34583435f818e2b5c57c86db094903260648af686372a7c297430d847e05c62e7878f0ba9031e57d8b0b15ee2c1c063830d160103e618982f31159031e18d87731616031c5828b07045612e474c8af7047e12f472384151e92060457c8ca11d8618c47188c8d045a12ec36687a30bd63ddc4488013024a0d4c07c8d5f03960fac20f829505220d7c217852708ee118c0b843eb9d06343c16c8d6907d6259441480e11b4213a442c87ab02790fae16c8d69045a072c6ba85590f360fac2d689130f4922465858b07045608fc18982f3045225023d2c89102791e6e6468af711ae09b469188e90fe91dce57d877315f11e262598d0e8ee72c2c2d18ad700ba2c1c20f87730b462b5c25147739602043c408816b04360d12339c77315f1149610387f4898332343a08af70b5a07aa18dcafb15ee031c5848b07049b2c14024831b040211b45ae824c882b10541a58788818f031c5854447898235fa215c6cd08310e162728424818f2bdc0638afb16022c1c186c0f7067611ec20f823f093a0dd41df40c795ee031c57d80f705e608fc58340c795f619cc19d842b0bd60c146af842f070a0c3474c87cd01ee2c1c0c0822d039615642a784bb1aea160c2f58e831eee12e43668af700ba107c1628103047e180c0bb8f49031a1e6c76186150e020c4c7178589018e187c3f0872b1a46111c695861110a610946d08d6910b22394723813d9c7216541de87bb0ffa16747528524818f0c4c3f58a95141a1edc3a380c705ba131409e83f48f370e4457c467388562bdc58385eb15f610bc1c288b7058a255c07b823f0c0605dc30a8701031a0c4c21487b7018e1d1a2f5cad112a61b2a215c33b0d9a2bdc58482950f9a0c3c568842b10ca1854583413d827a27444e5873d0fd62a5436681430f361e9423c83dd0ce617aa2a1c54310ee1a7245bc39115f1149e2b38305061a149a3c4c1290f1122d6170855f05c522ce02e84210d2205aa458cad7092922b615d89408d1322dc3da417180ba044c344817090bb0fac3c84673958e19ca3fcc0b51d191d7e695875e8b7f2b442df46818db61b643e646538db22c32276cd770ff1130625984ed107d0c2e11f88b68447158c399822303022bea15ec7330e0e216426042b58daa15ca12cc6db09b1088e41f8222820708f424b810280ef2c24234840504020c2c15e885d045601dc15f8681008e096211ac469052a080418582b5046a08c43d48652915311cc231845c914b08f410f489f9d0a235244ac8490d711fc658488750fe1222e3018866910b38bc3dd429b9236206414d4881961a11a445a487f941a10a44fc486b80ce16ba1c4c0690711218648e89448d1f1a3c3d18af88d1f1a3c5838b010436017457d885b1615088e6bb8d7f0692088a215ca8308552176100846900cd0b26584831b010a0ad2161c8f50ff9061e71c81be81173ab4757808b05920b0c0c347f9907e1fe2076c83f07d503ae07680ea90b7043c20f816a837f1aa40df43499abe16b2172c3490f5103ae07582e4857b2c24100846905790ad6584820108d20ad21f1c35507c627da421c421082627da41dc40707e627e2418cd0f05b120ae43a8a76900f3a6425c8ea11d763adc459466d9d76257c165866c8ffb235433586ee8ff335fc3c8447388ee11cc58b47f7840209623b1c76310f518ae58185a31021074e6d08afd15f606040e9883f0c561e423f8c939161105e657d83f302f1) (q (ReplayFast.packedGroup 6 0x2bec583804901ca2be408f82d1039e168c1a287a304360c3401582451616043c189881f10421d2436b818f089e0142029c85104c60d544b18053077d098e585841f10a227e420384b704a2014c13183a285a32bec0b885970ff6180a14dcb0b083e0cec19741cf8056026457d8b0706260124115811f01ca05c457c814b16ce0bfc585841f048a07ec0e78b0b083e0a6c12f85de85372c2c19d832e84cf2c2c2a086dd068a086c42d82670bbd07ee585817106aa25544ab87870a821b7413783450436216a0e7ca0d025e20344fc414b82e22bec189830b0c2903965808af9023e03942d187a3068903965808af90f46047c07280ab0689039604c8171160e3a6411583131b4208b45808af90a9215442ac88590056047c1438ec30f4617ac7bb86cd15f6012425e8631047e12e45858f49089e190c723877f039e38c43dd88ff0b3a039474188d51d4a13f433488e51abe35a2072c44f0092129c07281fb029617a20e7c24508522a540b887eb039e0124506840d13f20d1440e85410dae063c16841cf90fe20bc303411f960e2c2c57d823f02e20f0c5688ad7023e165c14d8544823f2c1c1e18ad700aa08ac0b88af915f608fc58087a3023e029c055842b042a0744255829f05e6230c3ec411f960e0f0c580805515ae08ac0b88af90f461b340158acd158e0c4c57d823f152a2c2c30a85f906120c0c17d853110f2063c08583530a721d5c2a0811f05fa112c27a85f303120f9c06885f70bea07340e780890ed2068c2398b17076206da097c7eb141a2a5458583f5025d0d262d08f7716160fac1cb8e8285370d441a980f8849f0ef42d0408b839a0f9a015cafb1612022c583802b15f22b5c127829b049900ae0b88b09052a2c1c57d823f00561b345808b0b0db21022015cb0b160e2bec11f817116120a54015895306922be404585a315ae128a1a4c409160100ae0458af90b462c2c583841f15f608fc04c8ad702e22c2414a830f00562be404585a315ae128a015cb010b2e0c34015823f061e04942278603059e129c4b887248057174c015417d830238ec1a48556811705f44a9817116120a545858afb160e08fc204808b02fa255c4aa8b0115f2150425140cf819e06da045c08b160d05f657d8171160e1234580859702fa1fec301417d95f62c1c584824d01322be4583808b02fa23ac264840d103a1a2c36086dc82fb05c457d8b07091a2c040458af91612219c2a58b0b083e05f4224459796160d443c7454b813228340b88afb16120c3c092840d13f214ac40e80850dae0b340168448891b2c1c04586cd10ca2c1c5848afb049a02640b88b09160e219c366808b15f22bec506851b092612342b387a3047e0a5418789f9081a090440a818f0c4a143c08985970a9605dc02185b70029154e74685531092030c42245b796120a5458584690676035c04b81b702461d0c171459796160d440fc85f08a970c3c206844f102a063c16744a780920494168c44f05a11126585847b083e08fc14a87fb0ad2102419d852b128a112404042c9880a1fda12ecb0b083e0cec1ac84a7095a1ef2045cb0b083e2bec761809902e22c2414a830f1e920f0c5638ad1159a0b2430a8f77160235d46d0842b09761b341168af919421dbc3bb87531c8e159c74c8d0f0a9201542898551045615645828e2f10b2357c6b488e50116050e72d825d0285152668782d88a5f1dbc3bc84ca85fb2be42b382fc85930a545688ad710ce2c2c05486010f1e1922118c5410ed90786584829504620b2437f414b8296078204ccafb01322c1a295c23f0a110dc646e854b072a0dc443c87008a4f2c3455484f08a270c3c14a877d060202ac10a44a5822e18bc0b0405395f224ec45984a5117201f40dd405196022c2c23d885b00b6142402980510f1a032a284cb0b0b9e1e3c0bb44fd96123a0c7468686894b2be42d183e48133040c0b84093960235d425d871680572c0423d810f0baa24ac049802b0b9e013404c44958d122c3223bc05910b6086c1a2443f80b6216a1afc245049e125214dc58b06be0a6a204cb0d0526175429d43ff961a0a543e9435f95ae165c3bb85e70d1e135209fca85027d0ab6156835e87eb0edc4bd417f8252075c0bf84fc8777002c2c08d5f09990ee6390879f03ce1022146c6f11e4e3cbc2db8eb707721ad449883bb054e0a34411435f87721ad218fc6cd0f46174218dc8e5030d0c3656b862a85bf1f8436e829192aa1032144c26d0a1105b60b686b8850f02c40598814813b2c2c19d809d04f70dd41df424f8daa19e2125c5410d9107de1188049080a07dc12741b18a8206c2110cad112d625a444c41f59afe12cc292883e83b71dbc49740cd95f62bdc582831300920aec06640638db2018a0e0cd8d0c8e362a0d0c0230042023a05dc0bb017a1092061c0c3018a10920bdc0190036023a02ac05502e32c3436c85be82b72c0443a8aa90c5903c60788512818f38bc43d848b0d71015657d80c715ee2c2c583823f00aa067c0b8405580ba031c1868b0b160e107c7238ec30db608b457b8b011aea12ec57c87a300aa2c14717856702b62c244338da1085632843b787791d32343c13482d901d21e145668ad102863ddc6af808b02063d22045ce851c7206fc3548c8d045a153c2c183810d421e5475285a71c9e2124746895f0e6a0abc57b81c1027a) (ReplayFast.packedGroup 6 0x391c02a8d23113a01ac5808523191a159c3d186cd16122c2c149833b15f608fc0d48da108d20c3c13488e501ee115c3c48177059e06cc65980430b6d01ae0c38e3912c2393c746884911f2007c585833b0176030c04786171291015635d85510ab221643dd86290d420ef46ba8b011e4e235c41f88e5030e38e44b082751c9e154a029c1f90ba90146172869a80832b441e1802b161211a414a8b0b067610bc57d804107862c245688b0b06760ffc580868100a21ddc20c8867160d01065828041080a08d2028c02b07862c2c5688b09072e0a54234842f15f6014471782d706760ffc58084bb1aea120c3408f771d0a3b0c646822d0a9e160c57c87a30ace09f41718743024603842968b0702063d246d08d5f19420e04687854904d209b414480e9068e05f42ab83bd0d52109a028c33b161211a414a8405040201443e282e5073207b437e4051961211a41008249104a0782015cafb02e22c2c01580510eee014c035849916ce2be4122858b104e0d7c0398241160e107c1688055160a0c4c17f84d51616107c087821b02d609bc14d407382e22bec0298051005601ac24c8af906be2d9c585810f08f62c1c20f82d101662bec583809902e2014c57c806b09320b44028802b06be09145b381dd061e01ca059cb050626012411582ff016621cc2bd833b0d8902ce12280b30162099a035c05100562be4064817100562be4122806b00a62c2c57d8b07083e0154582823f0b2e1fec07c40c995ae0d7a035c05100562be42c5806b15ae24ec381406b960e014c0358b0505a2052a059c1150305027656881f080d7014c028802b02e207745838af907220b44433405380a22c0428d8af880a300ac5858afb013205c4583823f083e01445828a0d00a6165c2ea8af9048a0154035849916ce27e42888355013a218a035c09902e200ac5858b07083e0144582805315f2091402a806b15a21442039ca0d161605c443f89f90166167c1aa81fb05fe0d143c3821b04d6216c05886dc80d705c45858b0700a62bec11f85970baa11ec24a4055903a1edc2148625025d014e0158051160a1fac04c8a0d1c5e2c2c583822d09722a5457d818102e23d2458086cd0bd63ddc57c824507221e8c7618073061e3a0c029849905be0a1c6d081e51a1e152469184290e821544035883f0ab2024c47286a11c72061c1de85a113f21edc72386250a1e393c19d897b076e1f4474c86111d4a109442484fc80a701cc59b8b0115f2159c0288b0500560e4412280c90d9a1fac5068b0b160e107c57d823f152a05c402a80e5103a1edc214818f0c4a143c179897b0226014c17b83b70a7220e43de40e5960a0e4459b830f06e20c6458085670f46091436687eb141a2a540b887470c1614540728bb710e61f0421b8539042a138c08d811d02ea187c23a897a81cb2c042b387a30fd62834262827d0fd6283425f84c5117a22fc30f84e3129901ce5808af90ace1e8c0288b0500560e4412280c90d9a1fac5068b0b160e107c54a817100e612645b38287085203943db86250a1e1e1419d897b02260bfc1db85390f7a1f4441c40e5813205c40398b0100a22c1457c802b048a0392039cb0115f21e8c0288b0500560e4412280c915f62c1c11f817100aa144c03980c9013205c45838051160a00ac57c83911d322c043d180550a263a0c76185eb1eee08b42a784bb1aea160c3668e2f09723d240558da108560f9410a83810ede1de4723893d0956152443c8551072a15646af88591ad2239409e810b084901ce17c81171602159c3d18b05072209143668a0d02e20bec17c83710a6214e443c82f30b3e0bf40c7881308521294039894c822f163c179410b8ade2a7c13e40c9960e08e4120809900562c042f58f77045a153c25d8d750b061b340288b05141a38bc585841f09722bec0b88f4915f209141c887a30ace3b0c07280550216029c59b80ab1b4210ac43282e709ae230c1c081d10ede1de45668e471d32357c2a481cb1ad220a404988e50d421eec71c87951c9e045c0a1813d10923a0c0b6834909060b8c30881df115e12e458580c911262284443884902da0d2424182e3119a1d0c09189030cc6065c12e411796022c143f58a0d0a2a077c19980530a51042e04c817100a22c14580824115f200ac12280e50fd6283457d8b07047e2c2c0858b0504822c043f58a0d152a0c6418782db05aa182c28a81170e7a185c26282ef02ce21cc21b87090e1a25ec4ab84630461045e58085670f461b340b8833300a614a2085c11f009614344928241160a28340b085670f460e4412286cd1616107c0b880550c2a21e415082f30b9e063c08581b1032e05741d082e30c2e077c08b893d05f906c62bd81b11299047e5808af901320144582802b048a090408f809900a22c140158af907220914120822d0a9e2c0425d8d750b061b343f58e2f160e2bec11f8a9502e20f0c433861506e221e41798e99031e357c0e585590b12368442c81cf12aa10a4125854109b60744321829d06d9073e7418b0507223b0c58087a30bd63ddc3668e2f097201ac2128da11abe3d24723813d11ca35a42a4411f850e21fa072c499050e21fa029c33b0fa20dd433b405196162c1c0728afb013205c4024822b15f2047c16881cf061a168c23b802b072208fc2cb85d5021e11ec189841f068a086c42d805302e2))))) (q (q (q (ReplayFast.packedGroup 6 0x61c34c84fb1c9e3a946bb840f036e19b415283b10e6a21ec0bf8e8d014a3a8414640979c8e2c2400a8b0d15a21b64015813706ba3234116854f15f201fc2a885811b42024c7178381160e2bec126830f1d0a08fc0c08b0b083e010408783871eea3b0c7898f49019e2dac19f85e100e21144169818d0406025c30a801f1abe0b3441484c90e26216435083bd01a6121c345850f0c820d9c3db849f09f625e2069c7bb1abe343c6d08f271a461d0465081d31c72061c13a8e4f12c2111474684e50cb1033e7a48e47161200545868ad10db200ac09b835d012638bc5838af915f609341878e8500fe368464680411d322c2c0878f271eea3b0c05987a71022121c0c9844f059a217c2cd8713019e132440b868b0c81033e58686d915a20d743898f4914f629fc584802b026e0934742822d083e0e1c7ba8f130dbe20ec4fb85af0d1628cc29785bd010e143c320856f00d214f41b382b3057a13ec10186c5093d031e43d81b881672c2c20f83b3045a153c2a885811b420e0457d824d0302343c74c83871e26348c3a08ca1107e0f2c42c86a10f760ef404c815502ae03842ce819508b61c9c71c81870cde393c75286f10cda1cd204ccb0b15f632846878d230e8206046d083871e26048c083837b1abe074c0e2848107fa100c71c80e3088a09d2049cb09061e3a145838af9002a2c3457d823f030232341168ad100fe15446878da1008200ac74c8b0b070e1b647ba8ec31e2618c41158049080a08041648d5f194201c413f8281050635a4414837b030a038442c8155010e0b1c13684e90f220d1c1de859d0e4e024c35888111a46111471d81bf1d4a3aec39a86f10cde3d240ec834302fd024e1008405161a0d7409b87a9094101ce56886b11022074a038cb0906aa178409b829704110136586887516162c3456884f11146120c02a4041802a2c0457c8b0d15521b642b387a30a5201045868ad100761a643a2870b0bfd010600a8b010c263a146d0822d15f22c342a485510ab221643148aa90db2159c3d185291abe35a44728347077a2b442f2874300562c2c57d81230fea06046878b07070e3c9c25d8d751eea3b0c7898e4705862584746864d0aae32842d6828911ae32344138d22802b0054585810f067611ec2078af900822c1c0db859712c60ec457d81a90ff60c2c11f852b0c06175404080550b960164021804d08f60cec3668073060a115c24c836b06e605440e882cc809b024c24c849301ae01c4145872303ae073442d81b5104e0132049c5d515f61fec23d833b0a8a176424e8ad106d60dcc2278150809b0134069408b9616043c0db83b1083e103c140828503ae0e9203fcd0f05b101ae384870b086d018656380518ef22844285401595f22c043d186cd01160b04580808b045a368457c88310c5201ac71785510ab22164350804100e63ddc24b8f491d3200ac58583871e4e12e47618f1300c200540158b0b0676010425c8f27070e01ac74c8af91602022c24b8f4900e636841168499106215442ac88590c5238bc3508b07123a2bec7bb8d0f030212ec6ba8ec31e2611a416b845701c209a46af8e390d521e542ce87270b620c747a08f2f0de21cd475d8ea5018e155c650805080c33a0c1de859d0e4e16c418e8f411e5e1bc439a8ebb1d4a061c4728d5f1ad10056580808b045a36843668af9093220c4314806b1c5e15442ac88590d4201040398f770a46125c7a482871d3200ac58583871e4e2bec2b387a309723b0c789848303660b8c21d827d0e8603dc0918b07083e08fc049849316ce2c2c19d81a9061e0a4c16b8177002a021403f806101ae06141d38003005a065c17782b505ba2332049ce83077a167439385b1063a3d0479786f10e6a3aec752818711ca357c6b4408b9d3201ac717802b16160cec57d818115f22c043d186cd008212e47618da10a3608b46508d0f0a921544314855910b21a840398f770116343c6508e991c5e2c2c0c08b010ace1e8c36684bb1aea12e476182e3160e1d0c08181231abe3d243cd8d690b5a23942ab8e3910f6122c354859902da066a045c3971d060ef45838103123a3d243cd819b107e0c6a039cad104421b2a035c63116162bec58086cd00822be412284b900563a645838ca10ac6343c0d58d5f0aa220a46b4809300e612645b384930a460a1c1148da10e5223947bb834700d6029c055860311860c7c3ec406b961608ac20a8f49080a0c4c1c3833b1e4e06a47618f1305fe0c8c03587c51d060ef42ce87270b620c747a08f2f0de21cd475d8ea51c8e0b0a039c23f045610140248313035201cc11f84050092029c20c81d102b203ec17982290dfd01ce2fc861506060c2409280fb01ee1914219863480d7035c045861a80ab2c2c20f886080a30a242d68c8d11ae0ddc6914041805601045848295160a1e0c57d8b05040211a4236840500a101065838b0900822be457d823f052a0c3c585833b05260154204847b0ff6175436c845f0a5611442248085005a0b3202ac04115f22c245838b010a46159c3d186cd16160cec57d81a9061e2194227886709260154554843d095a033a02ac02b1612010457c8b0715f62c0436687a30ace148c4328ca110ce124c2278e851a1e1aec6d085490c520a54585833b00ee38bc2a8855910b21a841de8c8d05ae0e1c79381031e9206047618f131eee) (q (ReplayFast.packedGroup 6 0x162c58084d904362c2c57e809700b60a4c2ea41bf95ee2bfc586809d15f106e60c08718836b0a4c1f4417395fe2bdc57c8173161a2c0c56886d90eee0b320d8c7ed160905f60be880a834f23540c381a101861bcc276417995ee2c240bc854d124e0caa0b9c1a703622c0c0b98ad1052a14ec58541b19616069c581817315a212645828b0902fe2bfa0d3cb0315ee2bfc3bb8b010d9a069c5818af70b162be20d3c4d90f462be20b1c6830aad05760b1815d07bd01f642e86831a1e01f20d1c0bb09a5066e580855f0e7e0d320bccb09124e1fc20b9cb0315fe05cc57b87770db20b3457c417395fe2c140b98af702f22c0c0de8777124e1534585847b0676115c238846903362c1457b8aff02e62c0c0de887312fa2be20cdc4230fbe1b5c33e845915f105fe23d833b014a0b840de8af70eee249c2a6831108461f7c36b867d08b22be20bec1a10de505e65808aff15ee148c57c417395fe05cc57c809d15ed05d61488a0d0eee05d42c985e7103a214434684d482eb1ddc36b87ff09ee08142c889570e561a14427417396122bdc14a8aff161614ec580852115f105b62b6853e823b1a8c08e4169960a249c4aa895703061edc26f4167847a015a0b0c7751601056638d80728033006400d8276825f04bc5804157839604520a1c33b1615011e142804682830c8c17d412f8dce1042084cc8b02122bda023c0470591049e645876115ed049665084448247068406186f282132be4650869700f1038e7a080e282073c6c09240f3870e2c2a078c5790d49038e08f810881a32c34554836709e500265518008819f03e410e40cd81ae0ea2045cf49025d01f603987aa80e3079c0c440699e9215c2029c49b00a5018e30c862f01e203cc436405581c6068c2fd405381d2050a015cb0b021e11ec1df86f500f90056015801515f20e445828afb0092014c18988711616228c02a86db0db21b3458681a908f60aec2ef808b160d015602a802b002a032457c40558056005457c8391160a2bec0fb8049080a2b5c227815901f6180c0664053802a2be42d18ad709462c02026c4050b5100ae57d8b09002a2c2c57c85a300560d5419c833b16d60cfc19e8b0d15ae220c36c84ef09e6058453f8483021e2c1c20f824d074620641fb851d04160c3c11f805500d206142e5807101fa0d8432583e300c618140b483628057014c57d801516162c1c584802b049a0fcc57c85a315ae048c44186d907ee0c3c08188a50a6e058417582f5019e0344026412395f6014c58381031619014e0158b0915f62c1c1268af900a6049c58582930db200541fb8ad700d2050474c8d0f0d76323416c855111063d241c38f2703023a147898da101260f046918741194220fc1e58859009a0b2c38d845b068e0ef42ce8d5f088a38ec0df863b04c216c4085821d01f215c47a087c911ee3a843b18e8c80ab2c2422882d301a10136585841f0766043c0c285cb00aa048c24181a70bba01340b94141847e2c2c149841f052a15a423d87fb0baa251429584510101049e00a8ad715f2055c5804053960e049c5808b0d161611ec2b48afb1612005456b841f15f2168c04980cf128a0c3c11f829500a5049e57c80150b462b5c25140d181a22c22026c1270b5e0d6459e8141071e01320b0c6d916022aa43d185670d321d14294896912d61c2c1184157802a168c25140d1810e0e24068414b866618441da87d080cf039410e405396122c34234853b00a6019a0a1c0e5044d04f675080bb106d04be07b8f41044e15c40724129851e16ca092c28f1e61047e37885b2823b3a9c75e411b9d4a169208bcea51d7904562a785808017002c2c0410b9eea16e207ccf750ae903de7bb85b881d33ddc2bb40e59eee15d2069c86b1611033e23b8afc818f004c310409d813a2c0a059c6cd03b502961cb8b0c8133150c584409790b62bf2049c30d160501ce01d84e880830b0c583403b85b212ca00acaf9008200545868ad116162c1c01d8073161a2b4436c88750e6e091445386b1090e11dc57d4073961201cc2c5814708ee2bea039cb0700762c2c57c8015161a2b4436c829300d32bec11f8043009a113c481404d861e049422782ce80772be400a8b0d00762b440f8403b991a08b40158b071d322c2c1c38f2715f200545868ad11eea3b0c7898da100fe2bec6878551030200ec25c852710ea1cdc0268d770e0e1a94358871b099e21644088d230e8232847238073054a357c3bf88f51c7619342b0879502da3a3c2ce8ea51d421c9c75d8eb7055900ee646822d0a9e2be400a8b0d15a201fc2a8858115f606046878da1008200ac5838e991616107c1c38f271eea3b0c7898b091d0a024c717838100760d54358896b12d20ecc4088d230e82328441f8073079638e442c86a9037e1a8475283bd0b4e1c9c0348f49025205e40aa80e1102a3aec6bb8735054a031c35a406996160e1c78980990c7219ba01dc09316120c3c7428af9002a2c3457d8ad100fe32345838b0b00821b64761802b026e391c04b83f3047a07641a18339043e16bc0438ca100761e9c227885f0b7a035c03486eb05720a6427d403b9e262bec094817902aa3a64116854f0aa216046d08e2f0702343c585841f08ce038425983cb10b21a841de859d0e4e0ce45868ad1026e0fcc2d78195049a06040878f751a4602cc22d803b1c72) (ReplayFast.packedGroup 6 0x21f412b81c6812f03940c38765049101a619d82e080b70684061867e8033073c00c849715ee2be414480691616073c00c834b1602016c583855515fa0cd40e98afa80d32bec57f805b161600640e7841515fa2be43e58af680b3391c41e401995fe006457c81cf15ee032457d82891aee2bdc57c851f1602016458580971abe130c0e7833b00320cd423d845708e22bfc0348b090a9a12e4741805b160e08ac25e8e47070e3c4c11685510d4a3c9c1888e991606368441387a70b1605fc42c87070a8e38c43bf860d04fe07040e482f106320242064c499104d025e57b8af900321f2c57f4069866a0a543e5853a80b32bfc00c8b0b039e0a24580847b191608b457b8af90d2e328428f85510d4a0454793805b160e391c25e8069012e2c2474181dd097238c42c4859501923b0c57d8b030f4e162c3bb825906de151c6d088590f762354102805900b612f47418af703ba38c4116851f0aa20a243528da110b21eec46a8b0909723a6431d40598e6a03ac15785b101ee089c072824900b212c419d8d2108ae107c13d40eb80b62c1c1158b0b15ee3cdc79c86650d26083c4ea81c30aba0a1447d405980b220dc3338d5f00f9032657f8af90126006204bc06915fe006458581cf05122c0457b8af9052a2c0c3d3858b0eee096429d406995fe006457c8af7028e2c0a015c73502da1f243308f3d00d1009e41b8221023a099a00ccc8b045a2bdc57c86971942147c2a882890d4a045457e8d23024e006457f81e704e603240e780271b4235dc1468b01161600ac6af81090c9e0d1c5818b6709320e1c7898ec31e4e016c5838e47097a0a5c47a8e990a762c2474184b90082084c13b402b95ee027457c4027851235dc6918af715f21a5c00c8b0b0192009c6af810915fe00ac58484b91d06322c1168ca10a3e1544352811515fa049c0f38273070e3c4c761828d1e4e391c3bf8e990c1a1c9c2d880f7044e039412487c90e6a18ec0208da10c9d009e57f802b1612073c43a8b0b06760a245808afd021e11ec57c805b15ee2c1c20f822b020e2c0c2c58ad10eee1b6409f83ed052e1134082817911720e9409882bf004e0c642ef402b839e2c2c19d8289160211ec22f8b0300562c1a034c5b500d20a2a00ccaf705122c040e78b0315fe1ddc00c819d033e06e457d816b160d022e157808a80570a2458081cf15ee0a5a00cc02b04362bdc57c8b0315fe1ddc2c5836f0031019e44a88370442047403340198512322c6508af715f21a5c57e8d771a46049c1468da115f606043c8822d0a3e154435288591c8e23d402d8b07097a00ac10d8707068e0a3c5818aff0eee162c0648ec31e4e2c2c00c828916022c2c14781cf08f6029200ccb091d06077425c854d11aa093c7188667106e20d439a82af00b216d407b822701ca092479b8f390cca00644ea80eb03850166761881b10dd006602d8b0704562bdc349820f0aba0062015cb0b039e0a24580847b15fa043c45c81bb15f62c1c20f809700b20cec015429b9d0a20da147caff15ee027457c40c995fe2bdc1448b01039e2c0c0648297160d032657b81cf15f22bfc14d828916020324584828f0a762c2a14dc0c9052a2c2214bc777033a067c0dc816b15f50a3e57f8af7159e2c0c36c83e0851b147c223428b8452088c10e428995ee2bfc2908af8850f1adc1118661044e3cf411442838c2e062431b873884973cf412542219d320882140cd5f1051099e39385b104cd09fe3dd88d50c7609842d880f7044e039412487c90e6a23dc7618ea115ae20dc6d1884084d72354135408b8b6a022a137c23111aa18ec39a82af107a20dc75086b710de16d407b826f044d09de31d80678e4e1cd4033427590de16d407b821d04df0394079824884db2c0c15b88b1016202e431142178c7603dc39a82170439019e3e4811f01d20924033426b8b6218ec133c0f70e6a089c10bc7c904920392003c217088a38ec003417582ea2c0a09fcaff0db204fa063c00d018d098e38885630ebd09767a1838280d33d0c034424b9e86126a074cf4101d109267a08068847f3c6c79542359e3216ea118ce3b0d5108a67a484c681ef3d2407b410b9e92042a111cf490911046e47f811a8443166408d421f877a046a109c8ff0b39082e2cc859c840b23fc2d041fb8b32168201dc03b079507de41f83ca816b02d435c41f1816a3a3a0f6c8491d1d05f60be889a83c31584583407d83c201f20b9c7ad02e503260648b0283cf147c1114009927a0022017c02f160d02ce0598b0283cb07dc58241e18a3e189a0edc7c70d290766257853480a73c9c78d8f2b1e8611bc02941d790ea254c5408ad10da105963f1816483a71a543d88328839f2bfc5868af9013a2bda0e5c5d7161905f60be8212828308ac1838140838b140c0f141bd880a0dea091c1230549016e02d8b068373086c3bd825882eb246424b817482e72bf469181b880b7016c57d416b95fa2c2c21f850880b72c2c0b98af715fe1b6c02d83db15f1016e0de8173038a06740cf8af716062bfc3bb86db15fa107c0878af90b16136410d816b00b614220e2caf715fe2c042908af8837f104c1f441bd837e2c3443a8aff160a2c0c0de8af70a9a05cc36d888f0d5e172457c41bf960606fc57b8aff0eee05cc36d82b115f106fe57d8af716062bfc58481bf0eee05cc36d8af90a42))) (q (ReplayFast.packedGroup 6 0x32840e141cf95f2159c1c5871d0c5906ce15188710c2902e658080b90ea105f627088d082cb24443804075961a2aa403a413d83660e9a098caa90dca13fc3d084f70e261b3c0684015802a0062018c03100721702090c0150719046658187a1020104163d588f5019104065818ad1044901ce687807315f5005600a8b0280fb1f2403e40f19016030c0be40939606005457e809315f103a60328b03002a048205acb030db207540c983630d8d027641e809c8147391c020409d912a203c05a4097842619ac105409188f6107411d874b0ba901f60748661026101965838b0300ca0414586888d15a2005457e8afb049a2c24447832d12d21b7457c40659e4e2c2c5828b07097a041458186311c6200546908afd1b422d9c150829f052a3a645848e8309722be4650809302fe3b0c0328b011aea156442c86a10c1a2bec0ed807d160a3a0c58484b91c622c0c31886a10c1a2be425d801515fa024c7618ca10e222c1c7938b0b097a36842f58e470f7623541c3863b01161adc75088370cce1eac6af84c280fb3c4c1c387270b6201a407b821b01ca09243e487350c76235472387ba80d32c0c3668ad10fe61ac4365406596060054650871115fa2be40828295161212e47418e99053e0a841518b67160a2c1c11583131e4e2c2c25e86311c62368423d8065013a209c29083351aee03c403488590d42183457d81db00fa3a0c58484b91c622c0c58286311b420054650871115f2148407888590d42183457e87a70b16151c6bb8827159a2b1c2a683db013a024c7618f27160e12f43ac82111c8e1eec46a863b01222be4584866507720bbc08c81650dad024604586b71d4220dc33387ab1abe130a03ecf13070e02446af84c31c8e09fa032cb03002a2bf457c80931d863484650817f0e22041414a8b0909723a0c74c829f05422d9c7938b0b160e2c143188e311b42323457d81db00ca2b4404b8b0300ca2b44582810516ce2c2c14f82a1160e323457d81db009211ec00a8afd15f2024c7618d21194205fc3888295161212e47418e9904560c4c79384bd0c62368472385950c1a15a4202833b050202441be810110ae21646af84570e360de425881b700fa06b41378d7703d1025e78985690502040442c8d5f032a1c6c35084b10c1a01f4393869f012e19440e74065960a2bec0248b03002a2bf457c8093020a2d9c583822b06262c2c40880ab02820bec2fc8569067606a42ef80a300c904c6125821c824f1b34382409796163c9c1c385b11abe03dc0bc80970435048e41b81230ff10416581801515fa083c58086cd15f2094c6d0820f160600546908b05042e0c4c5838ca102fe156442c8e31160212ec57e8d7515f2343c2908c8d0e821c4406087ab0d3e18c43508ec3097a1b340f28e99113a09445858f27097209141098105160e093457d41059d06061c31d8735055e095c74c84b9097636843d58e31030e18ec5818af9048a14846468ca1160a08ac76184bd15fa1f840eb810512ce185418080ab0a7204c409382dd09ea238409e42579e260e1c3e485b10492088c10d80e515a2121c3944253961a2b443f984870d6204bc0684251960e2c241268afa83cb2c14583821704560c4c57d804907f2125c128861504b6029c054835703ca161a10bcb03002a2bf40498af8841f2c0c00a8afd042e2c3436c8253042e2c341078b0310ea223c3588af884a71fcc57c421796162c0c58282170626094c4b38ad115f60aec17c80a90c020794324425384a62c0c00a8afd10222be2129cb0315f2162c0558b0b160a085c1898afb00920cec0d48b07045618542b482ff0bbe124c03283230147099412f81cd0145089e12788350e4e1cd42d887c901ee092410ec0e50437089c4b3821c83c72c0c00a8d211a1e328446b871115f62bf46d081e2842f2c0c00a8afd01262be2107cb09160e093457d41e39aee078a103c36515f907ee41e81f781d6203c41b40c98c1a23540644065960a0194080cb0506260124115810082432bf43f0812083d72c2439f88b50759068e31d81a302d501c62f7807081931c9c31d80c883cf1c9c064c73516163c9c1c380c882b323540f34115912a08840b5811480e71eac0ac80730f550716120825282c735dc0628b011a422bf40b181ea827b03cc04586b71d4203ac2ab8d5f00f101ce0bc81c500e503d658280f50159045e74181870cce3a0c584863b022e04f420d41f585221cc20f0c44503c2202c061821083cf088441b81e683db041c4a241e7823a04520a5cb07160202ec06188f9084a185c0a541e3818200120e9c1f70076081c32887f4838b139442540c59a42235c03c84e502e503060e28651105902f606280c1017a1ebc14141cf9e26109438a826a80b720dc02d80ea839312e441a41c38962070a0e2cca1035607d457c41c399422be42d6852500f1028e30d80a28383155c07541bb96061b64268400b899a002a0dcc5790015060628f857882ff098c2bc417981da1e42045c73510de022a0b5c63b023a12e414d413f8e6a04fa0b2c1651611055e6af8156827f0abc13a402b901600aa098c1c515f1049e57c81e30a061cc208ac7270e6a0322087c80b03d9042e44a811b00ce1c9c74285b10972085a082ce470e6a199c15788371d421adc13a40eb8f861fe2067c4b903f503263e4811f0216092406740918122) (q (ReplayFast.packedGroup 6 0x5c15081db1615005e1aa8029014100465848295053200a4050400d801a0fe400883d515fa2be457f8069053e0a840ed8b0a80232c2457f85cd01120a64169801701f6013c283400d83ca0c4c119800d0022075c054894b04e20bea0adc063014101a60348b0c8017357c00540f99abe1332032c0650031039607c800101c901f6000807c82330464586413182622c320a3caa9161904fe000822682030404586408b8002022a097c001027d04ae000826e80a7000402940f7800203da094c161161900260048b0c824700041ff40a58002029208fc0011101043622a8b0c8207000432440ff800210ba06fc0010a750376000886281a7000432f40cf80021ed2044c0010739020600087cc80ff00043ee40638d622c32028c00106d1013e1988b0c809b00041e640438002115a01cc0010a6500d60008452805f000422e402995522c3200dc9691619005e3698b0c8027000419b400392d62c32000caff009a38bc0318da1002a34840098af916062b4403f81b90702343c35d801900020c3c5848a8515fa204435881030e6621643508afb1d061f2c64687411c8e1eec0d38b070db2064c582832100a221d436381e30cce033c6508d77099228a451982cd16163b0c1d684af15361d6c25f83dd0bf615bc3848f130fca357c0918d8d070e1c9c3568485046e20140e488f3009d000657c8b0716061b6400a8afd025600bc0018b070002004c0318afb00322c0c00a8afd009a2c1456882910352050c1f78407102e204435886d9059a04ac0978b0b032e195c5848889052a219c24f84930406034c39786c301ba037c2fe400180262c0c568801515fa013458281430002204435884c908421b6416687a70f9604ac00c83a10052044c13c400399422c0c0098ad1002a2bf4408859b0d622bec36c82cd0f4e121c0958b07025e01345828b0b00321aac30e800300c6004c58186d915a2005457e86ab031e20440268b050d62132421082cd0f962c2c0958b070032090400b83f1025211ec00d801515fa004c0268b0516062b4440886b1099228a451984210db21e9c1cf859b059a121c5858193058a08340fc8088803702040f68d5f0026013458280631606005457e8b0b15a2204458386d902560904221812908f61e9c1cf86b1099228a4519819309963a64192801907e2166c243861d1c5e391c6d087cb191a343c690874100fe15e465081d310b21eec0dc83810d420b347938ec3003608bc0bd86c30fea05e410984450cce0274405863b03e21cd475082af0d6e21bc2da804d160a004c5818ad1002a2bf440886b1099210842cd8afb0db2121c7938b0b00320e1c0d480d704920ea411181130436170c1148f130f15000e4fc816f080e3c4c0a183fb11f21fd408f847b0026018c5818ad1002a2bf40268b0502861b64355818f1c5e391c6d087cb191a343c690874100fe15e400c81d310b21eec0dc83810d42204435884c9145228cc21082cd03a21e9c1cf859b090e2c2c0958193160e3b0c265803916160e1c0e88d0f15f63c9c581801515fa34847238da10032000c11786c3006a037406f804308b6054433380ff112a3a6436786411abe081431d8d7702c6044c393873503c20ea42d887c903e20ec41d782491d421c8c143403983da06643ae80b505e608e4106874b011100be031843d08821852014cb0b160e2c0c1d0810d016a07b43618029007200ba08fc01515fa2c0455486cf0c7a0f1205acb0303a206643ae85d50103074458181990eba0bcc040817681130e84584811310ea0c9c05a850f123e1462026cb0315a2006457f801500ca2bf4583804d0112004c00c8aff00ca018c581801515fa2c2c23d8ad10db22bec024812b023e0c4c1158af907e21f2c408848703321ac42cd84c90842013440b882f0c3a07b402380030fe1022657c881702522042026c06316062bfc36c801515fa04ac08f801315a22bec00c8af90f960f4c04488110d620124189819900ca2c2c11583f1025e27e40b78847109a01340238b0910ea1e72097c063086a10c430a412b81561fcc57c411f96062b4457f86d9089e2be2081cb0315a22aa4372882a81273a6425c883280c7024457f40578032108442183d109920712027c94f023e040c11a82491e7a088c114821a8027004c00a8afe80272c0c5688b0b009e2c0457e87a10dca0d0400c8497012602ac5838afb07e6004c0f480188027219c009823d16122c1402b8af90f62159c097859b02521c04400815b0f6e1f7c0314129825e1502009c4970026013c5808b030dca2be40978b0b03b62b4400086aa801f003c00882470921013e0278b0a81272c0c37287a1044902460498018809f125c5838e99070e36845818019047a104c1a58af919422bec30481e507e62b4457e8d210e223b0c02b87a7001205fc3d8812b025a024457f8d5f16123a0c03286d91022051c0348193073e20a42bf8875150a12e442f8d0f0d62323479383b30ad235dc0f1816310b20eb438083c90d8e0384723877f046207ec7178a9b012e1ff40e48ea10ade1cd435b880b055e04a4437856b054e08fc79e824b04ba086c1cd8f1304161ab412a804e802700640068013014e0f22105cb0911b211f20f4c09315fd079600c809315fd00ce0968032813f2c24374809f0555075e09680a90ce9035606a85ed0195075669088688387) (ReplayFast.packedGroup 6 0xa545838b0b01be0a4c2ea4007800600245848b0315fe050c4b38469052a001c009801b15f1007600a812715f9006e22786cd0035004e0018b0908d20a540048aff002a2bf40a1800700260064054803d01223b0c690849312ce02247898da1061e3a1457c8ca1104e1c440bf8c8d019617046af8b0b1e4e15fc414838708f6035c42c8b011aea0c5c25d84c304020aa43d58d0f1c5e3ab41a380c5030e070409f401b96020374585400795fe005457e86db000e0f6c57c40078012259c36d8007089e2be2003c0031b422c2407c8d5f0a3e20a442c857f04d20d1c00c80a9007a050c2348295061e032c0cc85c10036001c0018da100122bfc07c8d5f0a3e20a442c80911d86259c7898e85080a38bc5838e4700be1eec134866716163c9c2b48387011e019a00dc01b003200f458480a90b820c3c0658d0f191a000c0048aff002a050c0488ec31a42124c4b3846901123c4c6d082951d0a03f459e808f013e1af40c880e1030a036432d8025194200c41e38445059208c47178f270f86019a003c0031b422c240048aff002a2bf407c8d5f191a147c41488590afe1b6c00c80a9007a2c0c0a180911d863484249896708d202247898295061e3a145808d7509761e84687826909ee1d041a381d1019606642e08007000636840048aff002a2bf407c8d5f0a3e20a442c857f12ce2c0413483471a1e2c0c3d084bb1aea1b6c0a180911d863c4c74284051c5e391c3dd81870cce08846508e990e4e031444e81a31616155c02d814b1e4e0e1c0154007813e006c0c880fd0b5a0384047865b0aae328411880071e4e03641e3806680370e4c0a8809f00f5002657f8e47160e000c58484691e26368414a8b0300320c3c742801501222bf46908ec30c2a029c05481af01a6047c57c8ca1005e01dc36d8b010f46158c388817f090638bc30782690e9e1bec314855b068e23d4333842516163c9c1c380268007000c35f8b0280072be457f8b030ca6005457e883100121e8427b811900c601d4001870b02510026580800395fe368407c8d5f1052216400a8afd160e391c02f81e51d860024001801b0dba2be2004c02916122bfc581817103fe3c4c011801d02aa068400c8b0b0ca60024742813700ae1ba410487811d32026c0648897110900a657f8b030ca6005457e8af9090e12a4031813115f202dc57f8b03002a2bf432984a900c620c46d080f91abe017c723882910b204f46468d211a1e1d040618ec3090e3a1411781790262328402088f5022a20f40b88028816f2bfc58188311b4203e46af805f1c8e20a442c813d191a343c0618ec31d0a2c046bb81c709861eac02088f5016e328408a40b7960620f40b880299e263a1407281628013002405b8aff02be2c0a004cb03021a3c4c05b81751d0a3a6457f8d5f01f22be458186bf002a2bf40c981cb1b4214dc3d384a9059a20c40048ec30202018c0148829099208646bb885914522c1c723805f1b1a130c265856f020905d60328afe82e709840344163844204740f340c38ca6030a05acaf70c0602d208ac019002a058a030c92500c1042e241847b0a51000608a80010215009e3778001004d05660e78b0080cf056400080668297052c03240578826015a084c1c3021105be0d9872c81830b6406040c5818a2bea022c045003102b60568064817302c405c4097812e2c1a0b0c17500c9056e12381d68067090c019414783c6006209ec1bb1619026604c806482431f2c586411183be0192080c39f161903de1ca806481e30cec000846081cb07dc58340c38242006204ec09d160d02ee0fd8b0681430774032408983520062038c6010031017e414857f0e9900e657e88d911b60bbc0388a29022100a60a3815a802f04f41d5400d801a0a7c581835b002d0036006829516060d6c00b400d801a2c0c1ad8016801b0ba400c8ca10ac62be458187a30c062c2425c80a91d323684741802901560bb402f801116163c9c2e780a1160e003405d83871c8e2bec687804f035634842a88281011206e446b885904e61dfc020860d0c761cd404585ab0126014c0fd87c91e262bfc25d86cd03d607742ab8c8d1abe05cc6ba847b0dda0dd401c40bb80ca2bfa050cb0705d2004402f82e705da00a457d801901522c2c2e78b0315f21e8c6508da10156013c57e8d210e2205fc04480a110b220a46b087d5191a343c46b81d2814338bc6d08ca1009e1c440dc8381161212e474c8e83068e18347238e2f160a3c9c5858af9161212e474c8e830082199c31d80a1009e2bf42b38b030f462bfc06180bb16061b340f5837f11561dbc1418acd158e2a7c2b740a1906e024c1c381bf011502260278d2115fa02ac57f808396062be43d18ca11b4212ec3ea8c8d1a1e235c6af807280d31f24029c5b101ee0924072821a809f005457f402985d202ac176805f00520a7c14a8b031b4200643018e9916123a0c054819d09722be46508aff1abe03e40058d750ab21e8c00a84bb10b22bf4690871104e622743878b071c8e1dfc5858f2715f6343c020860d0c761f5439a8c8d0b5603142ab81fb012621bc2da8053054e15ac02781db097a04aa027ce2f10160e1407840298db6005e5818af90f4602ac080400d80322c2c1a7823315f60fe400684f90b8a1b6c57e87b10d7e1dc2008c2a3016d003600683551606004443c800d0106)))) (q (q (ReplayFast.packedGroup 6 0x7e789802a80032be40008aff001b000c39686bf002a194c39b824515fa121c2c64001800601dc1c88ec31e4e2c2c74c82cb1b42010c57f80150d9a09142908afd191a060428f8e47003e259c24383870502357c42c805f00423c4c029819500ee010c57f801515fa007c4b386cd004e343c5838d5f000609141c8848700423c4c01d84251b42148464681810a3e017c585828110b20e1c00c844f16ce391c0068ec31e4e3a64043807b004638bc00040539d06183439380530f921cd431d80230081000647a80008077005400183911b4214846468d210302147c02f8b0b050221641c38e4715fa3b0c7938e990e360b2c328817911ea025c39380530f921cd431d809d19421112010c01503ea2bf200fc07700862bfc00a8e47001a14846468d210a3e060457e800300c21b341dd8b070ace0e446d08ec31e4e3a6438d82cb0032219c7418079152a007c32880bd155e2a7c14088591abe112c139877f0ede343c306803b0ade0494095401f80ee000c57f82450086005457e80790fc21edc006839100322c1c4338e831c8e14846468d210a3e060425d83bb1b423b0c7938b0b1d320b2c00f838705022164139877f0c1a357c04d8d750132005457e87e11a42147c25d8da10042000c3d580830b3e150416e857b0fde1bcc0768d0f0e81020e00a8d210a3e020c57e40998132000c1c8808916160cec00c8049062608ac0a085f9033205bc03381cd129a054c30d81970df102660208e2f0c76026204dc195084a147c6d08ec31d321c6c16584c30f5604ac08485568133022c333800880f3391c6af800300ee0e446d08b0b00862bfc2908c8d0302147c1408859070e3c4c0068019160e219c7418ec31e4e3a64165805f0c1a1c9c02987c90e6a18ec02080228077147c011400d80862bfc2908c8d002a147c0c086cd09760eec3d1800300ee0e446d08ec31e4e2c2c74c871b0596006405480a7001a0b046508e471a1e00ec42c82730efe357c01188f5012e026c74c80030722006472382cb0a4232340c08ca10e36343c01d83bb1b422164139877f0a3e2c2c3d186cd00e200341608d5f004623d404b84bb160e3b0c793809f070e36840c0801919421c6c687803b10b223d416080a701523a6416581950006120c23d827d1aea109403c8557025620f4741802501a60a4c045876b0132024a04fc02f006a01441ba82c5036e01b4301409b9e260e1c39380530f921cd431d8041013a3a0c2ab811f1aea031204cce2f021d010e04c807716162c0423d8d771b423a641658019070e0cec57f8d5f01f2002c0218015160e133c35386db033e067457e8d2110b219543d3833504e6147c37b83470136259c5b385731a1e1d0404f8aff160e0c3c3a580b4813f3a0c3068e47002a2bf40018391090e09146d08ec31e4e3a64020863b0e6a04bc2d5809300a602ec3e485571e2616b450682911a6e215436e867b0cb9026e580800300ee0e445858aff099e35dc07c86a70016368442c827308f6026419d8043002a2bf419a8c8d0a3e1bdc1a38d5f070e3b0c7938e990e360b2c0528e830c1a391c020863b0116024c05d8557194201e204cc0771aee000c1c88da10132259c57f8d5f01f2002c26786a710b209cc72384691d062c2c1c38da1099e35dc35388591d863c9c74c82cb013611a47418b0b070e36842678d770d4e21647618f271d321c6c16580030142323428f84c300be1eac30680410c76022c04980bb0aae328403c409b9e26026c6bb8da100821eac28f84c2813718ec39a87c900a616ac3bf824e8133000c03b83911d322c2c580847b1aee36847618f2705962bfc6af80f90016133c353838716da11a442c8e8304e6147c26187ab068e183404c8f130e4e014c3e48735014618ea04cc01515fa20442cf8b0706ea0a440db86dd0dae161203dc22b00060064189804907a6035413684eb05fd01de0328afe80eb12e446340139d32004a039c12f101607c404940578212015c0494069842a14c400684aa80cf2be42b387a10b3e140c0468531001a200202dcb0115f2159c04687a101721d9c16e814f02b1015e2ab80ba807b005457f40318f46159c08540018cce0002015c38700d100a61938098804f00546908d0f0e81009644a816a8047328400a8d211a1e1d046d08afd028e12ec03940138426046c25c889e8007000c57d400991f214b420b40079abe0312001c175000e28340018b09052a00640448b0b0676002457e8aff0046259c249816100260094148847b01be00f40548b070db62be436e844f12ae19742e0840b02260332012c00316162c2414a8b070526006c0094023801603e46af800315fe02447618b0916060064585800915fa0cec793846901e6368414a8e8501fe01fc74c86db160235d42ac889d09761e8442c827302962c1c723877f0526219c44580ab01f601bc3ea88ed19421f5c6468d0f04d2031471780410aae199c10f80eb1016068c0b6808a8037175406f4013800e002457f8afd02ea259c1488b010fc2205457c4009802a2bfa003cb0715fe005457e800912ce000c584800716022c2c1c38f271b4234842a485790fd2216468786bb0c5212ec6ba801906ee32343a080c10f560d1c650814301223b0c78982951d0a01dc717869f030e004c2ab8d5f0189004e74280eb0f860474110873502e5001e00380031612) (q (ReplayFast.packedGroup 6 0x8945638aff15f20444018402596062c2c004847b16021b3457f401d96062c2c004847b160200743668afe803b003c0038a2914662c0c5828b0b001211ec58080030fd6283400e8ac713d22bfc57c8031022218fc48f8514803b00740078007145228cc5818b051616002423d8b01160e079400c886510ce2bfc0018061152a064c0148020803b003c5818b051616002423d8b0112ce0a4426e801d0b362be200ecb05001e259c585800908f62c040108afe800f001c581800f160a2c2c004847b0906000c57c80b90a06054c1228afe800f003c5818b0500120064003801d12aa255c01387b7030600944b38ac7159a2be42a0847f00962bfc57d800f16062c2c23d8b0115f2159c3d084e716de120c58381e50002000c00c8015152a1b34029860f033623b44558535007200c403384b50e1208e434e85e9111601bc0404027801e2c0c585800908f62c0424186e30f42159409d8529003a001c0018b03056e159437180af12ae25545828a0d15f2091401385410b8e2b1c4f784e709b204cc0a48793119a1e5c3cc83cf08d607cc05f81ef02b900765828b0b001211ec241801d001e000c5818af9048a2bfa00ecb03001e10e405c8af8800f003c5818b051616002423d8b010906000c43b802b005e0064007800316062c14585800908f62c043d0887710e600944b3802b085205a464689ef12ae2b346ba84830fd62be4650805b0a82136c49b8d0f09ce007402781d50182001c5818b0b08f62c0409a80310d9a2bfa003c00703123a0c57f8893115606943388144805f10e437083d6800f3684717800f16062c14585800908f635d411681570702343c16c85510fd221643508e99000612e43068e470f763c9c58381e51d86000444388d50c76004404988370cce00f4003864e80572c2c004847b1602159c57c4025941a13244ab88c8803b1e8402781388023003c0f28ec3011603ca004cda11c5e003c1dd8381000612e474c8b051616391c00e88590f761a8457f8d5f001200ac0528667012e259c0b0829115f6323400887e1102a2be2008c00f160e2c0c58580a512ce343c19d8e991e4e38bc0f28ec30002000c6d08b01020e023c57c8ca1004a045403940099abe2bfc00a8d21001e2c0c5858da1003a216471783bb07021a8419d8e470f76000c25c8e991e4e2c1c0f28ec300023a0c306851f0012259c0088b05001e259c14887e1102a2be2008cb011aee041c261808f11aa18ec0978093106e199c57d80050e82343a004caff002a147c6d0801d10b238bc00783bb07021a8474c800309723a0c3068d5f1a422c0c58280f31c8e1eec7938b0703ca3b0c000803715fe147c6d0801d10b238bc00783bb07021a8474c800309723a0c3068b0316160cec0798e470f763c9c58381e51d8600040088e83001e2c0c5828b0b06763a647938e2f160e0794761819d00da1c7c44e81b70cce045c1da80090115004601d800f15fe1f8458187a10db6368400e88591c5e0eec1c086a11d32000c25c8e830c1a2c14585833b01e6391c3dd87eb160e079400c802f001e3a0c00184b91d322c0c5828f271c5e2c1c0f28ec30002004407b888711aa18ec0458093106e199c134402f805e01441ba82c5036e180c08981ad02ca0ccc021861500a606345db82dd036201ac07388aa808719540bb894103160b74029403b9602041c04788d50c76022c04988370cce09a201bc0cf002203dc44388d50c76022c04988370cce2bec42581790e82343a015cb0b00562bfc6af8161191a00d628f802280570a5458381e50032219c038803504d1007607c851f0501003e583800f16160d2c00e8497005601fc3d88afa80572c2c209800f08f60d2c11e801d092e2bec3d8812d0206083406d401d96162c1c24b834b02ce0fcc57d400f801e2bf400a8afe801f2bfc00780190122125c583823d09562c2c14f82a10696104c1f48afa801f02447618b03113a2c0436684bb00ca2c1c0268b0b0696125c7938a9f155e2e2c241802b1d06003c25c80431a423a646ba8da1003214e4192808d15f2328412283db0ac61c440bf8c8d0fd218a442c801d002221cc0178d5f09861eac1a3860d00c21cc47238f1300820e1c07884650e4e18ec2d880550e6a015c03e401d95f62c0c007806500c22c043668b07009a2c2c1a5841315f20f6c1228b8b0a720234192889d153e2abc241802b0f42006401b89eb13ba28a44f389ed003a217c059844f08f20c9c28c83d902fa1b3c0c1808901ae05341f380f4806f2c0c0078b0715f22c040268b8b0a722274366809100ca08f4585834b092e104c241802b00861e8400c805f05de0f640cb803702260ccc200861700ba1f943f7815b015a00ec18a818f05e600bc06d87b880bf18cc57c404d801e010c5818b010f422bfc03286cd00c2017c29c8af90ace02e41a6808d0e760b74467804d0c59017e5838b0b092e2bfc1a5841315f6024411e801909560a8414f83e880a72c0444e80e8809b140407781d88057003c583823d16062c043d0849700320a5457c856710020234015850100a60a5424b84830099014e05c82dd0c5a1b3457f400f960e2c2424b823d052a006457f8091001e031c5858357082606d457d4043802a2bfa015cb030f420064216802b0ef900ee57e87a7040e204a015c0ab166e01a2013cb0305220252000c00115f5) (ReplayFast.packedGroup 5 0x38bc0c3863b0e6a1f2400986610d6e3a8407581151006004200ec0171605005657f800f1605001600a8afe8003001400b8003048a121c00088a680370794761400d8002003200bc0010d7d004e00080e280230004068400f800205c2005c00102410026000835c800f0004031400580021cb2001c65300032bfc007800316062c1c003822b001612e40048e831d3218c46d08b0b03ca006465080151a4205fc388828110b20c4c4b3800515fa019c3bf860d1c8e2be42908c8d06763c9c7618afb009210140008f130e4e007c39a80750082357c01140018d9a000c12280651616005457e80010fc20b744a68153032e108400b83b506f21efa002c00f00062c0c58380070456002c25c8e9912ce00247418da11616079400c8ca1002a34840bf8711050221647938afd0c622be47618001160235dc2b48e470efe357c15f860d09862bec687840511ae202400281fd0082064403a873500220abc049801f01760284260400b801e002c6af8003160e001c0f28af9002a2bf425c8e99104e32340048e831b423284690817f0e220a0442c8f270c6212f47618afb1a1e051c08a83470462183446a8075025e024c02c80e48017003c0018b0303ca2be400a8afd102212e474c8827191a166c2cf80091d0636840328b0b194234840bf87110502216479386311d8600847898d5f00460d1c3068727003e1cd403a8e47008100265818af9002a2bf43d3800916021b3400589670afa166c581800916021b34234800f00ca2c2c19d8b070032001c57c801515fa08ac1898001090e2bec0108047037a145a005cb0316162c1c149833b03ca00640038af9002a2bf43d3886701021daa004c00f16062c2c5838293052a0064003822b062600042b4801b057e00fc1648afa800f2c0c00781e51d86000c6d08e2f16163c9c0038f130676391c0048b0115f21e8c57f801507761b3457e83810a3e06042ac88590d421eec474814b00261c9c00f873500ea22543338d5f0fcd0026003800f16062c2c7238da11c5e002c1c08001160e15a4047859501f2357c19d8f131e4e079476180031d3212e4004896702463a0c3068727003e1cd431d88d50f76216428f88288013003c00184b91d322c1c57c800716062c2c57f801515fa391c6d08e2f00160e040008569011e165407c8d5f1e263c9c0f28ec3104e323428f828110b21eec0098727003e1cd431d8895006a199a003c00715fa005457f4007801e2c145858009000e00945148a3300060074492891f08f62c045818af9006218fc57f401d804a003c582801d103a02bc058800714662c0c585800908f62c043d080030fd628340d8851501ce))) (q (ReplayFast.packedGroup 2 0x123c04285e280032bfc0028b0315f22bf400380011d09001e00d8aff1b42357c07c80051a422c0c65082631052216457c8afd001a2c2c0058c8d00061e9c3188e99070e3c9c00a8f13003a20443c28487059a2bec687802303a20d1c30687270002001c5848009026e1c4c0088019061e01240cc80448023) (q (ReplayFast.packedGroup 1 0x2bf457f8b0315f21e9c001800d0672002c00084b916120c3c149800715fe003c5814007800e005c58140078f0a0b3457d81d107e614140aa802d0066) (ReplayFast.packedGroup 0 0x2c1c00c8b0b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x84000804000000014000000000000000020084000000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x84000804000000014000000000000000020084000000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x84000804000000014000000000000000020084000000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 86, 91, 101, 170, 172, 206, 215, 230, 235] 0x84000804000000014000000000000000020084000000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
