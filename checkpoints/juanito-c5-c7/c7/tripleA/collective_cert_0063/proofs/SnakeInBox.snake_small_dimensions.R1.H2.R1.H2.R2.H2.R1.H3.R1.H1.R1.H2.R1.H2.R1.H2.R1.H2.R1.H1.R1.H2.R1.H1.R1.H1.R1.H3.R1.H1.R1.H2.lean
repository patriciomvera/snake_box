import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x2b7))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1035ff260)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd95ab354)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1306594b0)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc1d7c23c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1378be)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xeedd63aa)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x156ea6290)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11b806)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10de14266)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0xe25bd24e)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1428d4)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x122894)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x125643274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xf7de83ce)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x173ee02a0)) (leaf 0x15229c14827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 11 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 47 5 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(prev h 20 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0xb0d5a2b2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10960b414)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x12681c)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x13f8ce)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x120890)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11f637270)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf3de0258)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x165ec4298)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xbc571238)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2026a)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x129822)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1021f43683d) (leaf 0x14c69128a)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd4da2342)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13c8c8)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xfc5f13e0)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x15587a)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [64, 54, 30] (by decide)),(inc h 44 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 10 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1f23a46c8c9)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x106605262)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xdbdb024a)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x10c16f) (leaf 0x13365f4bc)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xc4d82302)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1388c0)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf15db256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x15eeb6294)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xb9d6c2d6)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x110e1a268)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe5dc4250)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x146685286)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd2d9e244)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x128e4a276)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xfa5ed25c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x17aeee2a4)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(prev h 2 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 42 7 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 9 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xb3d60234)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1338b6)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13ae6e280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x121892)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x12263d272)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xf5de4258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbed7623a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1368bc)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x12a824)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14785e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd75a7248)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12de54278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x1921a428849) (leaf 0xffdf825e)) (leaf 0x3a0380688ce19832048050)) (.fork (.fork (leaf 0x16a25449885) (leaf 0x15787e)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 22 6 (by decide))⟩,(low h 104 [103, 102, 100, 112, 72, 40] (by decide))⟩,⟨⟨(up h 74 [73, 66, 90] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x16e2644b887) (leaf 0x2bf))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x104e02262)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x12589a)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13165b4b4)) (leaf 0x2023e47a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xc3d8023c)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11b62f26e)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x15b6af55c)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xb8569236)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x134838)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xe45c124e)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x143856)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd1d9c244)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b846)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0xf8dea3d2)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1776e72a2)) (leaf 0x1021f42083d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 2 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 34 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 20 6 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [30, 32, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x10a60d418)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdedb636a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x10a177) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0xcad8e240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x139842)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf4de2258)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1696cb29a)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xbdd742e6)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x114e2226a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1468dc)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xd5da4346)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12ce52278)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xfddf425e)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x2c84d09612824c41012) (leaf 0x15687c)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(inc h 7 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 28 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023fc7c8f7)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x108609264)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1346614c0)) (leaf 0x1f23a46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc758730c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11e635270)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf25dd3b8)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1626bd296)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbad6e238)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1358ba)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xe75c7250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x14968b288)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd3da0246)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x129e4c276)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a22844888f) (leaf 0x17e6f52a6)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 3 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 43 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 10 2 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [71, 80, 104] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb55632c4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10ce12266)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13e6754e8)) (leaf 0x1fe3ec7b8ef)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xce595242)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x13a8c4)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x820fc1e831) (leaf 0xf6de625a)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1706d929e)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x117e2826c)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xecdd23a2)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x153ea053e)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xd85a9350)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12f65727a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1015fb260)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x158900)) (leaf 0x1822e450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 1 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 24] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(prev h 46 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2644b893) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213425845) (leaf 0x131832)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xd9dac356)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x130e5a4b2)) (leaf 0x2023e47b879)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc2d7e23c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11a62d26e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12b8a6)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x157ea8290)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xb7567236)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x10e615266)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14267d284)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd0d9a244)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x126645274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1821041e821) (leaf 0xf85e93d0)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x151872)) (leaf 0x820fc1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(prev h 11 7 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 9 3 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 96] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [29, 30, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb1d5c2b6)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x109e0c416)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde5b524c)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13766727e)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xc9d8c240)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11fe38270)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf45e1258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x14d8ea)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbcd722e2)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc216424819) (leaf 0x11462126a)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b42e83d) (leaf 0x14d69328a)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd55a3344)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12c651278)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12f82e)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x184f022aa)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 25 5 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 13 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [54, 46, 30] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 10 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 35 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023e4788e9)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x133e604be)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xc6585308)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11de34270)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf1ddc256)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x14b8e6)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x11c808)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x111e1c268)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe65c5250)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x104a07) (leaf 0x1448d8)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x123816)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12964b276)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xfadee3da)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1538f6)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 31 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 21 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb45612c0)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba15429815) (leaf 0x10c611266)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x13be70280)) (leaf 0x1f63ac5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xcd593242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x10915f) (leaf 0x12363f272)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x12d82a)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x14f8ee)) (leaf 0xc216410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbfd7823a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x116e2626c)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xec5d1254)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x15369f28e)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xd7da834e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13d84a)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x130830)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x18c7112ae)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 1 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1a2334648c5)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x105603404)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xdb5af24a)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13e8cc)) (leaf 0x2023e47a879)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc458123c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x11c63126e)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf0dda256)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14a8e4)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb8d6a2d2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10fe18268)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1288a0)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x145683286)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd259d244)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x128649276)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x12e82c)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1528f4)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 2 4 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 42 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 9 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x10ae0e41a)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1408d0)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xcbd90240)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12163b272)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf55e3258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x14e8ec)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11d88a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11562326a)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15069928c)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd65a5348)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12d653278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xca15422805) (leaf 0xfedf625e)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x188f0a2ac)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 2] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x119882)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xc214426849) (leaf 0x108e0a412)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdd5b324a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x134e624c2)) (leaf 0x1f23645c879)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc8589310)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x11ee36270)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12c8a8)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x14c8e8)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xbbd70238)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11361f26a)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0xe7dc8250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1ec3683d) (leaf 0x14585a)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xd45a1340)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d498)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0xfbdf03de)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1a62cc4a893) (leaf 0x1816fb2a8)) (leaf 0x1021fc3085f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 62 [61, 54, 30] (by decide)),(pinD h 44 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 73 [74, 89, 105] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb65652c8)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10d613266)) (leaf 0x3b83f0700dd1b43506605c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12789e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x13f6774ec)) (leaf 0x1fe3dc778bf)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xcf597242)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x124e42274)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x1821041f83d) (leaf 0xf75e73cc)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x15222442809) (leaf 0x150870)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x11e80c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x118e2a26c)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xeddd4254)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x1546a1540)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd8daa352)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12fe584ae)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1025fd260)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x16a2744a885) (leaf 0x2b3)) (leaf 0x1622b4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 96] (by decide)),(prev h 20 3 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(prev h 46 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 74 [78, 66, 90] (by decide)),(start h 1 (by decide))⟩,(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1aa2d44a885) (leaf 0x2b9))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd9dac248)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc257d23c)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x119e2c26e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x12b826)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1576a7290)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11b886)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10de14426)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe2dbe24e)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x141e7c284)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd0599244)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x125e44274)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0xf85e925a)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x173ee05be)) (leaf 0xfe1dc1f837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 41 5 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x109e0c264)) (leaf 0x3b03806c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12689c)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x136e6627e)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xc958b240)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x11f63746c)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf3de03be)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14d86a)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbc5712e0)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x113e2043e)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d42e83d) (leaf 0x14ce9228a)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xd55a3246)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12be50278)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1558fa)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 25 5 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 7 2 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 31 6 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 28 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 35 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1e23b4688cd)) (leaf 0x1422644b819)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xdbdb035e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x133e6027c)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xc5d84306)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11d633270)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf15db3b4)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x14b866)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xba56d2d8)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11161b268)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe5dc4386)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x10317b) (leaf 0x144858)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x128e4a492)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xfadee25c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x153876)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(up h 76 [75, 80, 12] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 18 5 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 2 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 15 3 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 21 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xb4561234)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb215429815) (leaf 0x10be10266)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe05b924c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13b66f280)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xccd92242)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x122e3e272)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf5de43c6)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x19226444887) (leaf 0x14f86e)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xbf57723a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11662526c)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12a8a4)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1478de)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd7da8248)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12de544a6)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1005f925e)) (leaf 0x1131d1)) (.fork (.fork (leaf 0x13a2644a885) (leaf 0x1578fe)) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 8 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 19 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 29 2 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 100] (by decide)),(inc h 22 7 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩,⟨⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x63e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x105603262)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xdadae24a)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13e84c)) (leaf 0x2023e47a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc3d802fe)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x11be3026e)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf05d93b0)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14a864)) (leaf 0x5209404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xb85692d0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10f617268)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x128820)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd1d9c336)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13b8c6)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf95eb3d4)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x152874)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(finish h)⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 12 2 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 2 3 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 20 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb355f2bc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x10ae0e264)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xcb58f240)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x120e3a272)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf4de23c2)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x14e86c)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11d80a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x114e22442)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xea5cd252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14fe9828c)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd65a5246)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12ce524a2)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xfe5f525e)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x1568fc)) (leaf 0x1722a44c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 7 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 45 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [68, 76, 84, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x119802)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x108e0a264)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xdcdb2362)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x134e6227c)) (leaf 0x1f23a45c879)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xc7d8830e)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11e635468)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x12c828)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x14c868)) (leaf 0xd212414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbb56f238)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x112e1e26a)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816010) (leaf 0xe75c738c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfa1ec3a83d) (leaf 0x149e8c288)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd45a1246)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda19431845) (leaf 0x129e4c496)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xfbdf025c)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x154878)) (leaf 0x1021f43085d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 31 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 28 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 32, 8, 56, 88] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 62 [61, 58, 30] (by decide)),(inc h 43 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb5d642c6)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x10ce12422)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x12781e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1f21e434859) (leaf 0x13ee764ea)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xced96242)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x124641274)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x820fc1e821) (leaf 0xf75e725a)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc157b2f4)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11862926c)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xed5d3254)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x1546a128e)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xd8daa248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12fe5827a)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x101dfc260)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x18ff182b0)) (leaf 0x1f23645c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 60 [52, 44, 124] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 16] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 46 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [76, 92, 108, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x2bd))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x12581a)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x10316d) (leaf 0x13165b27a)) (leaf 0x1f23dc5c879)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xc357f2fc)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11ae2e26e)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xefdd8256)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x15aeae55a)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xb7d68236)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x10e615428)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xe3dc024e)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x142e7e284)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd159b244)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x126e46274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xf8dea25a)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x176ee62a2)) (leaf 0xfa1ec1e83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 2 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb255d2b8)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x104151) (leaf 0x10a60d264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xdedb624c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xca58d240)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11fe3846e)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf45e13c0)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x168eca29a)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xbd5732e4)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x114621440)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14685c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd5da4246)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12c6514a0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x12f8ae)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1857032aa)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 7 4 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 28 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023fc788ef)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x132834)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdc5b1360)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13466127c)) (leaf 0x2023e45c879)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc6d8630a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x11de34466)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xf1ddc3b6)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x161ebc296)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x11c888)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13583a)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe6dc6250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x148e8a288)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x123896)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12964b494)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef25c)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x19e23c4580f) (leaf 0x17def42a6)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [128, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 31 3 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 71 [69, 103, 7] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb4d622c2)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xea15429845) (leaf 0x10c611420)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13be704de)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xcdd94242)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a844)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x12d8aa)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15226444885) (leaf 0x16fed829e)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc057923a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11762726c)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xecdd2254)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x153ea028e)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13d8ca)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1308b0)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x158880)) (leaf 0x1722dc4c897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 1 3 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 39 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 4 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1e23a4688c9)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x105e04262)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xdb5af35c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x13365f27c)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xc4581300)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x138840)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf0dda3b2)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x15e6b5294)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0xb956b2d4)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110619268)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xe55c3250)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x145e84286)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd259d338)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x128649490)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x12e8ac)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x17a6ed2a4)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 12 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(prev h 2 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 15 2 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 42 6 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11a884)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x133836)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13a66d280)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x121812)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x121e3c272)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf55e33c4)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x16c6d129c)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbe57523a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x115623444)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x150e9a28c)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x124898)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0xff5f725e)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x188f0a612)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0xb0559232)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xc214426811) (leaf 0x10960b264)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13f84e)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x120810)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11ee3646a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf35df258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1656c3298)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0xbbd702de)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11361f43c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe7dc838e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xfa1ec2e83d) (leaf 0x1458da)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13c848)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0xfc5f125c)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x181efc2a8)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 0 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 28 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 62 [61, 46, 30] (by decide)),(pinD h 44 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xb6d662ca)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x10d613424)) (leaf 0x10f1dd))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe1dbc24e)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x142854)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x122814)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x124e42482)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xf7de825a)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x19226448889) (leaf 0x1736df2a0)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x11e88c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13783e)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xee5d5254)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x1488e0)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd95ab248)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13065927a)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x102dfe260)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x13a25442815) (leaf 0x2b5)) (leaf 0x1722d4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 26 5 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 14 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 74 [78, 66, 10] (by decide)),(start h 2 (by decide))⟩,(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35fc6b88d75182e35e46b7895d1b0e257c4a38d85126624646c08885112e360c45388b71195361e4a6894b0f6e23ba6c2c94d129624843de89229b0735c46ba8c171ade25344a589191236241c48488fb11ca36044428897114e22dc46388bf11820334219875a9b032424483894d129621f443f80cf086a1d6a6bfcd771afe25226bbc93b1a8e24f26bfcd7f1af235f449b89391242248c6bb88c911d2303448c8d7b920e1eec4844c0d981a23fa6bbc923124222fc3d888c09afb35e46be88ce9af335e46b788b89af335e460b88a89af335d46bc88989aff35c46bf4d759ae235d44434d719ae2350c4394d719ae235046b6885d10be215442b8847106620b43c7882e9aff35fc6ba8d791afa35bc60b891f181a23fc48e8909120e221c44c88a91172233c47488c9119622fc46088b7114e225c442887d10fe034421c875a981b35f46b88d431aea35e460b8d6f193e30346b988cd10ba239c4398901110e238c44c88c9115222e26becd7d1ade22ea6becd7d182e22aa6becd791afa226a6bccd751af2222a6bacd751a8621d26bacd711aea218a6b8cd411ae221226a0c8411a82210a6b9cd7311dd35fe6bf8d6f182e35f46bc8d431aea240c48288ef193e239c60688cd117622ac44d888b10ea21846b9c8550f32215a606c8ef117e1ebc4604c9f91de23543d988d69aff35fc6bc8d7d1ade305c6a18d7111d623b446a88d7193e21d4445889b115622ec46688cf117e22e44548899110e21cc606884910ba027442a4c0d908230344214c9f9aea35c4430886310ae212464f88429aff35fc6b78c171afa35e46a18d751ae235b446888d3117e22ec455889b1112222c43e887510c2218c42a884b003a20b44194d799a8635e443b4d4390d6350c4364d7f9ade35fc45e4d6f915e35344584d7f982e35fc4564c17913e35144504d7f9afa35fc44e4d7d9afa35e4446888f10fa21dc4358c1710d935fe6bf8d7d112135fe6bf8d6f10f535fe6bf8d7310d135fe6bf8d7710a535fe6bf8d7b107d35fe6048c07105535f66b78d7910f135be6b98d6f10cd35ce6bb8d7310a135de6bd8d77107935ee6038c05105135e66b78d7510c935be6b98d6f109d35ce6bb8d73107535de6028c03104d35d66b78d71109935be6b98d6f107135ce6018c01104935c66b78d6d106d35be6008bff104535b65ff8bfd104135a66b48bc89ad72f1c6b4c771178935766ae8ab49acf35745594d659aba2ac26b1cd5d155d35866ae8aac9abf2aac6aec7691551356e00487e30015356600487e10015355e00487df0015355600287d9000d354e00287d7000d354600287d5000d353e00487bf0015353600287ab000d352e00087a50005352600087a30005351e00087a100053516000879f0005350e000879d000535060008795000534fe3b9876b0f0534f63b887690f0134ee3b587730efd34e63b487710ef934de350800a9a6b1a7c0054d338d3a002a698c69b001534be34c800a9a5b1a5c0054d2b8d2a002a694c6930015349e338800a9a4b19bc0054d238cda002a690c66b0015347e334800a9a3b199c0054d1b8cca002a68cc6630015345e330800a9a2b19740054d138cb6002a688c6590015343e32b800a9a1b19540054d0b8ca6002a684c00b0ca20022683c00b0c9e0022682c00b0c9a0022681c00b0c960022680c00b0c92002267fc00b0c8e002267ec635000d33ee319800699f318c40034cf78c5e001a67ac62d000d33ce315800699e318a40034cef8c4e001a676c613000d33ae308800699d3183c0034ce78c1a001a672c60b000d338e304800699c318140034cdf8c06001a66ec601000d336e00385ff0009336600385fd0009335e00385fb0009335600385f90009334e00385f70009334600385f50009333e2f28002999b13940014ccb89c6000a664c4e10005331e23a800a998b11cc0054cc388e2002a660c46f001532fe236800a997b11ac0054cbb88d2002a65cc467001532de2298002996b0f9c0034cb387ca001a658c3e3000d32be1f08006995b0f7c0034cab87ba001a654c3d90005329e00183d7000132961e2800299470ec40014ca1875e000a64fc3ad0005327617f800899370bf40044c9985f6002264bc2f90011325617b800899270bd40044c9185e60022647c2e500113236171800899170b840044c8985be0022643c2db0011321616c800899070b5c0044c8185aa002263fc2d3001131f600482d1001531ee00482cf001531e600482cd001531de13f800498eb09f40024c7384f60012638c279000931be13b800498db09d40024c6b84e60012634c2710009319e126800498cb092c0024c6384920012630c2470009317e122800498bb090c0024c5b8482001262cc23f0009315e11d800498ab08e40024c53846e0012628c2350009313e1198004989b08c40024c4b845e0012624c005045a001a623c0050456001a622c0050452001a621c2190001310610b8000987f08540004c3d82aa000261dc103001130e60808008986f03fc0044c3581fa0022619c0fb001130c60728000985f038c0004c2d80e60012615c071000930a60378004984f01b40024c2580d60012611c069000930860338004983f01940024c1d80c6001260dc0610001306602f8000982f01340004c1580960002609c049000130460238000981f01140004c0d805e) (q (ReplayFast.packedGroup 6 0x3cfe3b1816102f53cf677886db0dba19d479dc6a51a7d3ce6106876e9e6f1b8440786dc9b3b1d842a48d9c9e6b049469e4f33889e1d6a798c0231e5f01dc796c0811a713cae795834f0eed3cae3988775069a1d92793cf270f1a369a794ce1d063a1c9a793c759183e30a40124f2581be1d6a791c7631e32140c0b087649e43188477f4f1f9de23b6c7044f1d8bd61dba78dc0b30f1202da78cc1790ec53c5e2bb85730ec61d940b081789e2b11fc3ae4c1d8ec6308460e81789e2711fc2694f11831e1d9271ece3d0ee93c3e277875e9e1b1dbc0f3820c9e17360c02d8f099da21dba783c4ef0b3d3c160cd829506cd3c0e3b7821d1e03076c1064eff8d121c7a77ec0d50eb53bee03e80751a713be63b184f70b0a14c277bc03901613bd60fa876c9de71d6c22687ef089d3bc635d86b31a7d3bbe18b85149ddb05dc3b14eeb8842109c3bd4e29892638a2774c3c707921dea773c4ef0b293b966c6851c9dc71d641e685a507453b863ba838d032e0d0c76fc36f0fa60db276ec197071a06840e74edb8d821ae469f4ed98d161a347694ed78ec606c47624ed58356068474784f70ec93b4e0a3875c9da31d7c35684ef09a53b3e3af86a7096e1352766c6eb0a293a763ba82871d393b2e1fe84850a393b26310826f0ed93b1e28184f71d153b160ba87629cd71a2c735875c9d871d643c98ebe9d830dc43ba4ebf804e1d6275bceb716993ad675a8b969d7b3adc5a74ebb9d6e2d4275cceb517313ade5a48d5316953ad65c98d5917293ace3b181a702e93ac63ba834b032e0db2757ce8d1a7613ec28e4e47896e391a756c77505060db463982c69d570a8414182c69d53069c3b181a7034206ac3b284f70a5d395672a8b609d4f39545b14ea59caa2d92751cb71055e2dca750c56f0ae615d43b18777063a05d274fc28d04793a761a0836a9d371dd4141838b06820dc274cc75b1d1a34ec21184489d2f355c16e4e958eea08f41b68c771a713a4e3b3875707161ddc27a8e918ae61672747c5670ec93a361f784011a753a2e0be87629d1318ec3ba829d0edd3a1e6a8831504793a163af84d309ba34b47234e8383f21db2740c1490eb939fe21580cb0ec939f63b3845d0b2939ee3758e7986ce1dd273bc74f0eae1dd43bb8e7586860daa739c25f04aa34e2738c56f0b3939be35686d90bd239b6132876c9cd71a2c34681489cd337bc38f8d190cfe34fa733c25b04a634e2732c7670e9e398e2bb859c9cc30db43ba4e5f8dd639761b487749cb7135c3af4e598ebe12e426b4e578932048c3b14e5596ba35545af4e538ece03d40e54c978702325c1c24e518db61b6468e8d291a7d393e31b86391a7539363ae8107021e3662725c5510a3139263a387769c8f12c469f4e4589ee146a721c72310321c7a720c4f70a3538fe02a804f0ef131463ba8c511c7b0c541b34e35983a38d462882c099ef1ddc3a18cf70e9138ee6468d3c9c73186c30b8d3a9c6f00e41de87589c6b0b0c1608c6318d234e2719c75d05e200fc0a24e31858e1f441614ce999d234ea717c4f9197e14c2716c76309f212742984e2b8ec6187430c8d3b09f610142974e29892e34fa713c40f0a5d389633e86871a7d388e2a5853d0ece06743b14e21833a06bc6d54e1f839a1f140e54e1d8df61bcc3b183250eed386e1e084a29c330b0470bc29505221d6c70ac3d30edd384e24584791a7d384614982c49c1f0d1439887769c1b12343af4e0b8e5a1cd4704c3870eed381e6ac8d3c9c0b09641288d389c071aec33a86e09c030e143bb4dff8ec6124c27c85309bfb1abc3af4dfb87f214526fcc763023605ea6fbc76701de16526fac0f101e637ce2ca87669be31d4c07887669bdf1c9440a87229bdb07ec3b64deb8dd61d826f4cbfb181530366068b289bcf30345934de5981a2c926f1cc0d164535266a489f29bc335244f84ddf9a9227ba6eecd4913d9376e6a489ea9bb335244f44d7f9afe26026c0cd8112d9375e6c0896a9bab36044b44dd39b02259a6e8cd8112c935de6bb89469b9f35dc4a24dcd9aee250a6e5cd77128137266bb893e9afb35f449a4dc79afa24ca6bccd79122d37166bc89149aeb35d44704dc39aea237a6c7cd8f118937066c788c29adf35bc45a4dbf9ade22ca60bcc17114936f660b88a29ae335c444a4d899b12220a6ddcd891101350e6a188709b73350c4374d419a82211a6dbcd41108935b66b688349b6b35b44194db397fa207a6d8c7730a0936be3b883509b5b1dc41934dab8b3a1d9a6d4c52302f5369e01687589b4b13dc6d1831d0ec5368e27b85031b4305ec3b14d9f8ec2367623f85149b371d840d381a10ec61d9427b85189b3305343ae4d978d0e1c9a6cac5e70d861b8a62cc2c118b20b126c9c495093634fa6c8c76d03b608740fa4c0d963e352c5904d4993ca35244f34d7d9af2246c6be8c0c9b17024c04a87631a7210446a88d3a9af335d46bc8d8a9afb35e46be88e89aeb363c6ba88c69af335d46bc88ca9b1f22fc4608d8d80fe1d6c1ff80830eb1362e47288fb11fa327c46f4d759aea35bc45b4d759aea305c4534d759ae235d444b4d719b1235c44424d8990fa21fc6c1cd830eb60f543af4d8380ba1d641e8875e9aff36046bf896e9b0325846a789629aff35fc6be8d7912ba252c6c38d8111fe239c47488d51192026c45f4d819aee) (ReplayFast.packedGroup 6 0x42de2eb876ca16b17443b650a59a664292859c221043a1b64340876ca1631d6c14d8f48a15f1b9c33f8726999b333435e877a9c1f00dc0584f2b9e56383c3b250ad9c6e0eec7ab8758a15702240488d38a15335443034c6998d231c47c150a78d861b143bd50a59a4240ba851c75d0a7238a425450a18ec20fd42a68d9ea13f13dc7914d419a82216a80cd01913f1427680c89faa13740644fe50999492293284bca49149d42565248a4aa12729c453a509194e229da847ca7114e5405e80b8a84a11b405c543508ba02e2a0a80ad0151685404e8098b6aa02340445c7500fa01e2e7a806d00d174d3f3e7e78bcea01340245eb500ba0162f92844d01913fd421e80c8a00a10b292452850839492294a840ca4914a941fe5388a78a0fb29c453d507b94e229f283cd017151141de80b8a8aa0eb40545a25073a02a2d1a838d01316d941be8098b6ea0db40445c8506ba01e2e82834d00d1751419e80c8a02a0cb405c5465063a0162f9a6c0cd8112fd41867e78bd0a0bf40245ec4d7f9afe266282ec7531f85386e3ae854d1c35416e25d84b31a7d4166184830b1a79415e2d586ab0cbd41561cf839b0ef5414e3ad82890186036a828c5ef2059413e27786d8a09b36341fe80b1209700d43ac5049890a1d62823c3bb07861d64822c07b0161410e3ae868b208313d4251503f8de21c9a81ec75f1aee135c65d9028a077088c3af86d91f2219d47b450398de21dda81bc4ed0db140d66908d3ea067069c3bb5031833a068c3bb87630de21d1a817ccbf1a7d40b607a82c0a05713e428e50299a6634fa813c777204b0d0c3b24caf995a32bc747502389ee1472810c1db0edd407e21184291a7540761d38758a037360c1e583d31e061d626e3c1a90b121d8a6bec341070936d66c18f689adb1d8428e88070a2d361e3ac80230f0a00a26bbc4d30ebd350e3af84b109b536260638d389b0b09940584d739ae623da6bfcd7f1b0336046c28d751b1e35bc60b8d711b12350c6a0885b10aa35dc4ac894b1b86028446a4d859b0a35e46bb89591b0e23da6c2cd7712b6373c4ac8d85125d35ce6b98c9f1b8623e26b9cd731a82216c6a18d891ae2305c6b78d8f193e236a6a0cd411ada36cc40e881b1b6a20b43c3882e9aef35dc6be8dc51212241c6e389210f76248a80cc75f13ee13cc4fa5017a02e1d9480c87671502068c53f5017a02e1ddc540858714fd40665408f6114fd405e5408f5d14fd405659f8d511681404e809875b16d20a5c5b3501396d23a245b350119716355c5c6500f973a1a345cd500d9746356c5d2500ba0161d943ba8be31c1e2f82805cbe31e562f82804cbd31c3a2f52803c75d0d223e12675c72119d61752650cca519421dea802cdeb06cd400e1dd848509453ffe3ad80d901aa1ea47ff50018d121b8a7ffc2c1058a31646278c751a713ff60148791004d3fee3ae84e91eed3fe655b85a715713fde5648acb0b8616dc3bd4ff5811a023c3bc4ff388fe128a7f8c6f10e493fbe3b68d3b1c721c8467585d29fdb01dc0408f809fd700d47bc4fe99ed63b4a7f3c76318c631840b94fe58a5e1d8a7f1c765085e14047474fdd9fba1d7a7f0c75b1b060f3c77e8fdf80f61d627eec4e91e253f6e14680811d0d3f4e3b2856f1fa53f6601a8f1b18c63cb27ebc4fd02c21d8a7eac51d0ec13f2e5f98bf49fa303040638e049f7b3ef46998d2d1e3a1b747e887670eea065c3b284b70ebd3f46277875e9f7b34cc6968f1d0dba3ef43ad8fd11f961d7a7e9c4f71d1d3f4607c84610ecd3f3e5e58deb17993dbe27b8f6e9f9b06443b24fcb9a6634d425b84f309de1d943b38fa903a53ef60798d331a5a3c7436e87750ebe13cc2778fbd0ecd3f26088810d0ef13f1e08981211a793c761108f1c9f8b3e7c133871e9f3f0e4c7cf4fc38d161b827d3cfa70eed3f061bd87769f7f17a43714fbd872e072a7ddc983093226127dcc68d0dc13ede3c880d89f6b0a443ba4fb38ede178c40685e09f630a141478d389f5f099401f80b09f5b0e8c3ac4fab8eb63e3415e80da9f5306840ce81a30eee1d8c7d3c6f11f413e963808fa09bdb07dc3c68dec9f47350c6c44fa18e921dda7cfc26305813e7655b85b115713e6e153824f05913e663ad87651ee6036c0c681930696308469c4f979f260a0c1468f811a723e5612782c29f270b1416082571f013e4636e82231e6e1db27c7c405081634ea7c6c24f04ae3dca7c5c74b0eed3e263b0859d0aae14727c3c5e30edd3d6e3a287769ec33d847ad4f858eba12041dd84a29def1d747bb8ef709453e0e3b7820f0f26084a7c0c2a1054a34e27bfc7630a621fdc2944eab87163aaa7bec0f51ef73d5c7338f799e5a02440594f778eba0f0434884a29eeb03bc14a80da9ee702fc0618d389ee317a433b86e49edf1d8c2b785370a613db63b2818d185606427b5c11b021e34f27b4c4d709a634cc7094f678d5e3d961b587749e5b3c6c05887a71e593d8e0b0851c9ec306bc2ba87649ebf117414a8efc9ebb06ac0d887671eb715e43b14f598dda34fa7abc08900ee02e27aac7670722069c0e64f538e9a1bbc3944f518b6616ec7754f4f819239fc69c4c158ede083460a82129e9b045408c87789e97140428b4f498eb6035c3d680d89e8f1d641d587e707493d1601a807701693d0e37188010db53d06095813705b9))) (q (q (ReplayFast.packedGroup 6 0x3dd26b9cd731f9d35066a08d70a29735048a54d759a8235d28a6cd412299421e6a090869b7b35046de508d9a82423275bcd411d6d3a9e6a08ea69d4b350475250139a82404a75acd411d693ae66a08eb8a01f3504807506b9a8241aa6e9cd411ba540366a0900c9f9f35047e74fa39a823e8a830cd4120c135ce6a08d72a29f35048a74dc39a82370a8adc6c90be5456636484c2a2af1cdc31f5155836e0c428a9c2b7056945461aa83529af30d541834d759aea35e28a6cd751221453e6ba914e9b87370c8a6514b9b86452a7d1cfa312194186830890c9ae335c4486514f9f46244a8a6d0611225452e6b889129ae735c46b95063a0c62fba8a4d06317d935a65dc8d689b832eec6e04c1797723702836d06d176141ce8398c169b1f363c60b5147a0e62dea8a2cd8f16f530365848c0c9bb32c246ec5143960e37626d9cadd15e141ee56e8af29abb35745635067a0ce2b1a840d08120f541e684090789d7b3af483c4db9942a28aa834ca15145935264e58d489aff35fc4d94dcf9afe26c26e2cdc51b9d35e66bc90689f473e8c4794d719ae223ca830cd7120c136ee5f88bf49b6f20b46db4d6f905e36da82fc82f20bd40468088baea0eb41d46b74c17a0ea2df26dfd07516ed405680a8b749adf40545bc4d719ae2236a6bacd711ae93e8e6b88fa2a0c72f7c831500b97ba402a6b4cbc31ad137065e08d689ad72efc6b5506d970a41b2839cb3720e5363e59a9072981b2c746064dd9963630326f3cb191bcd427658b8de69bcb2c546f2509b962637926f1cb111bc542265878de2a10f421c5674dbd9b7a2afa843cdbd157535765538d5ca0cf2a946ae4d679546359a847caa11acd359654f8d64a02f2a746b24d639536358a6b0ca991ac542368468d609abf2a546b04dbd9b7a357a846cdbd152d41ee537907aa0f329b483d507d94d641f283bca6920f941fe533907ea0cb299483f509194c64242849ca6121213ade75b9092a11729748494dbd9b7a422a75bcdbd14bd420652390809d7b291484050839486420a75dca412105421651f90849cab28f484250979476425a84cca39212d3a9e7539098a12b28d484c4dbd9b7a4252753ca371b7b36f450c4ea5943a36f66de8a08a02736f45064d4993c635226f0c9e11bc141c64ef8de09bbf27746ef506f93b6377a6eec9d91bb9376e4eb8ddc9d6b3ad46ed501993a6376a6decdbd20313ad64ea8dbd9b7a26e275cc9bd1b7b36f44cf500f934636f66de8986a0d7262c6decdbd12e9374e6de89789baf255c6eb4dd592aa3752806d00d1ba537464a88dd29b7b36f46e8500d9b7a254a6e7c9311b9d41a64978dce9b9b24b46e64dcb925637327e7cfcf1b9537264938dca9b7b36f46e44fcf925236f66de890a9ae736f44874d759aea35ca6e1cdc31ae536f66de88f0a0c323d46decdbd11b13e8e6de88dc9a8335047d14de997ee37a2804cbf91bd136de40d8db6a0bf20746db4d699ad2417a6b5cd6b201135a66b490609ad735ac7e7506da0da41a2808d011201941b6836906aa0234044807506da0da3ae2808d0111d6941b65c4906ca0232e1c8085073a0e641ba83ad07520e1405680a9012a0e741cc7525075a0ea3a9a80ad0151ca941ce8398b5aa0eb41d45ac5015a02a2d5a839d0731d7541d683a8ebca02b405475b5073967a41ca83acb3b20e9405659c90149abf2a4c6af507ba0f6419283ed07d20ed41fe83f9078a12342448465093a126405a845d08b14b6423a84aca33212935266a490669bc337848434ddf9bbe42226eecddd2135376e6ed909ca03340644e88dd89ba3253c6e84dc9924a37226b8cd711b1d36f66de8dc09ae335c46b74dbd9b7a36fa6b8cd71182d36f66de88931b7621646dc4db79b6e36cc418514187820f0c6c680b09f133e243b34eaf9d5e1d8282bc48f20ad3d7e2328f5e9eeb3dd43ad4fab857e3eaa7b4cf690ebd3a4e1cb8e929c571fec71550ad878242b27f0c3d31fc13f6e12c8fdaa09b0fd48265031834240c2823c3c1208d3c1678287749e83355c7a04f179ec23c5a765cecb0ec1328673887669d3f354474f4e419c821d827fecffd0eb133266648ca0a27f16743b34edd9dba1d9a761cec31b4d325e64b8776a27b064c3b2513b9a9e041289cc1890ec944de0b98762a26b0e043bb51338ad61d92898c59b0ecd44be26d875ea25b13643af512b89aa1d7a894c4d70ebd449e2cc8766a24b165c3b351238ac61d92890c5650ec9447e0fb876ca23b1d0c3bb511b8e821dda88cc44d0eb5445e0148758a22b052c3ae5113828a1d72888c52b0ec5443e2b48764a21b14cc3b1510b8a621d8a884c52d0ec5441e28d8760a20b14643b0510388921d6a880c5e10edd43fe6a683e89b17022c6c550fd9ab219ca87dcd530c2943e62ea876c9a8f351c07350f787061dda87ac18b0ec943ce1c487769b5b38746d650f18bb21db2877cd570cbd43b61d28758a1d707343b350e983a21d9a873c4a90eb943960e58766a1c7073c3b350e186de1dd286fc4ab0eb94376251875ca1b712943ae50d989ba1d7a86bc44b0eb54356223875aa1a70eac3ac50d187521d62867c0d90eb5433628b8760a19714543b050c9894e1d72863c0db0eb5431606e875aa187354411e50c184261dba85fc2110edd42f60158758a177008c3ac4d459a8a0f6a85cc5d30ed9) (ReplayFast.packedGroup 6 0x11941cb875f09de39946d58763035e3f3c3ac8fb71e16061c7af8d8d201e432c7ea86e7231e35c43ad834b201e021405f81871e1613bc1a4829518aa45cc3568cc3225d463e27787f90eba3ddc821868b0eda10648c78f029ae31db430f86891ae21c843568e1d0e7a1dbc7a18f1d1e7207a47b58fe7226e31741644d718c3e35c28c7c7210d5a1cf482e4fcf872e1fe43af84ef06861ddc732876308ba1d6c14a8e771b5606bc7e7918f06ae0d248bb84651e560fe47b19165233a1dbc80e8d8300b601640298d7721b21aac8ba913d01a246343b68f47198a447a8c6c6a50d561ddc14a8f8d043a463479e8ef11a7e1b4c37687211f1610647cd8fad1ee6077474f518d9a9e33147b8918d03ba43b28bac77702a2416c0a784b31ab219d437686bb1e7a447c69e87211f163c743b682ef03b209ac77a9175059140763fc9165072e13bc732876308ba1d6c14a8e771b5606bc231846508b23d7c8678c550eda187c1dc86891ae23bfc3908d0f0e7a447c7a18f1d0bce3ce482a80210b5a40728cec3cf1da1316e3218c5a98ab3e343b1876f043a0b2479c8c5503b23dcc7b58fe6a337319c74551658eba0edc8214f7185de0ba469e4fd1976a1b1c5d9518d9e8e434c0208ef49c1b204c36d51879f3e1db28bbd17708fe1d7a8bbd1770eba461c17683131c1a119422e875f091211e43ac8fb7231a1dbc1818e9583d23a5a8c6c75b09de1d4c3ae8d570d5a463478e8e950eda1a2436c4e9598ee1d6418983931aae0a54131803b03c2466479e8ffd0eee30a41528eb5201e354474a518d8ea60e4c8c68c77052a3cac7cf82c1058a1db41998fd11c0a1a242f48fd3184630ac3728f191de23f028c3d1771aae1d74706845d0eb60a543fc84650ea6461c3af848908f213bc3ac8fb718ee3dc46c1805b0ede1ab48c68e5b0eca12dc70991650eda00ec17781e120763ff477a8c591852095c69c518d852a0d0c3bb8ef1231a3dd67c68f749ee313bc7b85199858e1f3416251878ea645dc6ab875d08ba1d6c3fc838b0eee1d7c244847909de3cf43ac9193223e3c747db87650eda3e3401d82ef1fc7078477a4eb98c3a3ae27b8cfb718ee1d4c22e875b052a1fe42328f5f1ffe307c042900f1e3a45cc3b686890c3e3944390519387160e5c8c78776a2f317a43b74f759f220b0288fc61f223d3ede22e875b052a11947db8f74a31f15cc8c751778eba11743ad829508ca45dc8638efd22f21d7c6c184ef08ba1d6c244875900b61dbc3568e5b091611e41c98c771c1a0a54231846508b23cac8c98f1d232a1ddc19f83430eca460472c8e131ab234f47b88fe3230e38146158c292275461e3b1831d072631dc163837b054a461c69c8e87003e1d4c73586d89fc70d0c3b2839318ee11743ad82950ff2119479590271fa613dc7f18fd10862030475a8d511d0e3e3c69d81df0dfa1db429a8677232f429436f4f719ee23dac61f8763058e3f447e951958ea23bc436e51938d5a396c1c982951f3e0b0462c876d04d609642f48f730eca460425a8e130cee1b7c68f8ccd23230ecc85c4f7198223f247b580bd1fa61d8a8c7c74f1b5545468a881b4a2f3119422e875b052a45dc77e8d83218e1d743fc91790ea61d7c24484ef0eb2016c3b786ad1cb6463c160903b1f7a1db470991658d12187c8b28f70a31f1ab4135918f22ce384a8c7c6ad1cb6460469987651f1a46363b686890bd21b928c5cf6b230d46267288726a30f30ac61191369f9301547e48d3d023e045c71f51858dda19ec39051838b7e16d43bd51818d4e12dc72d517f8cf645f637b87229f5712dc69f500d8eca3cac813900ca2f345e4277875ea2f30e2c3bb8751072e11743ad829508ca431c63b8efd0ff236ac73291610ae61d8c7b58765035e061c05f917900b61d7c3b7847909163cf43568ef11e3a17a47dc876d1f5600ec1648ef51fce45ee0ef8d38a2f31d64244875e98b7190469d51778ebe13bc22e875b0ebe12243ac829508ca1e448678c77201e021403c848b08f21d743fc8f2b22ee0e4c7028eb5058e1ddc15387511de2316c7ad517788ba1d6c3af84890eb20a542328791219e31dc807808500f2122c23c875d0ff245cc3b6861f0ea61a24390911f1ffe3c74728511f8d121c841c587771ae21bb479d4c5ba2c2409c2b987630eca3dac71081871fce0b1c62d8c5d226d45ce3ad82950076093c3a991730eee3bc479e8f1d05820b241ac8c5f1e061ab42f48fb9223d45ce3f291729ae30e5c6b88daa989f313c69c517580660aac1588778a2d72bdc2ed8af4a2872b6c56b914322d545ce7c082c6a2e319d48b7c6ed0e4d45b633a86ed0e5545ae5768ae916062bfc84e9169a1362ccc59891471b7e2e0c83650278ade15dc81351678cea1b848b2cd1d0e41458e7788776a2c30cfc1a4915f8eee45762b987649ae31a2479b873d0e413f3e2bd8571204d403627b910e9ae70d0c3bb8ef11f41374e01d8758a0d71bc4813500f80f2021469c4eb98c3234ea75acf811c0a0b1a809cae315f93a965718af89abf2af45664d63957a2b4a75bceb71ac5422e8458d5ea12f286c84b50959436425280cd01914153a9e4d089baa11b26844e04dbd92ee26226e8c977131d37266e48dd0a10f421c6de908d1d6f3adc7538ea520263ad475c900f20d6374c6b9900ca0af1a0482b4f7588ba)) (q (ReplayFast.packedGroup 6 0x4aae1fa853b22094aa62c3857321d54a9e3ad901f22314a9610e8f1d216945466188c7322a206ca951c4b5095e1dea950c05b05363bf2936cd83079e49b477e529f9c3a1bc47044e3b8eee1bc488e51e58eda0eec8f24c9b993638ea94ec76522422014891529b8b5243ba94ccf8f1a761be47544dc583c6169c3b64d7b95ee177457a4d7f9c821d8a854c5a121513a9691e8ea4a38f066c8e387609b9f36046e7899d133635fc4c187c1130935d691d8d75124624846bd8dc4a47b2c2c91e8b0ca52f2d4c1358b54a4472eb46fe8baa9b0336048dad1b50eb2488c3ae8973021625c28dac75f12e612444b8522392e2488c4b9523b90ae48ec3b691b50eba0f0c42a523b90ae010c42a4d7f932a35fa6e2d14d1b8947368e6923b0ed94a563788deea22b44543cd8d98a5271bbc39052918eea3cac14d8f64a51f00fc13280baa35723548d588d6a51b1dd479590e0a5172adc0f18ab8a513480c6d04c119dfa304486352878eea0a6c73c528582a21d92941c56f0b3d4a0619c871ea29f3a9c80c4dc39b86327c8a7527f98463c6293ec75924f7076c85d4d939b26439a93cc21d05260b0293bc3c10ed93f3e7e78776a4eb24242178906996332c465a8e8ea4e71d94723910ea4e3477c8854ec99d9202c2937c72710221c92936c29b0edd371e7ae8dc6a4d71a34344876d23ae00fc0b38ed2a4d33b2416380b718e642aa933c75f22561ff489452658a8a498e37b8720a4c31404882525f879612246bb523585da48d2913c75d244e439a92ed0cd0ffe441292dd0a521cd337e66f8ce5203d496682c8e08a4af16bc8774eaf8ec23a347578cdf219548a6914875ca28f2b6c5768b03213a37645999147228641b45608b831ac236fc8498b312132426c50f8aff141e2ba46ed8ad5137e2b2c56485c1237548a623f9228a4ab38d405951d99df24762929cacb0f962b22928cab703d62ae2927c7d1058d493684a908aa497069c8715249833a438a923c4771fa949162a790caa48724242158906a3a7424c4df91d3213149065078a1ea3a7474c50f523f91aa024c46b523d95ee1f3c57a523b956e16b455c52398b5643ba91bcaf715ea080c0fe8778a46b0b9c69e5233a4663d6a8c7d18f0ec948ce68e8e48a4630c7c78c522f930a364c4c1522d834e1d8a915cd1d1df148a63ae8539214638a4913c7ed21bd48968498b311ac2426c5608b0115a22b926c5c40f1b15488e241875ea443381c82d521f9dfa1eec070521d9de21b8290dc47f0ebd48660d08776a42f17a490350498eba38dc01b904921b9485657b820115e9484e85580b6a423160c378910aa41f42ac759520d8ec642ac78c920b864634e2904c5612251481e149876ea40b1bc42a28726a407364c6ad8e56a2d3358c5758b05213a357c5738b0122d148068fa805b23ff12243ac51fd8cea1b8a82bcd5720ad47ee33a86f70e4d47e638f88090e5147de01f8e73016142fe64a90bea3eb360c6bb51f3a1ce429489751f1a1ae132c89151ef8cfa1c828f6c6ef203d47ae3768728a3d31a443b64dc79b8e1dda8efc49f23bd479e57b81ff15e947962d690b4a3c7318478c4ce98eee3a3c8908cc31f9d33e667c8ce8a3c32dc45b982a3054e34e28efc49d1a7d3d4e30b8f52a3bb2ed482c8bb2a3b702dc8eb8f210ed947660d08764a3af02dc3cb80b8a3ab10b42128d3aa3a7376c50751d1843a0b228e7cc172291473655b81dd1571472e3b38f5d0722438a79fcda31e7e1d928e4c75b1ee6431a8e3c3f50eb530be6178778a38b12fc25e8d3e9bdb37b43b651c38eb60f2c1f990d4a3831db41e583d30eb21dbc8dfc03b1b2146be34591aea37b1ddc7ae91349e2f3c8c78b8f5d0eed46ee4db905b13693fa63c581091fd146e63ad901f1e6546de3ad901f1de546d642a804110ad46ce5028fd7140d46c65da8edb176546be3468689222600fc3b651ad930a04744c151ab8132025c69c4f359e3a1b6272bce571e693eae8978d431f5546a637386870e3d469e3ae867d0e42349487351a5921203144834f019e021dba62acc550ec136be65e8cb92215383670686e099d332b46745151a2a236ba8d1cf1d043a468636c919f8d121db2888ccc1222143b67b58ec49f371bc47f2511f9f1e1be47f24cc58ebe1a9c25b9128a2eb19ec8ba518d8cfa439c6928722a2eb1a1469f501da04e36aa8b2cef109fe1d9262acc5509de1d7a7dbc76d0cf61c8469190b8a26f1b9c34285a321dd45de77886e29f4b1b447d24c5598aa0d648bb845d0eb60a542328dfd0ea644bc6bb8d831ebe3ffc6c68fbd1e3a1b7436c8d170cfe34fc6618d6c98ab31541c9917708ba1d6c14a87f9226e1d647858f5f1cf63eda89bcc55072645dc22e875b052a1fe41fc8eef1cf13f9e3ae868f1c353f163518d3ea2e72dc462d8b7298ab31548b94e779ed61d8a8c7cd3f09fe12c4887517388ba1d6c14a91731cf645dc3fc918f0ff21d4c22e875b052a45cc73d8d710eda1d7c73b876522ee11948ce876f043a0b047ff826b1f8a360c68c867f1d09346638f8d190e4945ce73b87650ff2464c277875e9f9f34fc7788fce98ab13bc3af4e7788ba1d6c14a8e771cf645dc3fc8c55231f1d64785918e98ab0fe48654d718c3e3bfa8c7cf5f1f6f36348654fcf8dda3e8273bc3430eee11743ad82951cee0d2c1a491770ff2) (ReplayFast.packedGroup 6 0x3a040b280b8a743478c164539f89d2154c6d54fc58d763bc47e2867f0db14d7e3bb8dbb1fa2473a694cd291a56446a777ceef0ee93a26744935f0eb5333633b8ccca73b356c8ef539b9c9e43529ccc2ed1ed54e5e3af83d31da149c69388762a72b3a249c9ce17052a43529c8cdfd0d5a4e1c3b7538f95c2494c56f538d8d1e1db29c5c6d91a2e1b729c4cf6b1d154a1e6fe92869f373e6c77e53878eea0a4473c53858eea4ab43e9928ca7074d742c68c4b9b8e438a666c4b5254633342f386dea6fb13bc3af4c6f98de37049be8c4b01614e063ae90dd26ff4dcc27a90e4a6fb370462e5375a6ea1d8a9bdc6bd0bce1b6a9bccf2b06963a3c8afc3410696457a9bbc0b101720224733537588223f929b9c4f30ebd4dc670b875ea6df1d94723901f2266202c891526d879649b29b6ce472255492e1c6924aa6d7110477e53698eea4ab47309367868649ca782c775072e3c129b2c6890db1317605c8c5d263947a601a80371b8247a43ae53638eea31549b14e739eae39ca9b1c77508ba1d6c1cb82951cc1370601a8e3721b9451e7fc9146a02340446e04d819b0226ba95ecd81135935d66ba92bc9b17235446b923f1b161d8a9b0c48d0ec14d7e14f8774a6bb03bc3ad846101ee1d9a675c61719d545461bd91509f93013c7e4526da4da1d6a900c4f324013fa67f4875c9f4b1c247d24fab9f561d7a9add0230ec14afe01a92bea66f4cdc3bb5343a6861d6a773cee70ecd4a86950875aa5574aac3b05049807e4122908d2110ec5497e92f875e9e6b37f479a516d8e9a45b28c0d1810ebd46768ce875e9ff715547fd52c39bd64b0a88ad1150eb947d627991f4a6b33f5c7e6535785063d9463982c6a6ab1ba486553538bd61b7a9a8c6df102e1b629a7c4ff21993f163548fc49b0b03d46c24d5f95ca2b9c6af8ae0a69b2f6c5f59148a69709a41358e42a6930a0c14690aaa44b15cc99e53198ece13d43a9913ea57f38dc01f8ee30ed937568a68dcb1baa4afc3b18a31247e39546a090651b92405c6e89319158626fc56a8ddb15d2283c5828a1f213a42649129072a66f06b499b50f3a1ee1f0c87953478ece13d49a2c5491be53fe69288ff90edd4d0e22e83f521a944c63b3856f22614d0634885530e3d4cfe09680b8a67b1ddc7ae8e0098bb02c462e80b8a6773d746d550eda1da1d8a99cc7611b1a01ec8ff90caa66f0c7470453359e2e4412992d3250eb5357e56f92531abd4cce1548778a5ab4b547d89323058a0a8470253318ec63e3c88450f9a1f2203485c527f985649fa7cdcd831aed44463b186f122223e6a6c4c0c11b114cbe6f3907316624cb684d8de5247a2bea995c6f50e414ca68d38faaa64f0c7419e4cb9997232fc8975325a18a1ee477e532385921f74160532198be37b298fc2a7263d3e6e7cd8762a63f0a8c62d8d4d1a7137ee2448dfaa3c7318c8f14ee78ea63b9a8dfd1bf0ed9470e3ad845d2385485e36c921724754c766118d38a63709941605319934a269c4cd91ad1b79499e3af926725da44aa886cd13197234fa676d10b19da443298bc729100e1c827e7c7770e9a3f3a674cce90e9a1dda647cc8f191a382298ad0ab1ce602ca8a7ce3701653d3e484890724863d3c3b25091a126424452c909525e2453a73fc9091cfe241a989cb8120222eda988c7591ade006482f530f9baa4afa986c0eb01ee435a985ca590302295a984c59301ee438a983c1eb0eb14c162dc90faa5e326dc25c89b4a0e72ccc8398dbf25e14bee97d8acaa6070fdc69d52f3a5ea4bcc73392d2a603309476152ffa4aa02c297ec76301ea3d5297dc5c115914be627f8d6ca5ef371c2c590eaa5eb0a0415082c4a5e734e4733828b05814b363b78c69259947363b0848907fa4bac40190caa4a349448e68758a5e32e0c83652ef930a477c4c152ed891a12248259112a08b00d482252eb8ec212241fe90cca5d300d48ff52e38ec24b8c69f51b3940a281c8d985030ec94b9e27c9106a5cb12e40a98764a5c7384c970c4ff220d3d6e3b286f90dee407c723929ca46748cc8148f5aa5bf13b43af52dd984e368296dcacb0b7a2b2296cd18f214a349488d52d78ec613dc88652d584a24b4e15282c2a5a33e0416152cf85263bf2966c28105894b2e3b292c98ade15cc3b1831d0eed32b686a8cad1e654b1e72790d6993730d464d52c5806e42ac05d52c38d1a0cdc38f52c1806e3de26ebc7670aa637ca6a4cf5d034e44c2843c775067e0c04760523b8bde0b028b4c2a1058d4a5e78e82c0a447488c94b9168a287488c94b9142a28f4a5c9119146a0eb4a5c83a51b5a36a48ec8434dcf9b9e35226a0d23b1a81452e91d914a9f4748ec7d15061a47641826e1d23b1b8537468da8dd09aeb35d46eb514da47645326c7d2971b1d3ade8da923b1d6d41ce94b90729b7b46d46de506da44641b2808d2232021451694b91449b7f4a5c6df5015a52e405295fd1b512f54af68da897c9b0336044cb4fc18ea61d341638fc121c54aee6318c731df54ae62a99042a56f1d3479e52078bde17a490382c0995b32b467a8d3aa56b1d8429c84f71d954ace70e832f0e4138de71b80410eb938867ae87770aee15cc3b18e210ec94ac67238764a167088485990a50db94abe3af84f3225d4ab66f58f2b1cc1389e71387629d5b1dd41cb8eac9bff153c3b186f11bfd)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc27ded3fb16654b566ba8990a85b37ac8834f0f8fea3c3c3af86ad1bea1dd41c98295230e3dd63af8d8327ca345a787c7f507ea36343ba82951dfa37d43af4fc9977a4d7a6fac0f10ece13bc6fa52dd959617145645427960a509a876c76306260c548768f6b25ba34e2621d35d18aa438a72cc107021234f2a01cedb0dbd3f8e12e8fe29af335e4113540792124694a034c85872e1dd29dfcdeb1cc13c9e3ac8c291e4d3f8e0ef8e86a7c70fe43ac87f507ea36349f18775052a3f8c1cb80f1277e3bf486381d51b063c2c9b98cbb0a1a144c64287531a2e35c494b876d04d63e3473491810ec9321614a8397277e360c7ee875d0ebe3c2c24593611976396c0789187232a1ddc68b858f1eca3984642831528061d9472c8e471ab2310c70e831d2216465e68d91969a2f1b7468b86d89fc74f8c3a98fe298871ddc7048e01188632441568f811f9234f400b8c2b22754f3669e8f6b002e058c89d4fe38eea0a547f193bf27c60fe43ac87f507ea36349e68f0f1b063c2c3af84790a2613bc7738d711bee396c20b876d218e39a469991811eea1d92787c77527c61fd46c68f5f1e1e37ca9e6c775052a3f8c9df93e307f21d643fa83f51b1a4f346c18f0b0ebe122c23c84ef1bee36ac6f98e5b230e50b496a876525923c7c36e52d58eee0a548639053017e500c70292d5062a3a1c7de837303be384c79a86770ed950b614a918709de11e42459194a79b1dd414a83f51b1a03b477e4fe38eea4f8c7f1838b0eee1d443fa8f0f1be93f8e1c587770ea20e4c14a83f90eb21fd41fa8d8d1dfa431c6c18f0b0ebe4d8423f848b08f2144c35684ef0eba465495e8d71232639947018f1d0d1a1db43b2876300763e347f193cca8071ddc05f94029a2f345c7b453e3a7c61d9c1cb8774a7c71d9c07590e29fe73fcc3ae4c859cc232147b25143a6c243343fa9106a03b40743b35073a7f62b6c56b8aef16064274606907322862cc49c793e2a8570c746d05041a0821d7276cd3e71db13cee3558f3aa337466c6d0542995a2509e572932fa7f64cba722ce450ec14be697c8760a84b098c13590b8a8473c7474482c0a84335d4a0a91b31ff24fec4c889a9138641bc5088a231caa452c6e5930f131a26944df8ddb141e287c84c907f202e2b0c3b28a59234a424c6a08d611b922b046de8ad71d4e2ba480c8b05212a30348458d6315ca4cbe580932e9f633e547d88f929f2b0a947ca52bd8dc232ec7784f9d9c8e16fc9514dcf9b0227346e74d819aea36044c88f9d0ec64af48d6899a9f3b35d46c08991257a49467dd899ca36746cc3b04ff99ff21db49288f9d0edd507e245941d8dce432aa0dc38b1f024662a0cd1131c9a48d273ac775071639d2a0bc21b043e1de26bacd75282b25349ae894aa827452c6e58dcd124246946a0517ba2f642ea945c76108fe3902920d3fb0ec246cc50b89bf1bbe28445118e5520ca405c5619143158235848498ea7213237749204f9d9f3a4a2c3ac52ab8ec213dc95554119d2a34f2a07c29501c150366f590e0a0571d8423b902aa8171d9427b901f1d1d50266b7801b20bd501e2188764a80b2734837525395b62bb45778adf24a62b52989cdbf202a2e0c989540381863e0469c831b1c01386e3ae868f09da11fc70d53bb9c2e4eea8bccdfd060245e436c5259a4b21dda983c5ad260d500698f82c4a7ff0f2c9fec48f1aed32ee6bb8cbb22514fee5968f1d1655313e60e8c4e9c0f416c0a88e06a4cb1d743af847f0d1613b493290a30d4a3eaa9fcc75d0ebe11fc69690a2a7ef439c6608fd4a7eb43940ea84e91b8e167a9f9c6e721dd4fc67be876298af315c85580b2a7df03d46c183d3079e385c9ee8758a7db103405d53eb8ec642ac87650bfa17e3ce2656d1291aee344c7235361a6c21d7a9e3c75b21aa4f1c7794ce1a1aa338465652678ebe4dcc26684c5099e499a9f4c5e924760a443b753e78d121a2c3b6803f0eb94f969b984ef21c94f8e568909b15d62bfa6c9cd930eb94dc69b88ec0a7c30d0c9efc19721c14f763ad807b03363bf29edce891e3a4c8a9ecc5731e0d49269248766a3b3069c8ec53d789de167a722c5371c89474e3b28a5725e2474a9eac5011a754f4e2ef876ea533069c94c876299fb1d947238cfd24e54f46135861f0eda0e5c14893b6a79f3d0c36c87390d5649ca9e6c6890eda384c2448d5b0eb23dac01d8e6aa4fb07ac85d4dd39ba649f29b3cf2b26cd40fe3a6903ea07306740d090390ec53b269ae84191c6e3b229e5cd331a5e443a854ce4f21513b8e71b803527561d642448ee29ddb1d8c74587c31dd93c4612993b2a78303b49e080b69847308c78853c99a6a44ca9e3c639203d44de3589136a78b1d8c6d08f6b1cae439a696cd771a5a43629e1d35d01ea37ca67eccfd22654f063ad8295218e4c7416353bf9bfa3d929dec68b0e4d4eee744829526854c7663a8c6326394ee6723900ca76f087416053b584d60b1a9d9c38b054a0b1a9d8c1af1eba1d8c2c48776a3d31d8c8558f189e2b00d478a91e89bf737ec3b051879e3a17a48c353af84d241127e3c03501614ba614a82910eb61dbc9d592e9257d4e769ce8fc6a75b1dd41a082831cc14eae1fe80350eb143e687c876ca64f09a499353a98a863282969c0ed274a3ec412992d2a74f096c86153a5858a0b0412d8f80a747) (ReplayFast.packedGroup 6 0x518c1cb8766a8c7518c3af54218eda1ddc2b98a590aee28c46c09071286a26743ae8763235a4b544d489c320de50dc5148ebb20ee423ca188f0f247e23bc3b29413282a26344d289bf1bb650fc5128e5520ca405ca19925320d23af48338adf1b661a245ed90090e7a1cfc98b8b7317d609ac9af8a17209a248ca1054638eea13bca3183970a9636aaa31c4ef0eda1dd46c680ed072e0e2ca308f370eee17a435986bb0ae6152c773876f1c261d9421f81991f35518634486d8a8bf10c489151c9832a47228c5ca5925aa26a4a1c9071286a41a475e90670eca3c3c4779413282a26344d289c5280a50dc5148ebb20ee423ca1891a51a8237246de908d1bb650fc5128e5520ca405ca198adb20f61b9c9a68a172376462a7f7d1d7011247da76ac0eb0ecd3ec69199120a317508460b54579ec215cc78c815f0ec931de3b3819b21c93e6e14d8f9aa8a744dc3b75451850a45a26fad01921294b3e6de8e2121293736a0a8dcb1b9a248c9218d40a137426ca1754599b9236f2787c3f90eb23c3c3b7805b07ea3634a2c8775238e4b3aa2cc3f90eb23c3c3b7805b0fea0fd46c694590eee1dd414d8df50ebd51661fc87591e1e1dbc02d87f507ea3634a2c945128a55166a2c876718ee0fe43ac8f0f0ede016c3fa83f51b1a1dd414d945703321d7c3b28ee709de4d7420b84151942464c862918b03b63c0c10e8dfd1f623b54614803b2179462e1fa8d8d218a1fd43b2875f09de464c3b783f90eb20fec1f6876d1ae21a247fd8deb0a2614443739317210e3874a2e8ec11e56462c78e8fef1f6e10c47239122a3171d8c3b78f0d1e720b147c081e9231551766fe91671f55516e6b8876d0ede016c1498f02a8b31d4c3b354558dce390263bc3f90eb23c3c3b7805b07ea363463b92cf18ee066c3ba4c7798ee1fd4a2a94578ece3d846d584ef0ebd51563a9876698ef0fe43ac8f0f0ede016c1fa8d8d0eea31dc8e392ce98ef3c3c3b7877507f21d6402d87f507ea363463b945128a73b9c3af4c778ece1d4c14d805b03321d7c3b28ee709de4d746d58ca1218a0e4c6fa92c918ee1ddc93f83931d6a3814743c1e71d0d3fee3ae847f1ff54d669ac8764a8a34d74a2852cf81e24b3aa28c2931df95126263929ca2bb1ccc94e4df58ece13bc3a88df51b564c948ae52158992448a63ecb0d0ede31f490a91dd2891513e0f490baa88f3a9c6b09019287a425456b908b288d30de3af9373186e4abaa26cc37225d512e14a81991ce951268398c16a88f2bbca2152e79a7e384c9735137891644daa22c75920be35bc00780150ef1510e6b18aeb1abe36e65828db8a81350243ac511f8ec6447c69d5441a36635826dccc0d265d30de3f890d8a80f501c69d4c35986a30dc7e64dd5a11250ea96bcfe51a4a4b5a987d065228e474e80b9432a38b26dc8e289b4a8531db456f8ff7285149064848d89120d50a65749428a84f00340089333855a4cca911d2231ac64e3c5759426a6fb376ca1f4d239a4642da970c47725c131de63a8c7726793e1e6b0943c9a8b0efc6a25425a80e241a710cea720313c3e7878775238e1d9c3a98f0f0eea1d7c35691c70ece13bc0cc8765052a0fe43fa83f51b1a37d46f98dab082e10547108513284a1b9c8b38faaa84b37ac2b9877707161d7c35684ef230e4b247fe833d0e221b9c37294251a3e3eaa710c75f09de1ab476a85730eee0e2c710914326c2122c23c8f871cd235c48c0876d1b064df48624f878ae61ddc1c5918725923e1c1ad8ffd067a098c3b686890db13ff634686d89f0f15cc3bb838b230e4b2478f86dca28744bc2ab91069dab1d7c3ae8ff308fe1a0c33c8faaa0231d8c7c786fd1fc940566b18aeb1abe2bfc9968afb285e42246df943b170640545c09010a7c738a4256537d8eb200ec79391992176077c7c05011977a4042787c3f90eb21fd41fa83fb07da3634787937d01e21dd414a839725423bf4863875f1b061ab4789875d27c606840d387650ec613dc94c84311daa4ab46798cfb22863e1c7d991011e3a1db40f18fb1007630a47fe53e38eee1d343bb937d0eea1d7c6c683f501e20a5477e8d8327c61d94920848b0ebe1ab41cb93e51cb6380c7235241a6fa1dd43af86ad1b1a0fd407882951dfa0e5c1fc87591e1647d487252b1a55a3f3a9f1d37d0eea1d7c3568d8d07ea03c414a8efd1b06431c1cb93e327ca345a7bacd772302384a9becf0f0ece1d4c3b38f610fea4df46d553e38bd24a5c7c6876c990b2ed460b4f139e261d7a787cf0f0e9a37c43a987770ece0e448714f0f8fea1d7c6fa8f0f0ece32148714f0f9b1a0fd43ba82950fea1d7c6fa8efd1b06431c3568f0f27c60fe43ac8c551e1613bc7738513091644a46428d710eda3dd494b826b1f1a459c9584f1389da3c4a787cf0f1be23c3c3ba83930ea6438a7fccff9248146ce8d991d29abf3fe46af5415a82a4c3a9fdd1b3282a3fe49fd8dd4a12346cc84852239ff24fec9115147a3664fec8a351b5a36650547fc91b49b9350546e44d5d9ff235726c7d3fb1b1d3ade8d994151d6d358e7fc8d62a28b4fec8a250679ff2419a80cd1b32031373e6e791b31b7141a68d98dcf20d150fe8d98a0ea87b3fe4560543ba7f62cba6c0cd81138d35d66ba8992a87336044e45437a3662842a1ad1b3142550ce7fc8ac2a8633fe4562542fa7f6)) (q (ReplayFast.packedGroup 6 0x3f02a2bd4570ec5404666b9010a6e30e5c9b850a999a242a2656ccad0ebd4f663a893d8a6af4d5c3ba4feba6ba3faa7afcf5f0ec14ea69d48766a1630f2c8585131a2621d9a970d2e10ec1507ea0f8760a68b4d143b34eef9dde1d829cfd39f0ecd4f861c693e0a6f719dc9bd524ba4961d9a984c75526113b369b08ecca8c337f41824f999e3a17c262fd37302b5416e744863c9e4f3c7411252b9a5721d72a25d44b0ee9307e60f8f26a1e743cc3bb53859bd64e12959c755256540167449004a627287c4d29312a6432dc498f8b729cbf3a2472f543f95da494c57050cfa19e1ca26eecddd287d44969ae80eb22493e36149821d264547be37691eea13b42747de508fa11e50c2867c73b0dc536e65728db8a8333934a0c92351fd13d7e29d9022a80f1504a035061a63a02eaa03c5770b3d49d64839275280d5106a20943c993f51647534dbda116425480c8ea71b7a37247d1cfa3193e41827e6c7770e5a516e3bb85831f4d48f67f0876e9fe314f47f85231812248c28f5c67523d549163b0847f24894c566838fcea0a71dd41cb9052a3ef47dc01f8fef00ea4c52606c07d2155414e3af87550ece13bc8294dd99bb2303491e8b02a7bb1dbc58693dca8c742942b64cb7a2e650a2858cd83079e42c43b751f7988a311c03e91f6a82734d469f50538ece414c2aa9413196e1d7ca318761282a332ca3287751bee39f4a0f87631ec215cc3b282950332380ca2d8c551f9a11e42449089232a3bc43ac876d1e3a3ee401d8f5f0f2202148678f731f1a4c841644f5f8eda1d940cc82950ebe3d7c8638d831f1a44a41648ded1dea416c62f81df1f313f363b2875f1ec644bc82d8fcc9cc7398c3b35313937e4df2844cef11e6d4cb66b18d5f15d62c0457d932d211250bca1d9312a0a71d9c65b875f0ec251942b9876519964d74a0a854b2826518c3ba8199052a516c829876f28c23f843b68d771f5e12247ef50538eea0a540cc87670ebe1d84a328f6119964d743b1854b2346414c3ac848924be39747b18f9b22be01d477d8e672741516e3b0941f0eba11fc3458fc327ee3bc2a09d41307261dd272fd31f0591504e3ba8767282615546fe8cb70ebe518c3b08ccb28ca15cc3b28295033231543568e5d1cbe516c3ac4e638a7e398aa0ac7670a6e398a9a7ce13269d504e3ba839311de1d9c65b87610ebe51942b987650a9639943b1923f282650546ba8a8f1462285c6e78a591d7a419c3ba81991ec237dca31941f17b6381c5f58dfd201227345de86a50d5a4d7c3b78b0d05362dfc8298759091239747ea8f6306ae0d241a58f2b200e1d744ce91ad13522634a1c89a520e22714a1a906f144e50dc75d8a2320ee395484790652862405ca198adb20f636a403a807d1df6399c85591e12336478c0598f6b026604a4164803f1d2e08143b68adf15ea4c3a6d4c7590ebe49b47f7937721b21db471b8cc31f5a3cf469f85c92309401e3b0854b0ebe518c3ac84891faa0a6c3b1941f0d16401c6d4807500fa3bec73390ab233604d40594da98d161d643af926d1fde4ddc86c876d1c6e04d466184ad1f5a36a479e85c92565401e3b084890a96507c821900727ee38dc3b68ef11a7e099410e86ed059202c47c582a71df5414e03d805b1e2a038405880bf0186399a703c38b0ee939763ba87670ebe1d84a328489283e3d848658d6d233a37ac3b7829b1cba37f41818301225e155c3b28e0726b132de3bb838b0ee946ee8ee8d4f2361511e3b0847925f1518ea318f0f0ec14a4e30c9292a38b1d9452b91c52126511a9fdd3fb182d518ea318774a2df34fc712916ea8c70e5ca3151d7a092475c058825f2155518e1c9876101da1d54a3191bb087e4d1a8ddc76723761d54a3185530ebe13a46d5857b0afa375c65b8d8d0d161d7c23f84e90332414c2a98295218e3bf405f8d831e16399c86c8d771a5a1d6405886ab1c6e4124256876d214a32fc7a18d3f1952179c86891849ac337246b08dbd287a462e7538ad71be932de3b287750ec2518c2a78e9298d72c2c6358cb6a59f3724967527b806e49ea8ddc77707161dd2a31d4630ec1376e3b78b0d246e41caa02c985273a260a8d2c98d124645346e5cdcb2829498e33d9262a64b43c43f390b8a7bb479c83952398d0a48e262ec03518b9325664a8af4996f2bd48394df59bea510aa30c6ad0bd25182a33c7e51cb944c62a19130a8c71d543ba839301da518c3ba8d8d0ebe1ab4400876f0536519c3ac805b196e4f7499287670eca152c8c94cb7887e0e5c665c7670a9637caa33c77528c61d7c4009467033606643b387650a96464a6facdf52115519e3ba9467072e1d9aa33c775072e1d74787877528c6519c3af86ab0d4a1ab43b787e90a9620046c6926d21b2332c1fe92a11246100c1f889cd201223bc4ce8a8f1be632dc5bf838b23263ebc5de87771b761d9452c876d15be3f448b98577234a414c3448763146245349bb923f235a372c71b8d4125aa50546e489a9131a36f4a1c89a5211a41c44e294051bb650d4a1b943f1452289475d8e5520ee41948479017286250cc92991bb0d9e179c2f690d11dfe46148c550d18b92171c8689055199234fc37690fca3771db43448777177a3cf47a18d0723765082a33c77528c61d7c400839728cb1d9c2a58daaa8c73c3c3ae94631b1a03b47d754638eea) (ReplayFast.packedGroup 6 0x3a443bb8f1128a23beca26919d1f121d647878fc6a8bf1d8405b909f1e1e35b2a17c75d26c212243ac8f1501763a048558f6b03da4e9a8f2c0ed24821d842a58df30eea0a543af81990eca3a443bb8f1120a6514477d82c11942478ca3282c708fe1a2c25690dd23ca37f489791a31f121dbc787942f216f41143ac51e58ec6047434587610eea1d7c23f8f611e3a06643b290530a960a540768ec11e560ddc76b8da32156441c6b693a70dce3c3c82691f7208a1db43ac91e507e216b48ce8e39216e1dbc69382091c8e517c86251e39c6e106c05852418ebe13bc92053b98eca498c9dc524184ca1db412d826b29121dd40cc876520a61d842a58a8f1be651946508e9124820d748f1875d24a648943448de8a44b1ddc7b08e09244a324415093eaa4a737f4181946f0edd478e3af854b235211fca2e52418eee1d8c129825b1d36399c77d90ab248149fe3b1854b0d2211fc8568de9095a437408e8ed6a483099456f87750332295c50b8dcf139a1d943af92f11b02289c83c906714623aec83b908f1b662fac5ed8fcb22921ddc75187631ec21db4129825b248209ac3b0854b052a03b45bf94350d121b9c6f48ed724fe427c8f1875d133a46b496a89c320de288c72a906523a6494c6ec8bbd1cde1dbc586933f124643146c1805b0eb212246b690d91d0a3c3c25892fb11de46c49fd533f8eba1d843ba81990eca3d8484f875f08ba10fc99f92ed1fa9478e344854b08fe42b4821811d095952263a987750ebe522427783370d1a03b414a905304d20b0478e81990eca1d842a58df328ca32847488f610eee51448f18ec11bfa1b628f1c775052a03b47888efb067e13bc19b83310d1a3c741348775052a03b48f18f430d5a1dbca39876d208e1d74176923527d6353c9d38f3b260e347c85b8ec921e1411e277868d0ec2152c23f9047208612b491a8d211a9e3ceaa44c7530eea1d7ca448deb062a0cb427780ed0eea1d7c0cc876504d21d842a58f0b0ec6414c14a94651d223d843bb8f1128a232fc8559486a9131dd482981990ebe1d84134876509de5194964833ca90f3c3c84f9104a90b427ca3f5483883642e29b5cd8326d551d66f5877503321d943af87611e1e51d46fd87630eb242ac01a80baa57702cc95d80b0a90319d4709547f9bd64412a3ec7750336375c3af547b862637ac19f83431ed61d946d29104a8f337ac86554219f7250847b8547782c63bb2a3acdeb1f3551c6a388c16a8e708747cf5471a28a36fc5c14c95992a451aa37c5e926c944061db83c10eb21db401e8d90a8db26fca2c89a69b3b37ac6ce544da89a1d7aa03c751280d513e3ac8109289d3ece7d9946d22014bb6976875ca67f4cfc76b53a1a742441a707c26d1c1d3a2e3b190ab1e46441a750cea11d163d8c3b2546d83c61db2a35c12d26ed51a61a1900ca59f411c86e4c9fa132425c51890191f76327a785c761251613dc720875d1e1644126bdcd81144e3aec83b8dd1138641bc5118e5520ca359c6e78ebd1aba474c56d907b1b9226944df937d143e42648498f8715ae41cc57794431af6422c97792cea48f13fc92354219a9e3bc287ec03501714156964909ea1a3347c9924ca988ee4fda65fcefb24253c2e3b08d8d1e1e1fa47e38758a3c71a3478e86d89f7f3bc47df4eb79aca3adc8395157a2ae18928cdd14515fe2e0c84d8dbe9b533d840e08daaa02f360c6bb50238a6e408a918d2310ec540a666190289edf3dbc3b1519d89124672926ccc3219935a63b791e7161a4df45128e5520fa423c6d98a1f2132419484891d31f0e494c9ee8ad7160635a484e901924994c96992876ca00f1d742a4848507764102637c7591e4a31bc77e535f9fae1d928bdc09f1e45307e60f917a9c0f00fc05853a18fd244127cdc4f72209348e33d8d22a0934f9c82450418eba1a3c8204e5da0ae422263ec2c1058e3c747c091950eed44b636e875f1e7a36be7bf8daf225950de6fe8f649e4f10ec6c44d79a3463ffa92bc48f24ad5186a308d791e4d50d63a98efe983f307c0705009a2923f2a6f4ce1d25921c827e4cfc91bd13f2e7e58de89b7736ec6f4517d8cfa45f298fd31f058547f669f8ef123f94cb612d931ea82732eca09524da49a4cb29a0d3410ed937a66f48755201150ce4e19438a86326346ba543b851237961a08e60a027404c6f2500ba116402c84e943a9dab4f942778ed4a50f4a1c356876e9eff3bc48528cc31efd50be24083cf1aed3ef63af83d31a1935ae9968d6b2016418a838c4451aed37866fe8e789bc713bc9414ea59a720c8c89a526d8ebe49b49f28d769bab37f47b24d8f9be6167c6e38d8ea0eb4f9c8894d0d9a1a1d7a6afc33f06824faa6ebc4e91bad358e6b18d5e9a1b35dc8948d0d1c8d3e767ce85b51c8d48de91b90149beb3a9c6fa8c169b1f03ac0ea4de59bca363c5c190751baa3a946f1543ba65a35aa836c1e7274d49ee93d87589b1f363c8365145a28a41b26f1cde3287550e6a1c8de09b033604838543da87241c26bacd75135537466ba89a8a5ab4b544d44dc99b92374275bceb72879379e6f38fbc9bcb3794a174d679ace50c26b2cd65286537866f09434a0e341c4a1a4ddf9bbe50da837d06f286d36263ad8d89218d4da66f59368a6534ca43af4c7998f231f2935d26b0eb94f069e0875aa533154494c4fc18eaa))) (q (q (ReplayFast.packedGroup 6 0x3fbc9bb876d006a4f9c3ac934b0912415c90390d9220e330c79e4f298ec2152c3ae847f1e5238dc95c52b38ec609ac12d8e67256642aca2b4f2981da4ce49a080b09b1311f497c4c0d81623034059534184d609a41329340a8771d842a58775052a03b41c5943b0d1a1d7c6c492c304d60b0478e8f291bfa413a794cf290ec21dd46c48deb0ebe0e2c821854b052a3d94a25901d28d21d942628e449e5303b43b0854b28763624961826b0ebe37ac99c868d0ec63ca496784ef23c54b3e076877507161d842a5943b1b124b0c13594510ebe37ac99c868d0eba4b3c6eb84e90eda10748eb4d898ebe50ec34687750716410c14a80ed1cf236246fe82c11e3a413aa1dc7750716410c3b0854b052a03b43af943b1bd64ce493f82c1273e1d9473a93a99bfa3c743b090430a961dd414a80ed1dce13bc9b58d16a73f4e7c3af84ef27514e7e0768775071649fc14a82c10ec21d7c821939f0eca39d46fe92791bfa3c7476a9364a73f03b43b0854b0eea0a54788875f287649fc1c59451273e1d743b18cbf058237ac99c904321da3d946fe924124f31db493c876f1daa3f8481d52419bfa37ac77f861f1f8e1d64244926c997f37ac99c8775062a32fc8558dfb209602ea876d39f0eba1d8c0768775052a0e2c93f9451058e1d842a5875f287637ac99c8f1120860cfc1bd837721da49046f9936b18aa3fbc7e392690eda1d6438f8d1909121a14742539f8eea0e2c076829524fe0b1c15682c1187e1d842a5875f287637ac99c90431bae11fc274939f1b3a1a2c8838f611e1e10fc77e8c1118323d348139437202d3d363b18f29016238dc7f98f4d1e7d49fe3b0854b287637ac135826904ca1c7c344876ca8771d7c3ba829501da3c441c590431cc239e4a1d83431df61d946c482c124fe50bc27793a8a85f1dd41c5942f052a398419f943b1cf203b43b091e50ec550be3ba82951cf237f427791a2a3cb37f42a5876f1fc24794a178d76a4ff37f48218775052a03b43b08dd708fe13a49b58d769b131dd414a9043071639841a1876501da3c44a1d8efb067e3cac73c87610a9609ac12d82651cce36243b68763215649fc3ae925319423dac1908eed1d8a3b5c61585031a923a3c21b90c6a4a713bc929527f89d249fc9cf52699bd63f1c934875906323dac6d193a0a263368c8834d898eea0a540768f1120861d8479583431fa61d946c484372261410e3a9877503321d943af904309de4ea2821c77503321d943af87610a96410c3bb84ef1d21410e3b180ed0eea0a54829904328be1a343af87610a963c44a288efb1cde1d74a448deb25863ca427791e38a9637cca32841d1ec202c47e381330eb23cfc2449106a9131d7c27787631cde26743ae8775052a03b4788904320a6514477d82c11e3a0b1ca2f868d29121d7c3b0854b1be651948f186d91e6a1a943568ec10ede0cfc1bb83791f1a2ecc7db841d24d23f1c9d38759091251327dbc76d1df61a343ba82950ec242d47db93071c264e9c78b4e6f8eea0a540768f112086414ca288efb28be1a340cc87650ebe1d842a5947d08fe13a49cf91e31ec243740a1813726ee3c3c20e8d6d1bd2368a821c7530ebe13bc8214ca18ec60224a3bc7631a7a3daca3b5043a0861d74a4487610a96517c346826b0e42387438f86e72586094c12d877503321d94829875f28ca32847488f610eee39bc78b8e9b068231fc9124f178ec63d8407687611df642ac78b8ec51faa04cc78793769cdf1ddc3ae8e1d04d61d842a592c304b61a343ba829501da11e4244875900f63c547378e510ede3c74843805b25ea513c9f550438ec2152ca2f94890eea06643b2875f09d24e7c6508e910eee1d8c3af84e90ec211fc2a5868d04d61c8470e871f0dce4b0c12d905301da410c09b8ed7011242ac9698f351d35410e3af84e904ca1db41359043265242b46fe9480a8bf1d4ca2f52cf8ec2152c3ae847f09d21a4496754819d36399aa2fc77503321d943b0854b24823284a2f8762a48313bc3af545f81da1dd414a905328be0b0478e82c7187e1d842a5875f248237ac99c948903321d946f994651d22478c7b0877728a20ab4a40875d28ea51e488391431e1e13fc2ab91f7208a43643b6875924de0e846918f3aa8eb1d743b0854b0ebe37ac99c936109121d6478a8fc701763a04a3a808f022a314c71f90baa90311fc34584ad21ba441c794811d1b45517ea4487610a9649046f5826b0e3e0994344876ca4831d7c2779240a3cb13bc3af524181da1dd414a905324820b040cc87650ebe1d842a58ca11d221d8c3bb8f1128a23bec8f2875d28be37f48d1876f290244bc6bb8f89079e3c3c85b54819bfa3c74a178d5b29021b62a2fc77503321d943af87610a9632843b191e50eba26740769241052a414c74887771e22514477d94651ec20b1c760837906ee45845d9942f28be42ac9d3944d8ec2152c3ba81990eca1d7c650876301da414c748877728a251947b082951e223bec1608df328be42ac6a88a8f14ae285c4e692f11b02289c5188ebb20ee423c6e7907920ce46b496a89c320de288c72a906523a62b6c83d91e317d652245ed8fcb22923a8c5bf944d0ede2c347c691a303ca08143b68adf177a1aac7b58af50d124c1c60b8da3261e33ac6b689a524ea41348d2544d8ec203b42a587750ebe06643b2829520a6) (ReplayFast.packedGroup 6 0x3fb47d185511d3e5164a0f8207190e077c4d38b0b0eda2b7c64a94609d672ef40ac815726e61d8c8d689210eb6065c3b29243229a372c4c6875f25e2295c4e68a170ec23a8c5bf81a714623acc6be8e67209a511c6de899d134a46cc7c393ff05520ab47638c17176a2ecc8d883091aae122c7b593a29d8f28c450b89cd229a372ca1889c320de288c72a906523a62b5c6c08a271d7641dc8478dcf1d7a419c56d907b287e1d7c3b08ea316fe1d8ca21908b212a406475394591f463b1ca228f2321df12246b653ff858e0d7c7004ec78ebe3a8c5bf9349011a023c9d282c71bb630fc356925f288936f63b0813108fe4e8e79f8d6c9afb0a846be4eb3977a295c5188a170eca4bc46c08a271d7641dc8478dcf1d7a419c3b191ad248645346e59431138641bc5118e5520ca474c56d907b287e26343b081a7183a02247918f191d66049c098812d133a4e8c4d283f50aa246cca23941f1ada3e1c8d8848915ae305c9888dbd2885488e3b1875521e20c74134833c98f71d9c3aa8df10eea066c8714ccf8b523e748874fb58eaa37f476051cf86823bce1438ec0a1e31a343aa8763235a28c43a987671522069c878876f161a3bcc09c8141027a04bc0ab81590ebe27345de899d16fe1d3496a8ea30eea2fac7708fcb287a1d9452b906925e23af44e1906720de28a475d9077211e473c871819b0eb624843b08a172486288c8a68e551b9641944c691d3134a2b6ca1f91b320f637647c38ad71f6a333c5ed914918f6305c839922315ee2bd484581fd0406425480c8ea728b23e8ca04848907fa35b47fa8ec698f731ec3b0875f26e62ed45d991bb0d9a0c3424593ff0dce47d43ac90ef03d630ee3ac8763222e30ec0098ff51dd9333e66787609f6b1d4c3b38ef30eea1d8c0d38755239e438c3b0819b12421d6c878876f1dc21d943a68fcb1f6a2fac0a0899d177a27343af812f26e62a448d692351ee22f6c3b68adf229246ac60b8bb51766477436686c10d72355c7098faaa357295c51892d5287a1d9497889c320de28a475d9077211e285c5118e5520ca474ca1f9243229a372c4c689a523663e1c56b8ae9160a41a475e906715b641ec6ec87610ede1dd41488fb51d462dfc586868d0ec641cc911932f27ba2bdc8458ae5212a2b4480c8ac925f64b6c7538c8928b234f46ab8c7f1c8e3b0479591ab09fe3cfc79d8d3f06ee34c41628f1d0dbd46ae3b292430ec2448c214901f1d1a354437491ab220a35042a888eea39f1d4c07a87669de71d8c3a98767034e1d5407a90eaa1e31d8c3a98767034e2a443aa91ad1d4643c49b98141025e1d7c4e68bbd133a2dfc3a686ad0eea2fac7e580f521c63b740cd87650eb624843b08a1724864bc41e9925f1cb632ec6bb91810916384c8d88ef3209a471c19d88ef17b635848e74ef394ae28c496a943d0eea285c5138ebb20ee423c8348ebd20ce1d9497889c320de288c72a906523a62b6c83d943f1bb2066c490875b248645346e5898d134a46cc7c38ad7095e12d43a68fcb17d62dfc5de8ea30eaa3bcc96e8bdb2292305ca21908b212a406475394591f464c4452b8a3125aa50f45138ebb20ee423c8348ebd20ce1d9497889c320de288c72a906523a62b6c83d943f1bb2490c8a68dcb131a26948d98f8715ae2dfc7518763034e3584477845b08aa4b3c141828d2692482c76252cf96fe4b3c5748b05265e2b945689429159209940f7902ca5bb1d84386871728764412779c77503361d6c1e9874d1f962fac5bf8bbd1d461d547799395278e157496e8ad115d62c149678ae5265e305c8a48bdb0e1a1c5c88252cf95c22b7c0f981f1205943c63b187530ece069c3aa80f521d5333e386833b0e2e50ec8269104a04b1d6c3ba8fd5272a3bcc2ac90251d81358652b914d1b963744a1989c320de28a44c689a5137e4df4512908320ee423c834907920ce287c842906523a62b6c83d943f0ec628c491f91b31a82358268ad2e91fe54b9637c86170e4532ce16587b5058932ae6558cb322054b4673392d09edf3dbc3b254678eea519c73c531f851a4c7a981c3eb26054a1694292e4a58f1d6c80f92c6999b1db466684c72546343472385e71a2a1b7c66790f09a171dd41a193951cc13ed67da90869a37346c6bb90d91a5a342c8174e45a6ba51ca859c75f1aee44bc1e990b30edd4ffe9ff875ea8971ab4a374c6b988a31248f0828118d5413e148876e9a8b17b41e48d44a097412c3ae545788fe4bb2917c39901ea07529fed3fd0ebd49567d7803f24a94e3678e821d271a1b6a977d2ef245e1d8c8d6875ca5731d6401a80171d85488663a9138a5cb4b949105207810e02da7f7c2ad058d4a1625c9284a87f2b6ca1f542ba8561d8a758c2831d61493e1348f81071e493c97951278ece115c2be91269e53410c3b353a9a15e3bc26bcd3610e3e4b0c25091129fc3316c163543b89ee1d8c0d38da4a1ff140487f4c5589621db47ce91752649395e72b8f3ea0871d4c8214f6f8ec6391c37b8f6ea087414c821875f0ec2152c77384ef18aa37f43ba829501da50ec80b8d771fc211046bc876ea8771d7c3b0943b0eee13bc62a8dfd0eea0a54076848b08f21224778875900f64ea416082651e6e1db262ac7610ebe50ec3bb854b09de39943b194651dce410c3ba829501da414c7b28e7b18aa457c99c936b1e52)) (q (ReplayFast.packedGroup 6 0x79c7ed4ebd85223af49c34fad8f8e1d9275ec7c71d81488e5f58fc8a61743c43bb50ff8a961d82657ce891e5639826f2c775071a3792658c765196232bc87f52bf85e21db413493e89ffb0bc43b686ad0bd23ff287fd01f21fd357e0d38d5e9bc73c147944d498ea635243ac848907fa4bc4921914d0eea152c91f91ad1d46378c02092e9007e4afc73c8ec115be2c340c0930b2446069c07a8f051242285c6b6935b139a372c6e78a311b0250c475e8a2713863aec83790771446357472a90651ace36cc7d6902d058a02941bb8f229f5b490c8a689211b9626343ac84890a960ff49ad8a311ada14044e694472196285c3b683cb1f5a16ac86992f11e3a2ef49f384ef23623d0c63d8e8521b234b479e90a50d7a117422b845f0aba31547e584ad254623bc5bf91030e2638e49a6899d073a33c460b89a51b6e2bdc8d98eb6a44735243ac84890a960ff41e584ef1f1243626f1cd490eb212241fe83cb25e2490c8a68e9b0eea152c91f91ad1d46378c9118ff708ba36248118a8f208623bc9bb8b7f146224846e68d41142e507c6b690cb28622634a2c8dcf0a0250cc4e189a7144e26fc75d8ddf2102288c8338e5520fa423ca388291270e51f47608f1109de46c484d876d15be4c2c7c48e9128ca2c343448db320ca137c7e58f610ab2474c79d9103287e4bec6eb8dd915aa2ba4582909d177a3d0c68f93250e2638e49a68cf1182e2bdc8cd54718a961dbc84dc4ef0d5a3e2426f4ff78eea4f8452b92231a921d6424483fd0a961d948118a311d36378c22e8a1725e246b4477923f22963734a189433144e3aec83b89c3131a3c1449092431a8251644d389bf1bbe288c72a90651ace373c75e8d5d1ada14046c48591034e432ca0f8b7f26ee117c22b83cb1d46273486c8d2d2366157425a84af1aca440c56d943f1d1241ec6ec8ec11e224e5c8d8876f161a375ca3e876d15be31547fb8e390e262b546788ae915ee2ef479e8b0515fe3f2c84e909b28e24d32a3ec265043a49526ebce891e3a4f6c1628377189d488e6a4875907fa1dd49ca8ec106861d949118f0509de31ea911c4ef1995378e2a584ef278535262a58d4926ba03d47734d498ea600d474d87750a963acc7bd845d2776352473c8ec106860cfc3b28de3244611fc2748dd728fa167c34590251ada1dbc2818de9a7a237a49e28f3f03d23d02911cde30eea3a6c01a8f7b27763b041a18765067e39e42a5875308ba352475984ef24463b9c783876f1e0a070c9e88c7b2832507ca2391af1b06406c3b68689262e37a48bd8f3b1f56468c9768f0d1e7232046af517b9b0600d47268d591a3a34f4a278f3722f6134477251afa88e152c78384ef1e6615642ad91051ada44a437493611e76407c8d786f5262d378e3ba8e9b006a3dec9dd8ec106861d9422e87530a96378a759cd8d07ea4dda911c75309de1ab4911946f0ed9488e2a5875309de4f0c35680351d360f4c3ba82651ef24eec81d93229d7f1d9492192f11ac143c63a990f0981f303c75f50f18ec61d543b381a721e203d487150f18ece03d48784c7b8ebe1d843ad8489079635b486c855d1e653fa67f49112a1e32a443b1875521e21dd43b3819714ae28c450b89cd0ebe1d949788d81144e3aec83b908f1b9e3af483391ad034e31ec490875b248645346e59431138641bc5118e5520ca474c56d907b287e37644c687611d461d347e58b7f17d643ac9b9815702b22ef49118bdb22923acc1908c87189237d4a23944106be0dd419f835d06ee2ecc1629199182e1db456f914524be4c447d19459134e46cc7c38ad728862ba48458b05212a4cbc80c8ae51d4e2b444ce92fb0a9e11fca0f8faaa28b1d8c52b8a310eca4bc46c08a271d7641dc8478dcf1d7a419c8d6914d1b9650c44e1906f1446395483291d315b641eca1f8dd9131a3a8c3568f3b0ede2c3497d821b15aa2ba4582932f213a2b948a28ad117063e1c6df91b32136269457f899d15ee2bd409d820504063a5c7fa9476a8831d8c3b3875521e2069c63d875b0eea321c6248df515221d348758beb1f96488c5ed91491d660c843af8b7f12425104356904f1f6951069b98775032e295c5188a17139a1d7c3b292f10ec646b4921914d1b9650c44e1906f1446395483291d3131a1d8492f93111f4651644d3944118f137d63b08d8d238e4eac9bb4c7995ae2ef45188a17139a1d7c9788d81144e3aec83b908f1b9e3af48338adb20f650fc3b08ea3288e31e423f848b133a46c46fa4c79a6e61d8492f8759177a1d7c75187750ec635dc9578d6d07a64dc425c85030ede31e41818e591ed651dc69e8c252275355e78e9402990f1d8c3aa90f10ece2a440d38c7b0e9a1dd48758beb1f96488c5ed91491d660c840ac815726e6065c3b2875f0ec220543ad8c871cce0a841418e9b068232cc6fe90f31e3a310436f925f06121b0435c87591cb23da470980351b060f4c7d5876f1aae081c7b58c3b20b1321e3b1875521e21d9c54881a718f61d343ba90eb17d63f2c9118bdb22923acc1918bbd02b2055c9b9819714ae28c450b89cd0ebe1d949788d81144e3aec83b908f1b9e3af483391ad12421d6c921914d1b9650c44e1906f1446395483291d315b641ec4c687611d462dfc755904d1a720a349d282c7187e0ddc1bf82ad1d823ed45d9925f182e1d64a2280351e5a) (ReplayFast.packedGroup 6 0x1ddc9f78d170b1e164c7ed8d8d00f6020403b875b272a31f27edc7750eb200d4869876f1d5644a43af8fc701763c3c9dd82c71fde4c8c1548fdb18fa4c748558d4d184e30940438da7266638fc6098f33273644f42ae90111c8d3f6e3ba83151fb63f8c71e8f0703da324ca3050d39d561d6471882a51fda02ec7618c2521a634e29f7c48b08f246543bb847f0eba12243ac80350eea4d846c18e1727de0b1c3b78fed1fee493c05d8c251b4d46f63bb90f7237a0d0c9654e158ebe468c70a903a9f2b4bd47ca503d84d609948b3876d207a3cda752c0770eee3fb40408ea4a0bb36946d1877725921d442cf51f38eba1a2c8f9905ca50309ac94053819c6e04fc9c0536b834e06846e94d978dce365a637cbdb1f9148ae1cb87749ba7374c07594649e4b360c0708f2505363852707ce0f0eb1465e8cb8d3e9ba7374c3b087630eca14f4720922b20a61dd46e98deb0ebe31bc3b3819b250e4f948974c6f8ebe410c2779287225d48ae3b187610a7a414c3ba8dd30eca13dc915875f1c82391c7ea8f5f1bd619d46c68c6f20861d4c2779287250635dc14a936a98df36343af876703364a1c76a90e524da35dc8fa8c6e989715bc62587669beb12dca364e6d8bd239b46fa522b8ec6374c3b287610dce14f427b91069ebf3c3c7af4c6f888a31ba6e9c7611ba611fc3af4dd3a0a6374a9e5c7630eca13dc9e5922b1c25374e3b187650eba374c7ae94650ea61dd40cd8c4b224a1d8427b90e318ee1d7c9b9848b09121d6403d93ed0a7a20543a68777052a3c449d78deb1ce251fc8228faf04d631343b6917f1e4e4f2470953af8eea1d843b184f7250e398436f922b26cd4fb63ae87611eba51946e987630eca1d7c2448759006a01ec3ba819b189613dc29e87051fca09a49f693ae9ce314ec787947e9ebb1d943b187611eba1d9c73884ef0ebd3d763ba819b1ba644943b087630eca13dc6258f5d1b7e4f943af4dbf8ec21d7c23c8e131e764f2c36e4f5d8ec61d943ba819b1ba6312c3b084f71eba37f43af86ad09921dbc948910e9ebb1dd40cd912527164f943af4dd381d65192684cd031a124bba60fccff1a0a4bba75bcad71d6d34ae88793cb1a561b7a625c56f18953f363bb8ef11f9951463ac9451052a4ecc8078c1ea2a33bfc93186e71a7d4496794877501e20a548298f1d224a09ac1605125a0a637d4892876f0bd209943b64e119e1e0b1427b90e306f651fc73051258ebe1d84244875900b611fc3ae848b0ec61d9482991250ea63c7462c8e11033613dc9b090e31b8e454429e874d0eee4bd41bd900f1cc2487c6e98deb27921db48bf92e2a2a3066c82987630eca44943a990e31b8e1d8423f875d21ca055c24487591e3a384427b93af1e1e14eca3f8de31cc20c047959150a24b066c82991250eca1d8c3b084f71eba36fc3ae8e9726e61d7c2448759275e3c3c29d947f1a5e438c9b192829a5f371c24587650ec613dc787853b28fe3784370922b1c2634bc9394e978ec21d7c95f94569b7f1d8423f875e9ebb13dc8fc93170dce1bdc37887770ebe4da47ae856f21c533362648ccc99ab0fbc66a4d4589e23512997d32f0ec146be27791ae9d233a443b352838a864a0aa12ccd3284932c61488774a3ff03ac3b0847f23fe1d726d8c7630eca05846d84daf9b5e3bc26afcd5f0ec5315625b8c549af337ac6bc526b8d1649aa973d2e70ec1335666a8cb09f2f0e2c7cb4f279b1a3c9a82acf6120a947268e4875a99d733ac3b64d4588b635126becd7d0eed3fde7fb87589d7b3af43ba5247a48e1d82997c54b1f353a462778e90a83350643ae501199a24042941c4ef25054dc69b88774a153335485453d78a964f5a8a2c26b0c454dae9ae936aa02f37f480b52578d62495a6d4c7551b514a366f5928ca7c34f843ba5201a4021d82a12ccd7284951061358df5852a4a5a886cd212219449682991249ce31d9c2a58e70a24b1d8c3b291250ece203c3b6877501d637d2892c80f0eda1b5c36a87610a9615bc89287751beb0a541329296a457348491552519ba24944a184fdfa1623f7a643cd831cb539d63ba81971ce930e607a904ca49b1d8423c924d21b144563ae9115222630e47b85015a3ce4052976c54f0eb9327e9b9875b0ec2468c7ff9201a4021d7a8b7d01f19d141d63469074997b432c65e9104a5c3153c970916ea84b50948ea875aa8db1d74276847f21453c3e1fa8f0f0eb53eee72a90851462287c7dd946d26f94ef637893bca62737249898c9e9f2b3e5469c50c98eba43243f590e6a2f71d9c8d7c5551cf94c1637a861726094f269e48e8e9fdf03a47f74f078eaa3982611cc2718453d063ac93c59d563cb27d6cf211cd9470e3ad845d09de0f2c8e1925f1e6643647448dfd0aba3b0473c8fad0ee9410e3ba819b208540966f58ec09af71dbc5858d7aa3ff41148ff539b8eb60f4c9cd519b85420a0c1624e2f9c5e1d8a84ec6ef0c2e1c826ebd04d219534562a582c125fe38dc68a5465a0861d9a636cc7318da0b1a8e8c26523a14db69b6875ea77b15149de509b8a0235b2a38c755227e13bc3b351d5921247544834dcd9b72305a811c0e9011a02ca6c4cc4526424f727fbc1e7010242ea6dccad915a22bb46dc50c38102430a75bcaeb15d24e3c5684db7a6ba0b1a990cea326421dda7a2c0891e894a8e3978e8ea1a7))))) (q (q (q (ReplayFast.packedGroup 6 0x48f48718a17283e511ca42947f1faa441487886e90dfe457474482911c2e1dbc66291030d5a17a480f86df2252102c886855b0a6945768d88bbd0e1a1d347e5934d182e1d7c2a887771e1e3f5424487590dfe11fc9b0923d28fe43c422a87652486295c75187550c3e45742068f150152027c1609169058e4fa47f78c3f288a3e8c651816f21563a0474f81f103ce42d46e2876e99471d7c23f899d248645346e592f116fe273451791091fca15fc65190b9276e35ea8aec75f0eca154491e874d0eee3c3ca3f90f11faa1bfc22a875522ba104c3af84890eb24d842a8923d0c3e44247f28f15233215fc65190b921f23c749f4876f25e632cc05794271d85328e3af8ca31a4e384c79d8cad1dd2179c35a86dea2bb295c4e6875f0eca4bc46c08a27248645346e58551247a1d343bb8f0f28fe43c492889c320de288c8419077211e46c45de870d1f964d3460b84890eb211fc4ce86e920d241e48338d451d462dfc3aa861f235a26344d289bf26fa287c842906523a62b6c83d8f1523322b7c8ae92db15aa2ba46dc8f872126425c80c8ea728b23e8c98893a51e3a42e42dc85bb0b663e747098f3b195a3ba42bf8d2aa2bb2b7c3b292430ebe1ddc3aa901f22ba0b1478e90b91f3a4a747958fb5280643da8aeca57139a1d7c3b292f11b02289c8a68dcb24a2270c8378a23210641dc847906920f2419c23f899d131a26944df937d143e421483291d315b641ec24487591d462dfc15082a9055a3fb4a2280bb1f46399ca2c8d4d1d4e34ec80c909721263e1c75b8db915964bec7ce915d1c2546668cc8fed251d52162a880f50eea1d343bb876509ee43c46f583631bf65212906ce1d1af952163ac85511e1e1d343bb84f721e23b343b1935f0eaa3c54a4280a9013e02240479169058e48349998c53181e42eaa42c74d0eee13dc8788deb0aa252146704ccf83364dac8714fc19e1e154430f841f0f6603d43af87750e9a1ddc76e8765247a52147e0876321e2069c6f5947f19c337bc70e909e9f831d7c6a28f0f0aa2187c07a87750e9a1ddc9c9841f1dba1d943aa923d09ee1014205840728fe3f041328ce1239638447308f1d1e5642d485c8ccf28153386203840b08121d9427b85511e1e066c8828fd50dd2333480f92a71f1e33cc94e4fc18eea1d7ca3f80f50e9a1ddc9c9875505820b1c7e0819b273644147ea8c7b0ede33849b08759254a360c01a8fed24f93f063aa8fc11cc152163a687770aa23c3c38692ab0ec643c40d3831d290948f63ae83c11fe548be1cc922f01ea437e86390e2a7273a249c950c7a18e1d7a68dcdeb250145063ae91411fa9383e6c68e0ea6bf140c9af4d739e5635ca817d0d91a5a40ba86ed0dd1a36437a72bce570ec5431e8638deb247a1d748ca81c9038e070c87f87530d164a049c050c7a18e07240e19390a18f1d84863826b18224dcc91e90ff232a1d743a991a923e5431e9b9923d21fe46543ae868b0392071c0e1876127021b9c8f94c11a1fe070c0e381c9232a48f43ae868b04d21d849c086e7247a465487f937323e54e0683590cb1b1a4e040584d159e420b0291ed1950eea48f4784c2911c2e3c2291ed0ff0386071c0df81c9232a48f46f587530eea055c0ac93730ec2432c8358d8d1f5e1db434492811a2a0b1c6eb80b1016e30fc60890c7006230ba9dbc265276d41ae3b08f0f2195324e6f592811bad48f63a9877526e64e446bb8e171cf2398491e93970ede468c16282c118e609ac1818c930ec2096c13282690eda1a2477f93170dce3874a2e906b27d548f664f923c9baf375c3b05029a25e1b749c590289dbf3b7c3ba51958392071c0e19373232a34443b092e92041323e7b58d3d0ec6409c64750218ebe11fc3ae8479091612243a9877526c243fc81e8d8320423c741608fff04d60f4c12d826522ce1dbc3b68f210d1242246f5850f1cf61c843bb8e6126d20c0c70e90271abd40866c187590ea61d7c36c8f3d0d121ddc3b6803b204246843e694510eb540866c187591ffe3e5c1e990211b0d40f63a98d171e3a40f416052e98ebe1d8423f875d091646543a98d110eea07240e390ff26e6385c97493bb1a2e3c7481e92fe9d3b34743934d118ebe34446fe91950eea07240e381c321fe4dcc3a986ad0d4a1dbc3b0847f091211e4709875d0eb219d49c88deb25023a748c4803b27d21db274ec6750eea37ac940871f22e247ec9e887770ec63a747bc51958ebe07240df81c7038643fc9b991950ec237f435286ad0ede304c26484d10eea4d8423f84891c261d743ac8d591fc63144950845d26863a247b38e791c7a369c3bb4e3d9bfa3a2471e87751cf20c4c7b386ad0ede501c9ec8765069234f495c8fd6a6874a8422e934308a2016c14d921e9faf37f43ba8e89200a3d9c882834b1fae48c469c4c519bfa1dd403d8c5100ee027c3ad9343227a117474490050eee4f647b38e79220a501c3b2834906263f5c9c487629fc71d64356876f1bfa09a49ab8fd91c6144f6356924f0edd304e6c6876108fe1224787875d0eb209a47e34da7a8f651a43b14c7d86061dba7edcee10eed46863a98e1523414fbe7708764a32b1dd43af81c9038e465478e826927d21db4816876108fe4eec92a875ca32b09a43b087750ebe4d840e481bf038e070c87f937308fe122424584790eba1d648ca815902ae) (q (ReplayFast.packedGroup 6 0x39c429d935f09ee43d43b0906b2672122c79292851cb530fe8ff8295072a03ac13482c7181a31d40cd92131daa4abc9b5877705823c749a88711187e30c43b08dd324da0694858875900f602ec070808f1c7d42c624490b11aed47fe14a839501d609a41638c0d18ea066c9ab92131daa1d848ff90171e92503c03d925f0eb1303618a8269072a484c0cd8ed5255e4dac3bb829501d60b0478e93510e220b1c61f8c31181a1d8c6e9819f1f223dcc63193e701653dce0758f731df6472469c80e1239a481c71f87589f230e549578c0d0ec6484c0cd936b0eee03ac3b0853b0ec23c3c1348ed5052a0b0478e93510e221d347c84c0d862a09a41ca921303363b54957936b0eee0a5407582c11e3a4d4438890ab181a49b405d871b267149b63b08f0f24da432c6fd847f209549b6056921301d60e540cd87610a9a1d7401a8759091249b2606c26927ce3032909c39503364abc9b58dc71bfa1ab435586a50ede4a449098d071f9d484e909819b072a1ab43b78dfd25221a9435592af1b8e1d84711918ea4271ab43b7829b03360e5494383151bd61a943558dfd1daa03ac3b0947304d21db416393572426454494091ff26721d6470d805b006a4184a0752139b1a3c3c90993c10ec641349145151833651e49435473852251caa42c74d1f853e7e7af87609edb3db470053018eb23cbc98080baa2734a1489c4f91a8f232f424590891de21db47c88f9ea8030964a004cb99a864222940c4890ebd403e70e831d0e4146be8d78766a65b40b49968cb29b9b43fc2cf4ddfa0de377c4e792f1137d4bee5de8d0725f646c46e6547fa4c234ea8b7d16f0ec93ba63b6826305e247027cac0b50f6a02e2930d2610ec13e4e10e8f9305163e52758ceb10ee9322e8898c8b1b3136566bb8d0f1d093dfe9b984ef21d548069af91e8a41f483c3b152af833603ac86f51cb8d4a4b8a961c4791ca1497692e87609c971d847878e4aa8ab1d8429e9454a41310d49044c438e9a45c2a33c74d26c211e4735921ca09f387418e85511bdd437e86f81d4a0630ff43ac8f0f1b1a4134058875d09da3c52649ccb10581323e71c8efe9edb3db47c04c359ed61d8c7b090270aee30d4647517b9e1e470c3af53358a963c3c05193349c234c8c3bb4fc1a6e63f041d98f0f0aa2187c3af923d1c2245ec8638c9328961dbc14883bf078201048188765209e1ddc19f946726c2310c6fe93911cf64b0c6b892ab1d020c4c73b4c438ebe122c3b28f2b22f6187c36c86e10bce310c7098e470d6e3bac89080f52395310e3b28f2b0aa23c3c68e86bf1a421cac77591d90a1e310c89184c71e65519e78785510c3e4dcc7e0875f22f6413c3bb944b0ede0a44a3c939128ce1b6437092af1a86172c25b93f31a7e4294a2e8d1d23b248ba827c75f209e51e49c886d91c06172c9f98faaa0633cac9b9875f0aa245ec8638f0f0c3e0d0c3bb904f28f24e4437092af206203d48715031a6e645ec6e3819d2062480439d8f7e99271d7ca25876f052245ec2a8923d0c3e3c3c0cd80f1199e438c3bb8dc7209e324c90092871dbe1b848d18d951c064af479586c50d660b148c78ee90c8a40c2708c75f26e61d6c7949053033603c48638ccf0eee1d348278e109f834dcc3ba8fc122f60e5c9b985510ebe3f048bd947f0d56512c3b787750c3e3c3c07a8291201e37ac940872b27d232f4728547fa6e61d7c7e0855122f6512c3b787750db20e5c07a829127d2346c807d3731f8215443af917b218e3c3c30f80f524021dd4807947f2722438c73c8e61255a1b846e38f35058a0dec3bb86bb209e1acc77892af231e32e4661924920621cec885547f8ebe3f049b9917b218e154491e947f1e1e187c07a9201201e52144908a9102ae05643ba819703721d949219447229a372c8a887211b6a1b6436d86ad1e761dbc68f9473217136d67e085510c3e3c3c9b9875f247a1dd48bd815902ae431c548947f01ea48048078197037252144908765248645346e591510e4209a49f451518ebe1d94a2386e9177a27349b98e1d0e06394478e85e927d20b143b791510dc2497c8b38edb1e3e1d647b48d3f1c8e36d47d58e0b06ba406c79c850f03d6448c675901ea2a3295c50b8dcf0eca4bc46c08a2720f2419ca2391b116fe1a9479d92ef22a2461497d9431131a1d8c5188dbd0eee3f2c4e18ebb133a3a8c156934d20de41dc4d28c171446423c8d98e5515b23e1c832907b23a63adc6ed8db902322b7c7628da104ae309ca0d500fa6e615448bd861f1e1e35c4395900f197a3942807c0f50eea09a49f452018ebe1544787941ea90b1d7c863877526e6414c0cd9485250e1b64370925f28de3c7414a87590ede398490080f51e56333c87193e9058a31643bb8dc718e61aec359900f1ed2487c792818319d21b9c9a554859bd64a043958cbd283e394478e8295205951fe3af917b0eea1d6c0cd90530c3e154478780f5199e1ddc708904f891611e4827908928fe4e42708c7750eb60a54a3c8de31e6a405c7ff504f8916143c844916d1e7545ee8bd8f290eb53f067e087530ecd3f069b985510ebe48f43aa87751e1e431c0ac815701ea1d343bb8edd0eca3f040dc8dc7034e1d8c27b947f1faa4e449e586df1e3a17a48278e109f831dd43aa8f0f0aa2187c07a874d0eee333c3ad8fc112423b743b2875f1522) (ReplayFast.packedGroup 6 0x371c27793470eba1554821922f038a470c2449457091611e43ac868d257e00d4a0c86db22c23c7a8e1d3391e5215cc3bb856f0ec64b243af8f0f0aaa11749cb876f1faa470c79185590eb2029c88c94191d12421a9a3d3391e1e155422e934709ea167c3af8dc708fe36749cb868b0ede3a841e083b70eda1d6413691bf219247d43b2856f25921d8c19e82eb267213d4787855508ba3f54a0e920320b947d699c845d0aaa13d42cf93471b8e065c91751bf8eda0bc48df4ea1a6723c3c3af847f1b8e155422e8ff3095a3a8420f80f527a13a8678785550f6614943b1811d1d41410e99c9373218e39f26ffd33904d230e28dbd1b70edd484e1cb80f521bd4dae07a90de98cf3c6c7e38c671e5d4abe99c935d04d24132829c2691f593db67b68776a50f3ca449053398eb63ca63af8f2926724a1c82992af1b8e4dac3bb8775242637fc3a6904323ea3b5470192170eda00fc075937f21fe1d847ef87630de242bc6e994211d0238b479e8f1d2635374e9b587770e9a1d843b186f1215e374c3ba90431ab60d2469f8e611c5a37ac735903ea673485c99c876ca42f4dac3bb877524263f7c3b186f120a61d3487f8dff20861a24390826b01d63b5490b53398eea4d8482992af1b8e03ac94393391e3a4c6a99cd0ff0eea484c7ef936b0eee1d343b087630de242bc82990431daa37fc79e8e2f225d4a1e14a8774a6ff1dd414a937ea55f4abc3ba4fdf81d61d843ba8fdf0dce414c9b587770e9a37fc82193cf21be4f946e38e03052a4a1a7efd05326d61ddc3ba92130e9a43fc6ff90430ec2310c07593cf21be4f943b28d431fbe4ce472e91db0162059c1358d0328cd3f7e3b087752086414c9f28dff1a86484c87f936b0eee310c3a68fdf27a6122c7238f3d1cb63c7414a9441199e360c2208ffea7a74dac3bb877524261d343b08d771f5619fc68193f326a24f449e94fdfa6c241aa98dc397263543fe82990ff1bfe47d49b587770eea410c3b085510a7a1d8c07592af279e43946e3937324261d347018fdf0eda47dc1448c749fbf4dac3bb874d26e637fc344921704d64dac3bb91f50eea410c7ef4e5d9bfe47d49b58777007e00d43b68e5d0eb1519ea338faa9bff414c7948dfd26d61dd482187611bfe14f43b180eb255e4f3c6e386ab0d5a1a943b79291262a463a6ffcdfd1bfe363c6f58f049b1f1d8c0758d8f19d24dac3bb8775208649243b286ab0d4a310c9714d8f99d21dd482190c70ea613bc07593cf1b1e1d946f193391a321aac8e54d19a3ea4dac3bb8d190dda09ac20e926f1c0d378e6fe8deb1bc533a690987749bff1dd49098dfd1bfe37ac6f14dff8eea4abc6e38dfd26d61ddc3ba90430e9a40fc35686cb0ede4a447d351f5a3ea3ca2801d0030eb947d63ba83970eba1dd414a937ea6d71dd4794838d26d64aba6fbc75d08ee37da703ce070ed93d963ae8e251b2551963b384ef1b5546368c6875ca4af1b9c92b537f8eea4dfc821c19b20861d9a9bfd37f1e5251947b28dfd0ec21d7c23f80f123ea43929bfd4651b063d946fe8fdd0ec1519679480eb28c950762a78487283952162a794850e9a46a477854658eea484c34594651cc23cac7b28dfd0ec2153c86f937f1b8e4dac3bb8dff26a252143a687651e3a1acc1608fff04d646a4721872119d21ba48f65465a8ca1d9c075875f09da1d8423f8f651bfa153ca3c8d8d20e23bf2a32cf651bfa1d842a78deb0ec21d7c277847f267236746bb84451dfa03aca3253cf833a437a7b2cf650eea4f3c3b283431be21dda6fbccc121cd37c63ba8f2901e237fc86f53cf8ec2153c9e780eb1be21d9c27a8df6a79f1a2c3b0854f1cf61dd47b2937f1e52484c86f8dc726d606143bb874d1886390c393875f279e09ac78e82c09bff371c3b092130a9e1d340cd819d0ec637fc37893bd1b2e35cc9df4ccf999e48ac96f87612426066c2a7868b1c861d3414a931723de46a4829874d0ec239ec6fe92870e7a3f0a915d2130ec21d34667868b262e1bc43b1819d03360e5c07890de999f1d74667922a9a07340c68086e71cd14a1e3af876520a61d846f592ad250e49ce939850f1f55333e82990c724261d3414a819b0ec203ac9578dc7199e492471187630de23fc485793171bd64f9c7358e611c5a35ca667c19b24260a5482990c701d6333c9578dc725623f7c63a876ca5631d346838d0519fe4ac48f54c75a0a64abc6e3875f033631d4356918f0edd31d63b280eb20a64dcc3a687611a8631d43b78e6d1f8a1b7263ad05301d64eda7efc76520a61d7c9b9874d052a1d84344944b262e1dbc37693cf1e3a4fa4659918f0dc2350c7b48ef11fbe31d464f86e71a29327e9b9875f28961dbc82987610aa2096c64f925f0eb2034c62e518fa0a61d7c3b08dfd25221aac352918ea79f1d949a893cf09fe3cea915d22b01d61d343b08c77255e371c9eb875e9a871d7c23c8d42a5db4d4478e82c0a30f1d7c8c383d31a2d484e909875e9e4b363478780b69fbf3f7c7925049a09200fc9765213a4260e540cd8ed5255e4dac3bb8dc701d60a5413482c705823c749a8868d181a3ab4730833d0d161d3433f93e70d121c6c630875d1e7a4aec3b68efb251e05b43d99110981b09a41ca921303363b54957936b0eee0a5407582c11e3a4d4438882c70ec20c4c6068c6d18ea47fc61f819d0ec6))) (q (q (ReplayFast.packedGroup 6 0x155c3888ee51b8209a405852838ebe13bc6e68f610ec2152c9f792830eca065c90953358ebe13bc6e68f610ec2152c9f793350ec64a0c3b2819724254cd63b093352436152c6f093610ebe12243ac875d006a366427793ef28ae3ff43b78e330eda1a3424584791b9a3d841c9939922c23bcc19583351e3e1b6c14890509de71d7c2778dcd0ec24cd490d875d1cfa152c9f78de128ae12243ac80351ffa1dbc1c98ef31ef94cd63af84ef1b9a3d843b0854b27de0e4c9cb876f266a3f54883942d1b1a3dc43ac8ef3204e1d8c743922f1cfa1d7c3b0854b27de13bc0e280b90e223702813c4ef1b9a4a0c81393df0ec93a1e0488e869de7457c7795335a72e1dbc3af84ef1b9a3d843b0839326be4cd43b2856f259215cc2ab90550ec648c486c91150eb235f4743d0ab1e5e098414c8e86a66b1d7c2778dcd1ec21d842a593ef032e48baa3dce4f2205496e92d86e09bd31dd46fe86ad0ede0a4471883771d8137869b990c71be54cde3bb8343266d3cae7958774a4e749cc3b24fdb9e1e1d943b184f722f547a678e902c9e1b1bb4377936e995f1dd46f59385195e1dbc88b90d4a5333fec8e1901f25321bbc3bb51199dbe1dba951c7651ff64a8a8bdc7650ec63f947c7840b281633cc95353ef8ece13bc6f95313871a069c86f539b8de23d6c76e8776a673131c2b09102a7cb1dd41cb93e4a3173e1c8c55187a30e4ce2904d209267140c681893389baf375c99c516fa2de4ce2774cee926713ca6794939a9c2b385499c5287a50e4c4a7ddd2871f7530e661c933899573ca46554ee39dc64ce2981d3032671449e89393389a8b351499c4d0b9a164ce2859d0b32671335666a9338a58f3ca49634eb39d664ce275fd2871d7e4ce26b0d2871ac147568ea93389a93352499c4c7b9e5231ea7decfbd2671516694394589b934a1c6e44dcba50e372a955d2ab2671502ea059338a15342a499c53aba7564ce29e3cf29278d4dbe9b79338a72f4e5c99c4e7f9cfe4ce2975d2eb26713d6e7ad93389e9f3d3c99c52b5a56a4ce2953cf29254d337e66f9338a487490c99c51f19e5247c2757ceaf2671497e92f9338a383470499c51b5a50e46d2850d0a12671406e80d9338a09b413499c501fa03e4ce27a8cf5126713b2e76593389dd73bac99c4e999e523a62746ce8d267147ce1e49338a7530f1c99c4e4f9c9e4ce2881cf29220539de31b9338a22f0f4c99c4c35879a4ce288ac3cb26713a7622d93389bab115499c4d7988864ce260ac3f7267132062009338a10f10f499c539588be4ce2645c457267146de3f99338a3730fbc99c4f7187fa4ce2726c4352671410e21c9338a68f10cc99c4ffb88524ce28e1c42326713cce7948f32a1af3ca486b50d59e5243528d7d3390ebe1ab41e98d769bbb4df46ee89cf25e23a9a73ec7610eea1d7c99c8e7d072e46ba73ed3391cfa470c90d8ffb0eca065c8d7875e9ff71d7c99c8f290eba3fec8e18e7d26c24d1c2aa90431e1e11748d78489250607143ac8763006a3934889868d1ee2356c70991b927a2187430c91b6a3734ce479484ef1e1e155422e871f0e42459c37486f509a246e27fdd339238639f49b093470aaa410c787845d0eda35c4344861f1bd61b9c3908e1d0ebe13bc8d793d708fe122423c8ffb289639440e28197037a1d643b78f1d27d21d9401a856f0ae636648898c8b272a35f43b18777022a04640878c59058a421c69e8c4f06063204a278c1500ae4cca8e1d339238639f49a385550ebe13bc8d7848b1af21dbc35683d301ea40f26bcd3390aaa11749a38e7d0ebe12243ac847f0eba00d49eb84ef23864d8482191130d1a35e46ad91610602384c6ea940d1d3a3ee26bcd3391e52155422e8f0f1cfa12243ac847f0eba00d49b09043222636649eb8d790c3e187430c876d03b644541778c352372360c88b4d79a672155422e93471cfa12243ac847f0eba00d49b090431b324f5c8e18d791dbe39e481383031ced470e99c8f0f08ba4e4c3af4e7d9cfa13bc3af4e7da672155478794792086117473e859f272e1dbc8e1875d27521a3433a867f23e6497c7d587590eca00d40cb8edf22c2409c7f48762a3e719d43af8f0f1bfa3ceca238ebd0ec94ea62aa8f0f1faa4ce47948555268e3c3ca3c8e7d272e1dbc9d48dfd0ebe47cc3908e1d08ba167c6e3851f27de45ec36d87591e3a446475e8764a2334ce4794935f0ede1554787947908ba15cc2ab85590eee436488c91cf1b063a2478691e8a7df1aac367873d1ca21ddca2393eea3e74f440e29386a7534ce42aa8e7d08ba167c9a38f0f0dc24ce489793970ede51e47ea855719861d9477087770e7a4ea28e1d3390aaa39f49cb876f0ebe11742cf8f0f28f21a2c8e186e71faa47cc89786e10aae330c3b28ef11fb547ce794933908ba155473e875f1e1e4e542cf91f328f23f548bd875926be1a2c9cb876f1b8e37f46f08ebd1d8207143b29161204e37a28e1cf0f0aaa367a8f9c68b0aaa1d7c7878d9f2672155473e93970ede1d7c7879479268e1b9c8f993f71e76469c9e881c527214d1e99c9347235e1d7a9a3d33908ba1d7c9eb8dc7268e1d940cb922ea68f4ce422e875f27ae371c27793470eba15548218f0f0ade15cc96487630eee470c6f5947928f632f499a945709163c7c34692bf0db5470e99c845d0ebe4f5c2b787632592) (ReplayFast.packedGroup 6 0x4b54a1e8a271b9e1d843b6868f28da28c475d9081247e13bc23f8fe711de452c6e5898d134a27148378a231caa41f46ae8553244e3fcc71b8f850eb22b7c9e192cd151e51948478db31ef6312650b89cd0ebe385435586a525de4b54a1e8a271d76452c6e5898d134a27148378a231caa41f4847877527de2f6c2a984ef27861ab43b7829116fe2fac6fe8c45189239fc8af91e11a825164846937d143e426483f909123a63e1c9ee8fc9071645a48129340a59b38543af87750ec211fc2a986ad0ede0a4435586a51bfa13bc1cb8f7d259a4e348528d2121b234fc6fb93f7220e410c9bc9024a65719d499553d7a7ae1d828bfc26b04ca45fc3b653b98ea64fba687c7751c2a37f46f58ec11cf21f1c3b293ef0dd2343c2a5875f1fa64ee430b901e9fa71dd473c8ec11e561f1c7e953d789123dc48654fdda1b2157479953978ebe1d746cf8d8d016138563b08e150ea61b9c9cb875f09de4f0c92f87591fba1d7401a93d71a261dbc88b8ed11976345c78e85e90eda099481e8777257a3bc43468ef503be1ddc3b791170dd2380c3808e131a6a34dc7c58e5f1f6540f62f4876d04ca3c7427793c31cfa1dd41c592549a274f5c9cb875f09de1d4c9e18e7d1fba1d743b0925f0eb2344c3bb903d04d2493c0408fc6a07b3f743ae875327ae344c3bb87611c2a1b9c9cb875f09de4f0c92f8759006a37ac8d1877507160a4497a93b7207a0b047888f2f0eda360c135944f1e6e1a248b393171a66391c70e8d3f0eca353c770834326764962689c7611c2a1b9c9cb875f09de4f0c73e925f0eb2344c8898d7719863b947ea90871be637346ff8c391f5e09ac3b68689262e1cf479b4d139a2611e488953d7a72e1d7c2778753278639f43b0925f0eb23f743ae80351c2a37ac72d912f1b06445c9b08d1308f2143c3b78ff727ae3d843b18f7b236a1ddc889d0891de23ee4a1a51b5a34646d43ba53d7a22e1dbc277875d006a51949eb90c71c9a444c8998fb91de23b843bb4f61a22e1dbc73e84ef0aee1ddc9278f610eea1db41c58e17276d3d868d185770eee3d8479b8edb0d121dd41c58e1128d209ac94f9316a49f09a47e38077249d3f763af84ef0ec23f7423f912f1c2a4e5c3a98ee70eda47cc9d48c8b09de4f0c88b876f0dce468c3ba8e1904d64fbc23f84ef1e6e459c6998e471a7e1d946618d6d210e4d146f0819727e9322e347847f09de3cdc3738775214a0e5c1c584ad1be61ddc1da8c8b214d3b9e3a9877509de4f0c13291170ede087423f8e1720360c0c98d8e190dce3a4c7738da906c20d64942908726b23f5293dc70d27dd50d63b681db006e08741328ef49c2b1d7c277876124be1d649cb8e150eba3f746cf8d83222e36343b794350eda076c93d8037217a30cc10e82651b223a0c6418c891a7a42fc70b8774a86b1d8470a875d1fba1d7c9cb8d9f210e1dd4a1a8753266950d62779435072e3b9a70ad3970ebe13bc70a8ded19261d54937946f1e6e1dbc8298cb123464f0c99187770e7a1dd41cb946499271d7c6f68e15272e13bca1ad4350ea61a24135946f0db21dbc78e93c3192537b63ba875327dd3886a2c8e209e131ddc1c9876321e20c7418a8f231afa42aa70ac75f0eda13bc3b0925f0eb24e5c70a875304ca4f0c73e8fc69c2b1d843af93971b1a44149af941f219632f4277925f0eb21db401d87531cfa3854132807727864bfc78d8da91e12515c8e08ef51bda431c89481e118ca36ac2ab92850eea3cbc3ed915f24420b22784cfb91de21ddc7cb87749c230a448448e10a72f152c3b051b58716466a7bac291276d43863af8e611dbe438470b876f1bfa3dd2809cd4128b23a9c80c90951bb2422c6b194431602404c8f0931123694fbe9f7933504d20e4c9ae875f09de1d842a593971e121dbc1608e450eda36dc3bb92af0eba4104913938d228233046908f3b21654abe78e826926ba13bc3b0854b255e375c7ea8eef0e221b6436d8f350d563af48b24db7a66a4fbc9cb876f0ebe3c24722876d1cfa09a41c9935d05823c746db9395191613bc3b0854b1d564ecc7c4913f200e4abc6eb8fd91dde1c443ac8ee10db244543b286ab21b21c4c62a50078a96401a7c4d3350b1a4cd49ae93ef0ebe3c2473e826927663aac9cb876f1c8a1db41c982c11b6e1d842a58f89200f41048038e371e813e269cb876f1cfa09a49ae875f09de1d842a592af1bae3f6477787110eb23cd488a8ebd21b23e243b253ef9cfa4cd4134839326ba1d7c3b0854b26c211fc244847909161d743ac80351f8e4bfc78e93ef28ca3d84941868d28ae3a0460d8c3d18be05748aa8e330eee46f47558fed1db63104646830f18ce325a719c4ef1e794a0e3b0875f1cfa11fc3ae9335072609a49ae84890eb200d497f8f1d091611e49b084ef250546f63b0854b0ebe4fbca328f6109121d6473e933526ba11fc3ae82691f8e0e4c3bb8fed23794a0e13483930db21b6c3569282a7df39f43af876108fe1d7499a839304d24d742448759006a4bfc78e848b08f24d8427790c728ae1a347fe86db25071dbc77890d30eed4cd63af84ef0ec2152c6f093351bfa497c3ac92830ec64fbc9b0847f28ae1d74719868d006a1db48bc9418a7df1d7c2778dcd1ec21d842a593ef24261d7c99a84ef1bfa44bc3b0925f0eb239f42a593ef1b9a065c0e287652286)) (q (ReplayFast.packedGroup 6 0x1d947d586e70e4638746be8e8b84d209ac2a78f6d0e46387423f825b1d1538260d38775032e38228d4c77523de1d7c276847f1f020e5c7b682690a9e09ac8d487211a3639e46fe8d77225e497c8b386e1222e496c85287591c8e34cc3b784ad0eca34fc0208eb11dc2330c3bb8d6d0de23c3c9f851ef8ebe0a4470b876f1e271ab47894e799cf209943b64e798a9e09a41358f6d0e3e46a47c087751a360e5c73c8197204a3cac75a875f08fe13b48d7876f0dd21c847ad80f523dd3ad63b2875f09da11fc6ca8fab1e76491c27f8eb4a3df1d8c13587211c3a346c3ba839723de347469291a70eee4e342568041239e069c62c83c1189e4dda75ad043210e35e48f84f819fce1d9a99ed02505724cf27b6c69104ca1db299bcec126e23a248814c998b524fca64ec197272140de05980b1206e38d607a8f1d1c693e0e6c68f0f016130869b984ef1c3d30b66168c211d85325e64b82b905763e0c64e8c9898471dd414893ef0ece069c18e839318461d9499b8343032e0dcc700831506263db47c04c238ec21dd49f787670726069c18e8d7d204e308c7438eb50eba42843af4e879d0e09a407a8f1a9d6b1dd41c993ef0ece069c18e8d7d1d6a311c7a292ab2402392a7a2c2691e893ad63ba93ef0ece0e4c0d3831d1afa0a447028eb5062a079c8614eb587264fbc3b381a7063a35f407a8eb498474dcc3ba839327de1d9c148875918461d843af925f1ee244549eb86a50d56493469f94730eda19dc13490510e3a43447a14c2381ea1d9a7b6cf6d02be308c64d817e9b67200489551dfa3be04743b1507ba0f636cc9c78ad89fa7069c9b54ebd99fe4bea813c76701ea3d5297ec7670a7a4bf2710ce55210a28bc51091ad1c41504ea099128a58f445c9634daf8ec6151c6d7506b8ec215448354c5798ae02c2846d06520fe296484c908d143d4f0e3768f8aa03b311c14693a49ccb1a343479434a5cf09ac132919f201d383e78e92549d973b2c7078fd49ebf3d7c3b051fb9fda02ac1614ca999521d72665cb7305462dc28b9cea322e61dda704c39126d5326664c8e08a11b42346ee4e15806a3dea7f3cfe70ec6150c70a875f0eea1aac352875327de332c6f591fb25cd332e3a98fe70ec6150c3af8e150d5a1dbc3ba82911bfa13bc6658e65203a1ddc1c58ec099971d7c2778fe70ec638543ba87530ec2150c665875d278639f4356876f052237f41cb902728fa3af47e993470eda1d94687932e9997332c3af8e150d563f9c3b186a51c52150c356876f0eea0a446fe84ef0ea61a2c9e1876108fe35747318ec11d7a3dbc8064e6387160e5c731877699973f9c3b18e150ebe1aac352868b28da1d827f3c75f1c2a1ab43b7877505223f9c10e8ccb0eba154c277875327864c6c54793ef276e464c52c89cd0d561a94977899b25aa50f491f941511de452c6e5898d134a27148378a2904ca4c8c3bb8e6314623aec83b908f20d241e48338df3272a1d946d493190d1647446fe901b0ec241247f9847f2062408c9cb80b31faa3d8c8738d9327ee1ba4048902f1b423cf46ac91ef1b5a173c1948ae11956454c6d98db118b6312428382b322b6352c7cc54158ea639f2665c7531cfa1d7c27787530ec238543ba93ef0d5a1dbc1488fe7043a152c9e1931b19964e5413293230eee505482691d1007e37f480d86ab0d4a51f47d7919328e24c742bd8d510102075c3ac848921b23f546618d3f1e7a19d437693170b9a3bd41779285195636c4283915922b613046538f989957336466d8cab228a455c82d531d8ec2152c7f3803f04ca1d7c70a86ad0ede1dd41488dfd2036087435584ef278651f4059904d232636a4855931d0eca31cc6348c710eb2430424481d921b23d8c89c4fe79fce152c3b04fe79fce1d7491f89cd0ebe385435586a525de267496a943d20d22b7c3b68b7f17d61dd435684ef0ec2285c51393b90eaa0e2c1cb83931cfa4f0c3bb8a8f1be65194a0a912717b623bc748857b272a28c43448fc92296296475d909d1b9641e483b898d20ce423c4d28db3138a41bc5118e5520ca474ca1f8dd91e421ba48ea8d4128b242349be8a1f2132424c7c38ad71d6e362458292b30ec21db43af904d1fd61d6488a848921b23d1c7ea8cb5194a32da790c7611e42375c8b88e12a7731d847f3875d0eda1d7c70a86ad0ede1dd414886ab0d4a37f427793b90ea61a249e192c31d7a3b043b28f2b1a921ddc84e857322de335466986e9191d4b0e34487611bd6346c6ae926f27d24b0a7f3d23f0eda1a3c2a98b7f0ebe38543568b0d0ede1aac35292ef17d61dd427789cd0ec2285c23f8fe7244e1ddc3a88e7d27de4f0c4778bdb213a35747e492e1072e3a4c547941514b228c46648d55188a479c746935515be452c6e59431287a289c6e7907920ce3aec83b908f1b6626343b691d51a8251644d389c520de288c72a906523a64c848a34cc98ebe13bc3a88e150eea0e5c6659395282a449c2a99465278639f434786ab25661d7c23f868f20623fac3ac9115077643647a384ad19924dec81752e19c2a1d7c3ba87770ea24fbc3b086ad0ede0a4435586a51bfa3af476087651e5615cc97086e922dd489e3af876108fe154c70a86ad0ede1dd46fe84ef07161d4c9e18d5d1a923af43b24d5d9bd6346c6eb4fe78ea6285c4e6875f1c2a1aac35292ef1336) (ReplayFast.packedGroup 6 0x2ec10d90ab1fea079c86180511d9a42ea84bc7611e52285c86a92f1284a45346e591ad131a26944df937d143e1d343bb81a71f961544787941f288e46c47278b0d0ede35540548e6726223e8ca2c8ea72032425c67d8e4b209e427a8a3cf2901ea1d846aa88ef228e1d647bd8e150eba153c2768f14a28f3ca47f38a9121aa4bc4a12914d1b9648fc6a08dc91aea50cc73a89c51bbe28a43b08a171b9e288c841908120ce393c3b7829101ea1d549db8adf0eda2dfc5868cdb19a645cc7b8911521de511c76784f719e22fac5188af71caa41f4847907b0e9a1ddc7e590271dba4dcc52b89cd24be419435591d3177a451c8d88c1722922f6c386871727ad31ee7b88c7a99f73c3c7fd8cdb19a645cc6f5870d269a43c47708c171f3e295c8498f8720e62bdc6788cfb28913ca67f38766a1ab43547f38766a1ab1d940ce8775032e484a943d2870eed33d667a90d4a007400c3ac52878dda1aec7c552c7a22a3b3a874cfe7033a065c8744e4f99ae336c727875f222e3f9c3b38775258e3b3c3b28197250d31be9e78766a50f3f9c3b38cd719b6393c3af9117258e3b3c3b2928718de3ca49ae93ce9d9f3fec88152c78eea4a1c7f3876718de4b1c3b2819d032e4daa963c7610ebe3f9c66b8cdb19a64b1c9ae91b70eea3b3c9258777250e1d9c637924927064a8c72993731aaa36349bb8e37222e4eac285850d21b93b3e3af91b719ae336c66992c726ba35546c68fe70ece4ddc3ba928718de445c0cb876127561d7423f8f811d9e3c949a48e8b0ebe46dc66b8cdb19a64b1c9ae8d551fce1d9c9bb8e4f1ff630d43ac80370eda1d747c0847f1c6e4a1c63781a71b8e1ddc2a791370d221cbc7f090db25b24482637c39707320e445f48c6ea50f4a1c747940b034e1d343bb540b9fce1d9a747d2871d1e06747f387669d1f3a3c7f387669d1f1d947fd8cd719b6393c7479103222e1d7a747ce8f222e1d7a747c775250e371c66b8765034e1ddc39787611e1e3fec747850d0a161444a0587592242330c86b8cdb1c9e3554986875f1d9e3a1c7ac876d006e39cc9604f59a4de44dc7ac4e879aaa3a1a943c775250e3f9c3b34e8b9aaa4dac74581970eba1d949e4940b0eb14a1e9438fbb1aaa3a2c3ae936b27923c32745cd5526d603d470a8f0d832e1d847868758a7933f9c07a8f7d21d61d843af93730a9e3c52786d40b0ec93eee3ba83971fce1d9a943d2870ec146de7fd91b6a50f4a1c7fd91b70ebd4a1e3b28f0f19ae336c7f38767250e1d7c794935d0eea065c9245287872e1dd286bd0d70ebd4a9e6698cd7254d502e66b8cdb1c9e3fec61acc351ee2440a86bd0d71fce1d9a86bd0d71ff6502c3b2819d0eea065c9b54e75934a269c4cd91ad28b1435e86b8760a36f445c66b8cdb1c9e334c8db92c6a1af445c66b8cdb1c9e355486b910326ba36347878f710eb238543ae8f81016238dc73a87671522502c9438fbb0ec94a1e9e781970ee93eee585916b139a50948a68dcb26ba35543ac8e1513363744a1e88ef247e35046e489a5138a41bc5148a171446420c3ae92f11f7641f4847928720fe474c834908120ce41ec66d8cd322e63c347c38b7f20e539d63ae84ef0a9639d28dbd1b72205502e1cb8774a43312dc90c53859fce394a90ccdc70ada44cc3969218a5331d8c6e3876125564a646f586e9270a102c76f8185281551ee88b87630ec24aac374929908161014a3d52998ec21d8c95586e909ee3e7c6e392d71fca384c81c9299279133466698cd10ec23a3488250ef9ee243ba713c03501723f1c713937501163a2c69d4fdb88263f6a683cd0708f23652745cd551ccd49c60b59270a89351248814c15881610149e38c15258d39d63458ff29cf3396c7269132a89f0ecc6664c878e9a380aa02c75f0916122460f94051c8e321ca2751a9938641ba67accf51e6551ee80f947a9e1b490c8a68dcb247e23bc6a08dc914ae4bc450b9093250e266c8d68e1528b21d644d392b5146246ca9eac6ef27aa3c32906ce43241a1c8a7c0cf8123521d343bb877523de39e473a87651d1613dc3af84ed08fe0e5c7b6854f1c8251549ad8f9f256a37ac37f90251b1a1d6474d8f2b1cce370475a8f7d092e44240458f949d173e048d4874d0eee39e43af84ed1eda153c3b18e8b1bd643c474d8ff304ca03d473390ad0ed93a2e13491a90e9a1ddc7c08763034e1d7c3ba83971eda153c13587231c3a35f47454e7984d22f6c5f591a90e9a3f2c8a487771d462dfc3af84ed08fe27343ba826b1eda3e047f38a910a9e37f46bb912f24be2ef488b876f06020c0c73c8cff1ab2307c94291bb1a7a26d460b94091b02370c8348dcb286226344e1906f1452405c3b18a31034e382475d876514ae420483b924320ce423c7d1907b28b2269c4df937d144a395483291d3287e462c391918d1c3a3dac898518b94ae28c44e6875f1bd643c450b899b2366462a80bc7750ebe11fc2768dfd1aee445c3b78303060239e46ac8d3d19fe341492f8759202e09a48d4874d0eee3e041cb8f6d0a9e09ac8be90a327c637ac72c80411dc21d949ad8d8d217603d4129825b2572081c97a8d389cf337f48d4874d0eee3e043ba8e791a661d940cb81a1242534ce3af847f09da51547d54e798eea1d7c23f84ed1bfa09a48d4874d0eee3e041cb8f6d0a9e09ac3b181a71c12)))) (q (q (q (ReplayFast.packedGroup 6 0x1d8427b91051b1a4aac24487590eba00d47f3876719a236143b64cd18ec213dc66891051fce1d9c3ae848b102a03d46ff8c391dba4b94135917f1d1a1c8c7ad873325c535362a88760a6071dbc8db9303222e4f1a869c76121ab03d4727526788f239447a1868d24cd393e1c68e4f0eba1d7c244875926c211e424590d50ede00d48698d4d071a393c3ae8fe7034e1d7c244875926c211e424590d50ede4dac1488f7f1f62492c01a8f29276e1db47ab8f370aa2187c6b88e6922ce4c5c287902523464d9c9d2852718393536727875d0ebe12243ac8479091643543b7936b006a387418e8323262e09ac9e893c4a6d71a3434494349a1b19d43698d0c9ca31b7436d86751e754bce8e191229eaf12243ac8f571efe122c23c93611ef60a4486992f322d23c7413586891ca1434e13490d29ca3394498b50d58eba0e340d3875f222e43543b686ad26d603d413281971efe1d946a68e0f1a2d43561c681a70ebe03d47bf944aa8ff3c3c2a8861d28fd368e725904f1b45467e8cf93169cd31d9424584791bfa13443528f3b1cd24cac3748e99203e3a2486a8f2b2049307660e8c2d1d86309478c4d4d8ebe3ca488b86ad2302345c69f8f1d0bd21db47cb8d4d1d720c748c38ffd04c60d8c19e4eb98aa23ae48b34e4f88fe1d7a794c75f1e5203d4727876f284a1db47948775043a0a4498d50d58a1e448c26484c522ce391aa12d42515be3ca486a8f291c9e1dbc10e92c71d124c6c3ba54259e524354a12536f8d763bc427f936e99a7065c92450d58ec23c3c86a8551288e507c66991471a360e440d38e7d21bd451e8a387749cfb1d847878551283e4354a23861f1ff639f47aa87751c361a248078c5b1b4b1a247bf94471dba4fa47a186d91ca23c7c98b835b067a04bc6d292151ad9316e7958f1f0eea44869f48f429a371d847878551283e4354a23861f1c9e1dbc3ba82911fce0e5c8a38cd3034e492c7bf8689201e346c79b91211e563b0279bcdfd06ba3c7c79b51218ec2435478794470aa2507c7c0875d1c9e1dbc3ba82911fce0e5c8a3861f19a6069c3448d1b2242403c7bf8edd1aaa316c92f8759192e336c25c8e471ab2459c72c8e0506763a549e64c5ba1aa1d843ba91470aa21a2430f900f034e3fec62d9123253a02a47914c5b9e1e13247af8d6d01523c8a66dc76121aa3fec891929d01523c8a7e7c4c90aae35b2890cf7f1c4a422478e8dfd058a0df47604cd3a1aa1dd48a383971c9e1dbc1488ffb0eee1cbc669819d1b8e448425b8fce99a71ddc6698cdb1efe389478e9089058a1b3c79d8c5b278550965bf90d525e21d847278b0d284a45346e58cdb19a645cc6aa88ef247e35046e48e751aea27146ef89bf286628a483492c719e21dd45f58af7212e1d642448f71222a33bc1358f8104d2096c3ae899d17b642ac8d68f29228e51647f383971bba2a446b692f91f62289427b8a57210628c483c907720ce423c83d8ff91a5a069c7e44d2d9efe427c6968e1d22ea4c5a677cf29258e1dd43b090970eb23dc42448beb19de33cc74490d525e250948a68dcb247e23bc6a08dc91aea50cc8348e75138a377c51489bf16fe336c66991731fce0e5c5488a171f6247a45118a57210641e483b9067211e41ec95a875d133a46b4a2c8ddd143e421483291d320662f6c8a38d6d25f21a247a184f7247228c40d390991efe424c92f8f870d563cec75b8ef11d7a4022819d2c70eea3f9c1cb90d50ec23a248f490970eb23dc42448cef19e6451c6b692f90d123d0c8199239034e409c993812f1b4948e62448777250e3bc479d86e7247140ce3b090d509ee35546f58315065a415c8558f231de240ca95ac775256a1d8284bc7750ec2355470a92b50eb94b1e86a87611aaa4b1c3ac8e150eba1dd495ac54f25693ec63b3819724914b1e7b892c6a56b4ad43bb91471e5243543b08e4f0ede0e5c1488f8123d23ec43ac8f71248e507c2768f3c9f631d8486a8ffb1e52451c95a87770e5e0e5c07a8f811c9e1dbc14891e919a6336c7f08fb108fe355484b8f7f27923ddc7fa50978ec23e04727876f19a64ad43bb8cdb1e520e5c07a82911fc2435439791471ff606746e392a3224213fc9199031283d3ec63bb904d248e507c712819d1b8e3ec2712cf7f1e794ad679491471fce393c3b78d55071a069c95a8e251b06445484b8759006a03d481393c90d1604ec09893d11fee403c9074e25a56a3ca40d3838d0ec211fc8a38fe721aa03d47c090271efe35dc69690d90962389486e904d026235746b68de91e7d437686a8f29071a069c07a876108fe3dfc86c84b11a5a35dc7c092b51aaa437471b8eb328f2507c6b68f651bd23cfa84bcf29034e0e343b0847f1c9e1dbc6aa91150eb20a4407a93c91efe3ddc7fad3b70ed94ad679481a7071a1d8423f90d51aaa3e7c95a93c90eb1451e3aa8f2921aa1d84727876f052203d49db876d228e3c3c2a88ff509123d7ca3c930b9c361d349854ff58ec23ca450b90d525e21d548a389cd1b02289c07a8e4f0ede4f442a88f0f05224edc3b68b7f1b9e3f9c5489425229a372c6aa87591c361d348d680350eee50c44c68f11204e3b744e18f2f02ae056452b906f177a41e45119067210641dc847907b1fea3e04733899d2622269484b8fa3137e474c9be8e2120c93fd63ac80f50ec2393c3b78d55205a) (ReplayFast.packedGroup 6 0x3d3e7c08760a4c71d842a88cd120d53b0e3da82690ec2201c132876d1fce3e043ae87671dba1d943748253071637ac3448ec30ec628bc27b90ef0eb2498c37f8f4f1b8e3aa46aa8f2f1fb6389a6aac7611d52371c3b184f721de1d643ae8d55050637947c781b91c4e515c7724f4f84d20e2c3da82650eda3f9c76e868924c61d347e5934d0eca2a443738ea3142e37ac7bf8f4f05060a841a0919b21ee3ed478e8d4328053d3e5de8b7f14ae3e044ce825b04a63d3c8a68dcb1ba22734a1e8a270eca4bc44e1906f1446420c83b908f1caa41948e98adb0eba1d6401a8dcf20f2419c83d826515be1db47338f2f26223e8c6e489a5137e46cc9be8f87143e3adc84c8ebd1a1246c49728f3b182e445c7d591c50ede5014a2c4d098eca27346848d4328b21b348e28c84a4c71d9427b88071fce1d9c37486e704d64c5c9318e1d0de21be47ad8e47203e3cac8998dc718964cf47bf8dfd1a863cda761c2650eda09a434487b50ec2201c7f38f810eba1d9c76e87650dd21b9c12d838b04d63ca40d38ec321a64b9c98b93d51afa42ac84f8d6d27563aca761c761100e09943b68fe70ece3e043ae87b51eaa05640ab838b034e3dfc92586891dba1d9437486e71bd61d3437f90f109ee43bc3ac8ec31c2a0a0c1a090f31f6a350a761c7611f021d7487884f721de1d6401a838b0f6a069c7bf8f2904ca1db4344826b238e02a40578d451f3e3e3ca2393611d861dbc88b86ad0bd244a497286df214a347c29a90b90b02513a761c7590e9a09943b686890f6a0e2c1488ec321e6399c006801118524ccc6a39417196543ce1c582a10682466c8798fb51aad431e3a6877704d203d486381a72292353490650c78eea431c07a874d0eee3b743b287631bbf1d847c0853d1ceb3344720514991de27343ba90c701ea1d343bb8edd0eca4bc46c08a5704d22f6c7e58beb22923a8c5bf825b04a63d3c8a68dcb177a2a449b9923f235a069c6a09431131a51649068e7513861d8450b854f0a7a377c4df8a23144e26745188ebf26fa420c7108ea72366423460b907720323e1c6b28d67176a2ecc84a8eb715ae50fc36686c121162c1492f8f691ac61d6488b8b011c2a1dbc5868de72029452e3ba80f5072e3f9c669876526e646bc3b78291161a2a4452b88ef247e452c6e592431a8237246ba8e75138a50e46ef8a29139a4bc44df937d144a420c83b908f142e287c842906523a650fc3b090530a7a28c48d98f871d6e2c148d694590a9e26747539019212a422c6b18b011bce2b5c79492ff0eee3a8c7e5815902ae30e48f494471ada394438b90f116fe3fbc7558beb17b63afc62b9149006248da728c76f0eee4dcc7288cb9205237f479d86cb1846347498b4cb9a6e619fc35586d8a5ff4dcc3ba875f072e1d843a692ff235e1dbc1488cb9187247a4a238f3d0cfe1aac9a84cb98e9a1d7c3b0826904ca47ac3b686891ea63a34a238d6d1e76140465c8c991a754bfe3a693730eea1d7c1cb80f508f2122c2448f3d0eb23c7401a92ff04d209948f5876d1e764222829c0f520a6340c3af50538ebe1d743ba80f527ae1d6470a828320a61ddc0d38cd11bae35fc90650538eba1d849eb8759006a3fa43ba839701ea1d348b690531872375c8f48cbd283e384c7128d5b203a06e4a0c4f9b8eba1d843ba839704d630e47cd90cb197a507c930876319a23ca43bb8e390e9a3bc43b680f528fe495478e9266a8ff51fc3b04fe99fd203d477f4fe98eba1d843ba80f527ca35fc66887770e9a45b49714d7f84d2375a971c47909163cec97290891dd13bfe3ba8fe727ca3bfc9718777249635fa971c74d20a53bfe3ae87610eea375c23c848b19a21ddc3a6916d1c863bfc972868d2381340e3b08d9f1f0240c280ec7750ebe4f5c3ac8761037240743bb874d22da390c7f88eff1a064b8c34687630eda356c01d8fe8a03b1d7c0d38d7f99a235fa906c775072e09ac6f790390eca1d7c9eb87610eb23e04132876d0d12390c906877719a241ac7208e150ec540e60cb903921bd4ff688a86ab27f93a1688a8e849f373e6c3b04e859d0a11ec97253ad8eba33442448759006a3f9c76e81a71b8e4f2c27b848b03724dcc2898deb1b8e3f9c76e838d27224eb480e867526ce438280ec6e9034e371c1c686e10dbe1bfc78e8ea9203a4b4403b808b1f2a104c8bd54578eba1d842448759006a33443748deb0ec613dc245838d1fce4d84a2b8d9901ea43ac6e38ef923be4e7490c8c7f203e354c37c937501723a6c7974ef98ec63f9c3b38dc70a1e1ba477c8ced0dee407c90c8e1299a33f9c3b3875d071a1d842448759091611e49b0899d006a33443b190d5034e46b48788bbd23621d345bf8beb1f963a8c07a90271fa63b740ab815906c60d6c6d18e81023241fc60b914917b637fc7849104a0ff3f9c5488a17139a4bc4921914d1b9637444e1906f144628c472a898d134a26fc9be8a1f213241fc8e991b31f0e2b5c52b876701ea3a8c6c08a27210641f4847943f20d24204833907b0ec6069c3ac87611ac2510c477908b212a406475394591f4635bc82f801526664ed48278e009b471d743b191ad1fce1d9c0d38f29133a285c3b08a91139a4bc4921812f066e2f6c8a48c171ac223bc6d1947f8c3251fa668cfe70ece1d743b084f7220a33448298c38a5cb391c79d912899a3)) (q (ReplayFast.packedGroup 6 0x36ce3af8db321b14a2e29e928b1ce94f5e3b093d70eb241347c1875d1e2a4a2c9168f7ea4f73a2474c53b18ebe1d843ba93b124f61d9c07a93db262650aa9edc4ed27b550aea15877720561d949d88dff1e1e4f6c23f8d6d0a0209a4a23877524f61d9c38887030e1a1ba43738715247a3fcc873876d22c64a246e38e49223a1cb481a52898eea4ec437493db04d240ac3b28dff1e1e11fc6b6850128561ddc8b1935f1ebe511c93d870d0dce0e4c875928922021dbc88b8c371aee3f3c2af9232a5131d8c19882eb251150ae9d88dff1e1e4f6c23f8d6d26be40ac3b28f5f0ec609a4a23877524f61d9c38886e70e2a37ac1c98f55034e50ac18e937302623d9419e923d21ce356c3b682eb1cad4f6e81587651bfe1dd49d8927b0ece1c0c374871507264f6c9b98f7f1b8e51ec7aa8ea923b21d8c20585211f3e407c2629132a8f71d749d88dff1e1e40ac3b294470e221c34373877507261ddca3d833b05e21db47789120a8f71ddc9d893db1bfe3c3c8158765288e1c4438686e728f645dc3b786ad1f7d45de3bb8775276249ec3b383931efe371c6ff8f0f20561d94a2387110e061c3437486e705223bc4400917728024472a3dc775276249ec3b3839327b63dfc9b98dff20561c546f5876d04c60cf4a3d94730edd51ee3ae87651e1e51ec0b4803f1da54f6e3ae93138eea0e4c9d88deb24f61b9c38687111bfe40ac3b28f0f288e4c4c37493db1bfa1ab479d876f052240947958ee91a8a1ddc9438f3d28033c74a0093e89a8b4ec4388870d0eea0e4c7a791210eea3d3c6ff8d451bfa0e4c9d886ad0ede0a448128f2b1e1e40ac3b294471e7649ec3b387130e221c0c38686e70e2a37ac3678d211a3e1af435f91d921d651cc6f490b91b4a0ecc7754ee9a8e61db29edd3b11bfe3c3c8158765288e1dd493d87670e221c3437486e70e2a0e4c36c86e11de21ddc7a793db27d23ba489491031aee32b480f855b0aba393c80853138ece4c4c3bb9391243940ae6ff8f0f0eea4ec493d87670e221c3437387151bd60e4c7618c211c3e40ac131876d1f82512c88c502b8ece3b743bb839318423b0c815875d27224af436c8e1724763ba2815c76707263b0c9e78763184211fc8158c9d225e496c3b38edd0eee0e4c70f8c21028235dc84491c09bff1dd49d8927b0ece1c4438687151bd60e4c13480f51bfe1d7477193731fe638dc6548765193a40da654d3b11bfe1d7423f877524f61d9c07a82690e221c5477193731fe638dc7c18d6d1952453c87387130e061ba4373839326b614043b18f2901264d2469d90310936349ca1d90fb1fc21dda818cd3f0d4a3eaa771cdff0eba1dd49d8927b0ece03d413487150726387c3b28ee32062491a771c775276249ec3b383931bfe1d741348ee323de47a2771c775276249ec3b380f50726387c3b290eb1b8e37fc3ae847f04d21c4c38887030e1a1ba437387151dc63f5476590ef1b1a3e0c3b687591dee38dc27384eb21b642e46938e4719fa44cc7a88e8c9dc71d9c07a83931c3e1d948758dc704d2140427b87631eaa1ddc8b18ef12239458e1c991ef1fc137fe3ba93b124f61d9c07a82690e261c44381870d0dd21b9c1c98dff22c6010401a803f0eb21db488a90ef09123b8c7a3876f196a331c14891e921723b6c8758e1f1b8e1d9427b87631e523d5469d85b919ce34fc694936c9db74dcc36c86db1a3e3cea8b1c775276249ec3b38dff01ea09a438987110e1a1b9c6f58393016202cc71a916326e61b6436d8dfd27223b0c0dc8765288e3cf479d8edb0eee347c74d8fed0eb243bc99284f705e24c9c3b14fed8eee09a47f68c672269458e134877507264ec493d87671c6a37fc07a87110e1a1b9c38a90eb1c3e371c3b2944722c61d943b1935b2796499a8b1c76701ea3d548b18f42a7631dd49d887670ea64fba9d8c77507263f9c07a93b10a7a154438b854f0ec61d7466982691bfe1d94a2392fd219a43bc2458e4f0eb21ddc7e38f1b1de238d493352fda76215442a7875d1bfe1dd47f3839301ea14f43b18cd30eca511c134871d0e361c1c38b8509229643ac97e92f70eee507c77894190eb2495c82b876f28e61db2a0cc2690eba1dd41c98e15006a3c6c141941902ce0d1c769833705e23b043b6830128a5507e3ba8fe70726334c3b282691f42157ca0f88012256385c77491e92001507e86c8e1723d23d0a9d8c0f50eea3f9c1c993d70eb24ec413490311e36507c9229105197a1d747e38e3520a61d9476e8c21256e1dda829c4f71f36414c3b153b1a7ae1d6407a877507263c3c8508e4b20d6507c65e875d27621d9493184f71f363fa43bb916d0e9a34fc6ad8fa91efe4b8a7d4c7630eba06e401a9418a76342843ae8f0f197a507c07a87751fce0e4c76e8ec31842334c81c877721c61d3477893b11f5233dc715916d0e563ceca0986891dd1377e1348faca823122c23c92e5222e1dbc7098d5b09121d649b0941118fb11e42458e1325ca356c88b8c7d1a793b0e0cb8fe70ecd3d3e1348faca5f71db456f92fa9f5b3eb47f387671e9e1d741c5826b0f6a099412d82531d861db49318ddf0d121d8c79481a71eaa431c97f87291c3a35f4627946b241d4c4e3b085511e1e437c989947b25321dba7d6c7651f5a1d8c1c587b51fce3ec27d6cfad0a861ed476e4fad9d861ed47d687531db9) (ReplayFast.packedGroup 6 0x50f4847907b26ba1b9c4038fe91e9e482435686a50ede4bbc148898d204a269479591b31f0e3adc88790d91fa9443e37386ad0ede1a94751876527621324709910f0b063f2c5bf9323269a087497d52099f0639ec7618765100e3fa46f593cf0a263d6c7959209266d3d6e91686e70eca350c8d88807279e3d3c75189cd248645346e5876324a2285c517943d211e295c97889c320de288c72a906523a650fc6e78d81144e41e4833907b177a4d7487786e927623fa47ad8c871a0a307c33a9167131a1d344d28b7f1f9646cc9a68f87182e3adc56b92fb2886422c84a90191d4e51647d193111f2e3e4c78e876f16161b7c839910d22d64cc46c54c878eca391c6568e4d2539492e7f38f8326ba1b9c92592492706321a73dcf831fce3fa473d8e17281a4a34802935d0dd21b9c4038deb21ca437c9c1939123de4f3c894851322064e6c0d39249190f1ddc6439272a7373f9c7c187632736442c7f290a519f2446c1a193ad0ec93fa61cb8f82a79f3f548438d769fa349147e85205a7624812657cec3195d3c0e3b782911e054a2e2a78f9b9f063e6c945877527623f4c3ae93cf0eca3fa48e3876124c64aac725906b288e15443bb876326be12242458def1c86310c80e874d0eb2391c70e868d0d124d3c7128f3f1bf23dfc72d876d1f7a3c740878d8318fa50441b18f009fd33f4c7f485510ec13fa67c1928b1f364f3c7f48764a79f3e0c3ba8fd31d8636cc9e78777252a1d8a7cdcf8325161dd49d88fd304d618743fd93d10ede445c3568f9b0eca3b0c9f28db30eee1d3481c93cf21be1c9c3b18dc70cfe44b46d78f1d252e4c7c71d4db39fce3b727cdcf831fa61fec7cd5295a762151c94a528b81ea3e0a7e9cf8301ea3e0c7f38fd10ec21dd41c6875f1fa63b0c3b2928b0ec6069c8758f830ec23f443ba875f1fa63b0c3b2928b0ec63ca46d9876d2756140471c8cd10eba3d3c8a553ab9f061d847e88775071a1d7c7e98ec30eca4a2c3b193ab0eba35b497590d50eb243c401a91689b673e0c3b08fd10eea0e343af8fd31d861d94945876327561d7401f8db31ada4bac86a875921e245a61b180f51e9e45a47bd4db39f063f443b08775071a1d7c7e98ec30eca4a2c3b181a7275633446d9947d0edd33463ba8fd31d861d943b08fd10ebe14246684db38ebe445c8d78db31efe15749ae8f32a8fb3e0c3ae8fd10eea0e34a3e80f51f053f4e7c187751fa21d849d58fd30ec614f46cd92129fa73e0c3ba8fd1071a3f4a7e8c75f1f063f4470f87651ea61c647cd4f539f0648b470f876525e2490c3ae8775139a0e5c50b80f51fa209ac3bb874d27564ec45ed88ef133a3d4c3b6803f1f5e02cc71a8f430d661aec3b0934f288e3e6c7098ef10a7a35b49f987630a0233748d6917317d63f245bf8d609ea73e0c70f87650eea0e5c07a8fd104d61ddc3a693b11ea6186c9f48f430d661aec3b08f9b26de384c29e8cb91cea1d8c7948e389c3f3f9c7c18775072e03d43bb874d27623b0c92490390ec6387c3b6926f0a7a1d8270fcfe71f061d743ba8ec3072e03d492487631c3e30847e8826b0eee1d349d5803f1f5e02cc71a8cb9219a3cf27e8cfe71f061ddc3a68775276203d41cb8fd10eca3b0c92487631fe21d827e8cf83245a1dd41cb8a1701ea2dfc3bb874d0ebe27347e88dbb27622f6c3ae88ef177a267492192f1229a372c6e889c320de288c8409117222a385c3b78b0d0eb24edc3b6868923f21ca43b18a31207246b491f8e15287a395452b898d1a82332c8f3908f20ca2694a2c8d6123a646cc7538c17287e3e1c80c906316062b5c84a900aa1033e0c9168a170eee1d343af89cd25e236045138dcf133a490c8a68dcb1ba2270c8378a23210642048338775072e03d45bf93b123d63f446dd93ab17b61d744778bbd20ea47e43948763146240e48d6923f287a395452b898d1a82423c83289a528b2474c4df91b31d4e50fc7c390191d6e2b5c84a8b052116358c5808de7219e1db456f90a90ede2c346a893fd0eb2385466591e71ad235aa6a8cf83245a1ddc3a693b123d61d7c3ba839720ea433c56f876d133a490c8a68dcb1ba2273450b91f9146250f484792f1138641bc5118e5501ea1d74394903914ae41948e9943f0ec646b44c689a523663e1c75b8b0511de48fc6a094591d4e406484a908b1ac62c046f38ad71b02289c6e790832102419c83d8b7f17b620043b08f4b17d6354494d8fc9202612249b650a9a1523d2a867cf83245a1d743bb874d276247e43b191ad0eea0e5c07a872920721d7c9789243142e2dfc4e68bdb11de267401f947d1f5e09943b780b30d5a38d48678b731ac2488a83acf8301ea1d7433f86891c8e1db46d9947d26c21dbc83a86ad26e63ef2686c6d71a194eae9d58760a7fb4ff474253ab9f0636343ba93b10eba32049d580f5072e30e486c8d850ebe09ac3bb876d0e9a1a2439490391e9550f6a1e8a271d7641dc83e8a591caa4bc48d48a229b173e0c916943f1d462dfc3b292f12486295c50b80f511de26344d291b31f0e2b5ca21908b212a406475394591a82362c6359168a19b1d8427c847921994d3e3b086a5269e3cea94dc68109164a6a916cfe715213e0e7f387669ceb1d848dc8d6d09f614043b190e90ec9436661c8ddf0ebd3d2e3b087650de21bbc3b18f2927aa34ec746848b1e95))) (q (q (ReplayFast.packedGroup 6 0x1b9c8d78f3d1a1a3bc4706876f25ca380c6fe93b10dda4c5c3ba909b1a1613247c187752136143c1cb8291204a4edc79592f2a1373e0c1cb909aa22b3e0c88b876f222a1d646c193e10eee496c8d787750dd21b9c40383971ff61d8c794911321365172889d1af27c21ddc88b876f222a1d64373847909a2444aa2ed3b12372517469d8f030dde467a7fdcf83100e1b9c8d7925b27c213dc3bb85830de23fec3ba8e17072e445c3b791150eb24ec4a1e91c3262e1a343449434a3873e0c40386e7235e496c9f084f70eee160c3788ffb0eea0e5c84d93b71a16470c899543da22e1dbc2638e47213650f27fdc7771e523fec67b872f28c648429f0cf8324b646bc3ba86e7071a4f846bb85130a1e43543b18fad1ff633d426884c7253a1ccc6798e13254e50f49c5935d04d63c7470c4cf59ff611e49728cf51d9e50f49ae8e891cee33cc13582c10ede448c26491a29f5b1dd46bb925b08fe1d7423c86e727623eb478a868d0d1219d48e092e49e2b3e0c3ba93b11f5a1ba492d91af1aee4354373847909121d64403838d1e2a134470b91e90db13c563b192e5287a3e0c9d88fad1e2a03d47558d531e5a4f4420e86192605354e6a9927b1e2135de7c1925b237235dc7d593e1235e1ba440393b11bd6428c9ad8d3b2656365472a8f3b09fe4be46bc904323e23cac9b8535b9f06428c92d91af0eea1b9c40393b11e521d8c9ad90d924c9428e7c18775071a35dc356876f0d4a496c37388070e1e426c794876326b64364851509ba3720a449db51b9a372426a9dbcf831c7203d49db876c9aef46bc7c18d77222e1dbc3ba838d27623eb414891a3058203d47c14fab9f061dd41c6925b235e1b9c40393b11bfa35dc7d591172716459c3b78f1d04d61f4c81653e19f0637ac68593e11dc237f43b791171aed496e7c18deb0eca342c92d93e11dc237f43b791171aed496e7c1925b18de1ddc3b28d0b0eea3b0c8d786e7100e4ec46f58eb1272244bc66194851de242243ae8fb90eda35dc13291c099873e0c66190ef1ada1d647878f151efa1d8c3788e2f1b8e484a92dcf8318de1ddc3b28d0b0eea3b0c8d786e7100e37ac135870f272244bc370925b1de2330c61c8d6c98df3e0c1cb87749a173e0c3ba83971f0611e437391af1bd6144c68587771e7a3c7477887750dd231bc657928727264cb2943d2871f163cec38086e098df3f9c37384791bd6144c68587771de246bc3ba8ec326ba31bc3b192ad251a4e0a956cfe70eea3b0c9ae8c6f0ec611e437391af1bd6144c68587771de237f47018ec327064ab470b9412a7073e0c9c18fa69a173e0c3ba8ec3071a342a8d7c7751bd61d548d787651d863984289874d0eee342e685935d1b6539866f591af0eca1dd476187550e9a4e443bb83431cc2385c6bb51af8eea3e0c3aa8807276246bc3b782911d3637f43a6925f0eee1d647d6922d26c2373c105820701ea3c547888eab1e61373e8168f82a45b48b47c18a171b9e4bc44e68d81144e46bc3b78deb0e9a1ddc7708a5720f2419c3738e9b1bfa350c8d88bbd27623f2c9a68c171d46497c180830316fe490c8a68dcb0e12201c8978fab1ab2307c69e9431131a50244e18fa320de516451189a7210626fc83b937d211e287c83d908520ca474ca1f918b26b643646fa51afa35e445c683870b0dfe1d5437388071bd611fc28984890a1e1d744ce87590d5a1d34894877721e24f1c9ae8e7b1b66460474483652672492c7ad518188fe1d343bb87550eba201c37386ff222e341c289850f09121d646f590f1278e4d749d88fad1d561c2c73d86ad2252460438486e927664a5c36f91971f061d343bb91d926ba1d5478a8f2f26123cb405d835d236e4cc40b88f1ea78f3e0c9d88fad222e1ab48949181278e3ccc9c980351aa6156c07a91e91d56465c7968c150a693a6e7c193b11bd60a443a687771f5a3a6c9918c7b26161d649b0847f0eba00d407a93b326023cbc8368d38a6474ec43a687771f5a0a4438587090eaa201c6f5935d1cf64c8c27b821d0ec643c43b68ff320054c2e7c1874d0eee4ec47d68291100e31ec3ac930b01ea3c549d993c4a61737ac7878f5f261635b43b6901b1fb939ee7c18e7b1d861d9487787590dce201c6f592511cf24f3c7a78e47195a39348918f2b26e13d3e23f875d26ba201c9d88fe91bd619d48b3874d0eee3a6c7a78e151baa3a7468f876f222e44a4666803b1f061ddc0d392c51d4a47ec3609352a58b02ec962934903be4e9a666c4b5095e1db4666918327d2464268fd35d05224c8c78e821d0dbe347ca414e799f0649447948e7b1d861d949ae90ef0eb2201c9d88fe91bd61ab472a876f0cea39e47f9931726561bb474687771c9e35b27f9cf830e9a1ddc74d8f4f0522069c87893230eba3fcc10e9277279139e673d8ec30eca395433a86ad0ede1a949288f2926ba43bc3ac86e90dce3fa46f58e7928da1ddc8e78e151e9e0a447af8f8f1c62409499184c9055e3cac10e929d0eda4c1480f52519f0639ec76186e7100e1d8c73c877724a211fc3458fd5210e43649fc4e798eca1b9c3a68583287a391c72a8e78a87b4ec433a86f7262d39563528f3b1c26341c84392f8a4a348b47c1899d0eba39ec7618a57145e285c4e6876525e2490c8a68dcb0ec649444e1906f1446395483291d31b9e3604513907920ce) (ReplayFast.packedGroup 5 0x4e169c287609f033e043b04c8199021d82945c47f0ec148162a78760a4931dd43b08f0f24921d7c902938525163f4c6cf8f81187149263b0875f24923f9c6fe87751e1e3b743b28f13270e394c7208deb1fa646bc7c0813f0ec64d5c62b4fe79fce3c4e78987749fcf1d7c7f38e4127c93f9e7208fe6a35f1d8427b8fd3235e49727f3c7610ebe49247f3877721421dd43b0925f0eb20a449c28fd31f0239949764fe78ebe3f9c94587609fcf1d847f3875f2492377c61c8e311b360dec6f58ede9bbf377c3ba52498ec21dbc88b9249270a3f4a924cf0f0ee9394e7898e529eeb39047ba4f0f8ec23c4c3af8551270a3c3c9248f9aa7af4f5c7c153e5a7ca3e0a909d2131f0530e661c8f829b37366c7c14e4181ea3e0a871c19d1f053f9e7f390e29e270e5c7c152058f923e0a924c761270a367a76ecfe71f061d7c1cb8ec301ea3b743bb92491f364e143b052499f063f9c3a680f524921d8c3459205270a1d82850d38521423e6a729cfe71ca54ec69d88722a35f46bc3b0528ba70a4a2a88bc75f222e3c4a8d7d1af1e1e3f4c29c8e40a35f3c3c289847f1fa54e167c180f51f061dd49c287651d8646bc9f2875ea70b3f9c7c193850e9a46bc9b987750dd21b9c40393b122163ca4874876f27a243943af84ed10024f943ae87c91d864aa487593d5034e511c6c6904d24d609ac98b53d181ea3e0a874cf830eea0e5c7c180f51fce3e0c9c286e90dce4ec43af910b1e5246bc9b9877521d24f54400874d255243ac0d393d1288e3634289926b21364c5aa23c74d2762511c7788fa1223a1cb469f91fd0cea3c7498b826b19c6508c70c8e98a7a33e0c8d793b10ebe20049c2874d0eea1b9c78793d1288e4c5c36b8fa50e5a47f2872cf831fce3c3c794874d26e64ec41cb90e51d861d7c9ea8801288e445c7788f5525523e843968d3f23fa19d498b929304d6508c74c510ba21603d47c1510b9fce1d8c27b8807270a1bc42c1910b0e9a46bc9b987750dd21b9c9d892a31fd24c5c76c90e521d649c424e8dc71f994a8e9c287630eea46bc951880709ee1bc42c18fe519be3392951cf831d864f943af4ce58ec613dc37885831fca339495191331d5e13143af53859f0603d47f38f830eea4e1440386e9235e1ddc1c686e71b8e4dcc8754dc79f061d7c276875d1d861d949b98dc70376069c3b184f721de1d6466c901f226613147238d6d1ebe1bdc96b8d8d1c4d33667c1876309ee43bc3ac875d19b2335c37c9375223e515c77290fca70b3e0c3ba8777071a46bc9b99384a35f1d7c37391af24b64f843bb91151a0e3bc479e8f290e5e516c3b14f3da22a496c9f087771a0e)) (q (ReplayFast.packedGroup 2 0x3e063b287751f021db478992490eba3dd488b876e9f033e0478787749f033e04924875d0eee46bc79490e30ebe4a2c9c292050d1246e47e88e3919023d2c9d850e3a35e438c3ba8ec3242546be3b1875f270a46ba7c0d3851f0249243ae4f819f023c4c3af8e41240a4f5c92251b9a3721d8288bd1170ec1) (ReplayFast.packedGroup 0 0x7c08edd0ee9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1202000100000000100000000000000000010002000000000110100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1202000100000000100000000000000000010002000000000110100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1202000100000000100000000000000000010002000000000110100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 52, 56, 97, 112, 188, 224, 241, 249, 252] 0x1202000100000000100000000000000000010002000000000110100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
