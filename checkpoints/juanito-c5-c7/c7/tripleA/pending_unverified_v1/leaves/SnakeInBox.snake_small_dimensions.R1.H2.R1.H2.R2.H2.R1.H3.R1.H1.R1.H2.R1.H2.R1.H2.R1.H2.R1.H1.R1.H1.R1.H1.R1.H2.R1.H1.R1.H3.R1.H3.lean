import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x12d8aa)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x14d8ea)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x126645274)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15229451885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10ce12266)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x16a2744a893) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13be70280)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1e22c456831) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1308b0)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x18c7112ae)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12fe5827a)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x15a2ac5182b) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x118e2a26c)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x14f69728c)) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ee2dc53897) (leaf 0xec5d1254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 45 4 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xfb5ef3dc)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1528f4)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x13c8c8)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11361f26a)) (leaf 0x1c23746689d)) (.fork (leaf 0x13225c4a889) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0xf21a432849) (leaf 0x145e84286)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1ea2d44a835) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x132834)) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1346614c0)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x11fe38270)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xf21d434839) (leaf 0x157ea854e)) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1822fc5d8b7) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 60 [58, 52, 28] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xf8dea25a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14f8ee)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x128e4a492)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ca2a452885) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x10fe18268)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14167b284)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762d459833) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1318b2)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0x15a23445885) (leaf 0x2bb)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13e84c)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1622b45288d) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11c63126e)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x13a26c4a81d) (leaf 0xbe57523a))) (.fork (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x153ea028e)) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 70 [69, 66, 86] (by decide)),(start h 5 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12f8ae)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15587a)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12d653278)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414825) (leaf 0x11562326a)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xb956b2d4))) (.fork (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14585a)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2dc59897) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x10a60d264)) (leaf 0x1c236464899)) (.fork (leaf 0x1a626c4a893) (leaf 0x1fe3ec5f8bb))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x137e6827e)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12363f272)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c629c528a3) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14b8e6)) (leaf 0x4e01c)) (.fork (leaf 0x1fe3045f8af) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 84] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 95 [96, 87, 127] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xf7de825a)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14e8ec)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x127e48276)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10e615266)) (leaf 0x1f636c698cb)) (.fork (leaf 0x13a2644a815) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13ee764ea)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2d459893) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x102dfe260)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2b3)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x130e5a27a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1d62b45588b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11a62d26e)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x17626c4981b) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14785e)) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 34 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xfc5f13e0)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x17e6f52a6)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x12c651278)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1622a452889) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x11462126a)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x148689288)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x108e0a412)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x12223c46889) (leaf 0x1e23a4588a9))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13f8ce)) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12163b272)) (leaf 0x1ea394718a5)) (.fork (leaf 0x17e27c4d88f) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1f21e434839) (leaf 0x14a8e4)) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822fc5b8af) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 43 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 60 [52, 28, 124] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xfa5ed25c)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x173ee02a0)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x129e4c496)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a29442825) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x111e1c268)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0xee19c31827) (leaf 0x143856)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x10f1b3) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x105e04262)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13365f4bc)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1da2b45282d) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x11de34466)) (leaf 0x1ca38c51863)) (.fork (leaf 0x13a2544681d) (leaf 0xc057923a))) (.fork (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x148860)) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 21 2 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 55 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 37 4 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xff5f725e)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1568fc)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x13d84a)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x116e2626c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1762744d893) (leaf 0x11c888))) (.fork (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14ce9228a)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ee2dc59897) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x133836)) (leaf 0x1c23644c859)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139e6c280)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822c4568a9) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x124e42274)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c62cc538a3) (leaf 0xc6d8630a))) (.fork (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14c8e8)) (leaf 0x5d03a)) (.fork (leaf 0x17e2ec5b83f) (leaf 0xf55e33c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 95 [93, 91, 31] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xf75e725a)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1696cb29a)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13b846)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x10de14266)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x16a2744c895) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13de744e6)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1762dc5a8b3) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x101dfc260)) (leaf 0x1e238468851)) (.fork (.fork (leaf 0x110189) (leaf 0x158900)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x13065927a)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d62ec568ab) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1378be)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x1b62744d81b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x15069928c)) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xecdd23a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 26 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 40 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨⟨(bitC h 3 1 1 (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xfbdf03de)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x153876)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x12be50278)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e29c51827) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x113e2026a)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1b22644b889) (leaf 0x11b886))) (.fork (.fork (.fork (leaf 0xf21a424829) (leaf 0x144858)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x108609264)) (leaf 0x1c23646b899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x134e624c2)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x139842)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xc257d23c))) (.fork (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x15b6af55c)) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1822fc5d89f) (leaf 0xf25dd3b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨⟨(up h 60 [58, 44, 124] (by decide)),(prev h 48 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xf95eb3d4)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1706d95b0)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12964b494)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x110e1a268)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xde19c31847) (leaf 0x14267d284)) (leaf 0x112a23)) (.fork (leaf 0x1762dc59833) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x105603262)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x2bf)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x132e5e27c)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1da2b45288d) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x11d633270)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13a26c4681d) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1546a128e)) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 54 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 41 6 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(start h 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 37 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xfe5f525e)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1857032aa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12de54278)) (leaf 0x1e23b46686d)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x13683c)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0xba56d2d8))) (.fork (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14be9028a)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x16e2cc53897) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10ae0e264)) (leaf 0x1f23846c899)) (.fork (leaf 0x1a626c4b893) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x140850)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x13a8c4)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c62cc528a3) (leaf 0xc5d84306))) (.fork (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1626bd296)) (leaf 0x5a034)) (.fork (leaf 0x17e2ec5b8af) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 44 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xf85e925a)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x16ced229c)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x128649490)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x16a2a452885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1348b8)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1aa2644a885) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xda19431825) (leaf 0x142854)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762d4598a3) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x103e00260)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x2b7)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x13165b27a)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x15a2ac5288d) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11b62f26e)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x15369f28e)) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x17e2ec598ab) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(start h 3 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 46 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x1548f8)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x12ce52278)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x114e2226a)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xb85692d0))) (.fork (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14968b288)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x109e0c264)) (leaf 0x1f23646a899)) (.fork (leaf 0x1a224447889) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x136e6627e)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x17e2bc5588f) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x12263d272)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15eeb6294)) (leaf 0x42004)) (.fork (leaf 0x1fe3045f8b7) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 43 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 1 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xfadee3da)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1776e72a2)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x12a64d498)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1358ba)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0xf21a433849) (leaf 0x144e82286)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1ea2d459895) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x106e06262)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x19a2b446885) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x133e604be)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11ee36270)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ba2744681d) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x1576a7290)) (leaf 0x1fe3dc778df)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 34 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 37 5 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1005f925e)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15787e)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f65727a)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1762b4558a3) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x117e2826c)) (leaf 0x1c237c6785f)) (.fork (leaf 0x1762744d88b) (leaf 0xbb56f238))) (.fork (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14685c)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10c611266)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13225449885) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13ae6e280)) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1e2304588ad) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x125643274)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x165ec4298)) (leaf 0x43)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0xf5de43c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 32 0 (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xf6de625a)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x168eca29a)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x126e46274)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x10d613266)) (leaf 0x1be36c698cb)) (.fork (leaf 0x13a2644a885) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13be704de)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1e2304588a9) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1015fb260)) (leaf 0x1e238468891)) (.fork (.fork (leaf 0x3103205409011221842008) (leaf 0x158880)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12fe584ae)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1762b45588b) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x13783e)) (leaf 0x1c237c4f85f)) (.fork (leaf 0x1762744d81b) (leaf 0xbc571238))) (.fork (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14fe9828c)) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 20 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xfbdf025c)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x17aeee2a4)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x12b64f278)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2a453827) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x11361f43c)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1b22644b895) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xd219424829) (leaf 0x146685286)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1328b4)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x15a2744680d) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x134e6227c)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11fe3846e)) (leaf 0x1d2394718a5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xc1d7c23c))) (.fork (.fork (.fork (leaf 0xf21d42c839) (leaf 0x15aeae55a)) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822fc5d8af) (leaf 0xf1ddc3b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 35 2 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 31 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 60 [58, 44, 28] (by decide)),(prev h 48 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xf8dea3d2)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12964b276)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16a2b452885) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x110619268)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x16a2744a885) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xde1a433863) (leaf 0x141e7c284)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2cc51893) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x104e02262)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x2bd)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13e8cc)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1622b45282d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744d88d) (leaf 0xbed7623a))) (.fork (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x153ea053e)) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x1f62ec598ab) (leaf 0xefdd8256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(start h 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xfddf425e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1558fa)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x12d6534a4)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x1521a41c829) (leaf 0x115623444)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xb9d6c2d6))) (.fork (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1458da)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10a60d418)) (leaf 0x1c236464859)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13866927e)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a844)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c62ac528a3) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x161ebc296)) (leaf 0x54028)) (.fork (leaf 0x1fe3045f89f) (leaf 0xf45e13c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 52, 84] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 19 (by decide))⟩,⟨(up h 95 [96, 79, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xf7de83ce)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x16c6d129c)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x128649276)) (leaf 0x1e23a454869)) (.fork (leaf 0x15a2a452825) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x10e615428)) (leaf 0x1b634c6589b)) (.fork (leaf 0x16a2644a885) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xea1b432863) (leaf 0x13f6774ec)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2d459833) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1035ff260)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x2b5)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x130e5a4b2)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1d62b45582b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x11ae2e26e)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x17626c4581b) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1478de)) (leaf 0x1fa3d47687d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 20 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(start h 2 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xfcdf225c)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x154878)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12c6514a0)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1d22a452889) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x114621440)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x148e8a288)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x10960b264)) (leaf 0x1c23646a899)) (.fork (leaf 0x1a22444788d) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13666527e)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17e2c45788f) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x121e3c272)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xc3d8023c))) (.fork (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1822fc5b89f) (leaf 0xf35df258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 38 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xfadee25c)) (leaf 0x10f1c5)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x151872)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x12a64d276)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x16e2a4538a3) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x13583a)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16e2644b887) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0xce18c23827) (leaf 0x1438d6)) (leaf 0x1f23d4748d9)) (.fork (leaf 0x1ea2d4598a5) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x106605262)) (leaf 0x1b235c69897)) (.fork (leaf 0x15a27446885) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x133e6027c)) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1da2b44682d) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11e635270)) (leaf 0x1d639c71863)) (.fork (leaf 0x1ba2744a81d) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x156ea6290)) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0xf0dda3b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xffdf825e)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x13222442809) (leaf 0x188f0a2ac)) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x13d8ca)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1d62bc568ab) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x11762726c)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13a26c4981b) (leaf 0xbad6e238))) (.fork (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14d69328a)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17e2dc53897) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x10be10266)) (leaf 0x1f236464899)) (.fork (leaf 0x13a2644a893) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d280)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x124e42482)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1c62cc558a3) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1656c3298)) (leaf 0x60040)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 31 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xf75e73cc)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x14e86c)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13b8c6)) (leaf 0x1f23c474869)) (.fork (leaf 0x15a2a452885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x10de14426)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1aa2744c895) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13e6754e8)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e2d4598a3) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1025fd260)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x111189) (leaf 0x18ff182b0)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1306594b0)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762b45582b) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x119e2c26e)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x17627c4d81b) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x150e9a28c)) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(bitC h 3 1 2 (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xfc5f125c)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x1538f6)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x12be5049e)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15229c52889) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x113e2043e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b22644a889) (leaf 0xb7567236))) (.fork (.fork (.fork (leaf 0x1d21e434829) (leaf 0x1448d8)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x108e0a264)) (leaf 0x1f23646b899)) (.fork (leaf 0x11218d) (leaf 0x1622b4548a5))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x13f84e)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x120e3a272)) (leaf 0x1ea394718c5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x14a864)) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1822fc5d83f) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(prev h 35 3 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 32 2 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x12e82c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x150870)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x129e4c276)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2b452825) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x11161b268)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xde19c31827) (leaf 0x142e7e284)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x105603404)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x63e)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13365f27c)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x15a2944682d) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11de34270)) (leaf 0x1d639471863)) (.fork (leaf 0x1ba2744a88d) (leaf 0xbfd7823a))) (.fork (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1546a1540)) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0xf05d93b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(finish h)⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 46 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xfedf625e)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x15226444887) (leaf 0x15687c)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x12de544a6)) (leaf 0x1e23b45686d)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11662526c)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11c808))) (.fork (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14c69128a)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ee2dc598a7) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x10ae0e41a)) (leaf 0x1f23846c859)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1f23d45a875)) (.fork (leaf 0x1e22c4578a9) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x124641274)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1c62ac538a3) (leaf 0xc6585308))) (.fork (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x14c868)) (leaf 0x5b036)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xf85e93d0)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x14f86e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x128e4a276)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x10f617268)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13225442815) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xea19431825) (leaf 0x1428d4)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762d459893) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x131832)) (leaf 0x1ea3646a8d3)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x2b9)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13165b4b4)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1da2b45588d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x11be3026e)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x15369f53c)) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x17e2ec5989b) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 34 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 27 2 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(start h 4 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 46 5 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x181efc2a8)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x114e22442)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb8d6a2d2))) (.fork (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x149e8c288)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17e2dc598a7) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x109e0c416)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1a625c4a893) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13766727e)) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x17e2bc5388f) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x122e3e272)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xc458123c))) (.fork (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x14b866)) (leaf 0x4c018)) (.fork (leaf 0x1822fc5b83f) (leaf 0xf3de03be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 43 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 11 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xfb5ef25c)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x152874)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x13c848)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x16e2a453887) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x112e1e26a)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16e2644b817) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0xd219c24829) (leaf 0x145683286)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1ea2d452895) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x107607262)) (leaf 0x1be35c69897)) (.fork (leaf 0x15a2344280d) (leaf 0x1fa3ec3e87b))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13466127c)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11f637270)) (leaf 0x1d638c51863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x157ea8290)) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0xf15db3b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 42 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 60 [59, 44, 28] (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x130830)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1578fe)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f6574ac)) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2ac5188b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x11862926c)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1b62744d88b) (leaf 0xbbd70238))) (.fork (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x1468dc)) (leaf 0x110a1f)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10c611420)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16a2644a893) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b66f280)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1e22c456891) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x125e44274)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2a4528a3) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x14d86a)) (leaf 0xc3)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 36 3 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 32 1 (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec25b7cb6f0f312f1e5b78796978b2dbc3ca4bc396de1e4a5e0cb6f0f212df65be8786977f2df43c24b7996f21da25decb790ecd2dd65ba874097772dd439f4b87970e1c9a5dccb870e49296e52d8716976f296c38a4b47968e1c1a5dacb470e092dc65b886f697032e043724bb397021b8a5a2cb450da52ec65a286d096872d0c3544baf96861a9a5b6cb6d0d2d2eb65b68694975729243404ba98bfe10625d3c609072d2bae575849116792e9626584cd15d619ec59e4ba3847209045d0c01f0bd92e7e2fc81f1016e03840834b9d8bea2e6e18283a297331814220855e972f182c5cac56f0b392e4e3058b918b06167a5c7c601087e1114301812f028d2e3607d80f90bde182c2f984750a0a16725c5c60d0946173a5c4c605087e14cc2ae4b838b5617425a6c967169a25a252cc82f169620c25becb790eda2df452c4b7996ea2de45c14b7d96f22df43a24b75970e2dd43944b7996ea2de43964b878e421c8c5c2cb850be20a242f74b85809617b414785ee97071d0c3a5875296eb2dd452d871896eb2dd45a3870896eb2dc45ba86f896e32e045b886e697031b7c3708b7b96f6098c2f84b7b806e097c2f64b7f96ee2dfc3dd4b778f5a2d443d74b7f96fe1e743d54b7f96de2dfc3cd4b6f8f1a2d243c74b7f96fe2de45be87890f161dcc3ba8b6f0e561d1452c876b16e71d6431b875a94b31d2c3aa4b6f8eea1dcc39086350e452df65bc8b7d0e612de65bc8a5b0e352de65bc8b470e152de65ba8b790df52dfe5b88b7e96eb2dc45ba86e896e32dc45a286d496e32dc45a18b6d0d7e1b0435b86b90d521a5434786210d212dfe5bf8b7516f22df452d8b470ee21d2c3aa876f0eb61d6437486fb0e161c6c39887450e561cb439087230e321c2437c86e70dbe1b8403382cf0be12df65be8a5b0e392df65be8b470e192df65bc8b7d0df92de65ba8b790dd92dd65ba8b450dad2dd65b88b750d892dc65a18b710d552d0e3518b430d492dfe5bf874b0ead2dfe5bf8b7916fa296c5a38b4516e21d1c3a487370e722dbc36b86ed0dfa1c3438e872f0e621c8c38d870b0df61ba436a8a590d561afc35c82a10bdd29663518a590d492dbe5ba8b710d861b1435c86ab15421a925bfcb7f14b62d1c5be8b79168a2dd45b88b6d0e661cd4390871d0e1a1bf437586ed0dbe1b5c36186c50d6e1ab400a868f0d292de65a28b790db12d163668b450d9d2dfe52d8b7f0e3d296e3888b4f0e252dfe5a38b7f0e1d2d1e3808b470e052dfe5be8b7f0dfd2df65be8b790dde1bc436f86d90d9a296c3674b7f96fe2df43794b7f96fe2dbc36e4b7f96fe2dcc3654b7f96fe2ddc35a4b7f96fe2dec3504b7f94aa294c3464b7d96de2de436d4b6f96e62dbc3644b7396ee2dcc3594b7796f62ddc34f4b7b94a629443454b7996de2dd43634b6f96e62dbc3584b7396ee2dcc34e4b7794a2293c3444b7596de2dc43574b6f96e62dbc34d4b73949e29343434b7196de2db434c4b6f949a292c3424b6d949629243414b6b943a181c50d4b5f96be23c25b4cb5f11dd2d9e5af88ec96cb2d7c4754b6396be23a25b0c8e716bf17f44724b5d8012196c0054b5b801219640054b598012195c0054b57800a19540034b55800a194c0034b53800a19440034b51801218e40054b4f800a18cc0034b4d800218c40014b4b800218bc0014b49800218b40014b47800218ac0014b458002189c0014b43800218940014b418c1217fc30d4b3f8c0e17f430c4b3d8bfe182430b4b3b8bfa181c30a4b398a36002a59bc51900152cd628b800a966714540054b318a26002a597c51100152cb6287800a965713d40054b2989e6002a593c4f100152c96277800a964713b40054b2189d6002a58fc4e900152c76273800a963713940054b1989c6002a58bc4e100152c5600584df00112c4e00584dd00112c4600584db00112c3e00584d900112c3600584d700112c2e24680069613122c0034b078912001a582c487000d2c0e24280069603120c0034aff8902001a57ec47f000d2bee23e800695f311840034af788be001a57ac45d000d2bce22d800695e311640034aef88ae001a576c455000d2bae229800695d311440034ae7889e001a572c007089a0012571c00708960012570c0070892001256fc007088e001256ec43900052b6e21b800295b310d40014ad786de000a56ac36d00052b4e1b5800295a30bec0054acf85f2002a566c2f700152b2e17a800a95930bcc0054ac785e2002a562c2ed00052b0e175800295830ba40014abf84f2001a55ec277000d2aee13a8006957309cc0034ab784e2001a55ac26f000d2ace1368002956309ac0014aaf84d2000a556c24f00052aae12680029553092c0014aa78492000a552c23500052a8e1198002954308c40014a9f835a002254ec1ab00112a6e0d480089533066c0044a978332002254ac19700112a4e0ca80089523064c0044a8f831e0022546c18d00112a2e0c58008951300240c4800a950f00240c3800a950b05c40024a8382de0012540c16d000929fe0b5800494fb058c0024a7b800a057c0034a7982b2000253bc0cf000129d6046800894e7022c0044a7181120022537c087001129b6042800894d701fc0004a6980fa0002533c04300092996020800494c700fc0024a61807a001252fc03100012976017800094b700b40004a598042) (ReplayFast.packedGroup 6 0x28c26b0ca1f1ac2182c6ab860d187a28826b0ca1f1442355c2b8860c9ab328945138d5919af335c3074d599ab235843054d7581b203aa6b3cbe51acd35ce479841311e935c6182832c9adf160c61b4d6d84fe0e9a6b5c64503d535a61e385f69acf17341084d65825217ea6b1c38b01be17da6b0ca2503ae289a6afc305075535761d585f49ab728fc5204d59944a30545134d57943e2f945104d55820e17e26a9c2ad0bdd35460a186109a9f02a40568b3e9a9b347c6a5c6690acd35260da8b3e9a8f18142828d2c9a6f34dc3074d458e6e0a7c39c4d4381fe182a6a0c7cf06461f4269fc605187234b269ec0fb0c1534ee309831f046e0cd269cc10d0212043c30785f71a6f160c6954d358c1e335c6954d338a0a17ca697c0f91a5d34c62eb860c9a5f17cc07d85050c152e060a4861f17cd30e62838c390c152d165a28b809a5b15943024d2b8bd2183a694c8f3082e23d2693c297053a2cf2692c035008e32d2691c5eb0c1d348630785e50cde17aa68fc5610c0934762e8860c9a3710bc3014d198bca183a67cc2ab0bdd34066808cf89a2f174c3064d158882132a649c30d1925344e25d84ce9a2317cc11f850d0659343e0298059167534363058475182a1682685c533087e1582684c36106ba2cd46074d078a6214dc682c2150c19340e20f84250c25340608b83e70bf133fe3018afb160210ca67ec4910962133a67dc115023217ec67cc3ef0bed33de01d807299eb14c42e74c5d80be317459d4aef899e2bbc2654cd799ae164c2fb4cf38ace19ac2af4cf18a6e0dec2ae4cef8be200d403a4ced8c0a32a42af856109ee33ae2918b4099d310fc2228ce782a2180a539c5ed003631445398a99167d33965cd85f499c70b942f84ce18bde08fc23d82a899bf14dc0db8cc10ab9337666e81fb0c1d33762d685bd0c1a07dc2fc4cdb82a6180a530ca610c3e2e8266cc5a30c15335e60a81d90c1529862f68a6114ca006266ac07b0be1334e15885ee99a32c2c59e4ccf8b3a182a666cca9192e2ffa665c30506b933261c2838b198f04142fc4cc596f600d46488602998706040bd84cb198310fc3014cbf8be6027c05085ed197b08e41964cbb86fa10425f2c1c917ca182a65cc12f02a132de30585030b3932d603985f0966f180c2928b37086532ce2fb838507f20f22658c1110212044c30785f90b5617a2657c22d0c0a14c43064cad82ba157a655c5f105c6198c1724ca98a8614ec5a04ca78996133424e84b51679329615a82bd0c25328e2f88c65167a0ae41714c1d86363072650c25304ae184a64fc5fb193b0df42044c9b8c1a08a40f88c998432193c10b4c978a9215045a04c95822a043463383850bf1324e14983a2992314cc1be835c983f17dc60f83c8991f182c2b7859c97232e443054c8d8be60c741b983329917086c3064c7f98fe267a644cc7f133931f663e89f2990f31fc4d04c8598fe268a641cc7d13e932062f8849505820b8263fc99916aa266a63ec9ef16b627c263dc60d03ea085a63ccc65167a0e241d54c2d868a30b263bc1110bee044408681150bf20e141e34c41988226da63acc41136931ce62089b898e331044dd4aed8be20b7c1708aed156e2cf2637c2291726183a636cb59032131ae3068161042e2a1459d4c6987061572633c3d90bf1319614082951679318e25484a70c1a05f43014c6196a607140b04c5f86ba0d9c5988c2c98bb0b0c03085f898b717c425182e098b310242fd4c578ade15dc62ac2110c19314e20485fa98a305343004c4f82961802626c3e1081d312e5f4859d164a13f45a04b95972a182a624c2170c19311e2b78577188b084c3064c438926126c59e4c4193622d5c4d94c3f8be608e41808334987b073461dc57d0be930e60d3850b0be530de2d0860a986b1814194830f05fe2cb62af855d164e2cb45a04c3389722cf2618caf9053a2bdc2fb8111185f179c3074c2d867a2d025cfc3850bf204345cf4c2b8bea0e141d44c1b806617b2579c38507512fd630785e3160617a2612c10d02123094307856f0bee160c30284fd0b4a11d42f74c25821e04240868c2501fe17cc5fa85050c092fd630785f70b0617cc5fa8af31682169c2f4853b0c092bce307856f0bee160c2d285f306422bcc1e483890c1e11a460d4c298abe1812579c60f0bee2bcc57783c31652178a613caf716793096307856f0bee160c2d084750bdd308e2568b3c984317dc1c383250791307e5fa8c1d86422d0260dcb3d095a16a42f34c19867e0d245a04c17895a12542684c158b1a16142fb81db0c1d304e11f832c982305f42518210981f0c541818b40981b18342b785d4981717543064c0986120bf45a04c0783e616f43074c05816e02e459f4c038bf216cc16683d8980317bc14b827f055d2ffe112860e97fb18142a184f70ac92fee2f78025005617b45fcc28b05512fde111860e97eb17dc18d838707912fce22084450c02059409f8be697e311045c781650c012fbe07985f697db10242fd4beb881217ea5f4c5a10c152f9e0a7860097cb15dc0e785f497c7291c52b4b4d969a25ca5f0cb4d12e12f7e5a6896e97bb2d344b64bdb969a25aa52cca5910792f6652c883a97af296441c4bd594b220da5e9ca5910692f4652c883296ff2dfc3e64b7796ee1ee25e7cb770f6d2f365bb87b497972ddc3d94bc996ee)) (q (ReplayFast.packedGroup 6 0x2d826f7cdef1bb137c66f88dea9be737cc6f64e099c123812705ce0b1b01380e701889f1c0d383643d8e0c94b329646ed4bd997b237ea5ebcbd71bf92f565ea8e1297a72f4c70a4d839b0620645e84bc98f3e2f225e0c77717812dc65b88b86976b2ed45dc4b7196e2296a5dacbb5176d2dc65b88b46976b2ed437a8bb30d762ec25d7cbaf17561a4a66eccdd18793a6623986009d2f15c474acbe50c1931e663c85f4965b2cb43024ca7982e329a625cc4b0c1530d61958c349b6f04346db4d759aea17d2634cc690c0932fe04a8cbe998b00cc6624c93992617d2685cd0b0c093a4e20485fa98df08b46374af395e617d25c7c441171d3a465bd82649ad735ac3054cf399e61812747c40f0bf53a3608185f89d17087c3074e8987ba17e2743c40d0bf52d2e5a583709d0b159c3024e83881617ea5a4cb4905dd3a061ea85f89cff0f5c2fc4e7d8bc6183a73dc2e30be139e600c85ec9cef02d42f94e758b3e182a739c3db0bf139c61d285f49cdf0f2c2fb4e6d879217da735c3c50bed39a61d485f49ccf0e9c2fa4e658b9e1832731cb57091d39865ae851c9cbf08843074e5d8862180a72dc4330c05396607585f49caf0ccc2f94e5583d6182a729c59d0c15394610c860c9c9f0cbc2f94e4d866a17ca725c32d0be5392619885f29c8f0b842f84e4585be17c2721c0770be1390615485ee9c7f0e8c2fa4e3d80f217c271dc1550c052d4e5a981609c73055c3014e3780ea17c271ac2af0bdd38ce00e85ec9c63005c2f64e2f8ac61812594cb35165138b606b83950bed38ae2fc8acd159e0f6a714c23b0bdd389e305857309fa3362712c42d0c05388e114822d0c1e182c2bf859e980f337460385f89c4318342b785ce9b4f18142ae8da70ac1387e08481110bf216ac3074e1d8a9615343094d978c0a1104284855c96532ca46cb4cd78be630741994c15982a335a70dc5f5050a2e7270ccb4b01a1385e1a2852906d12d0e5a186bc9b07360c4214e159b062112709cd83108d384644688909c1f22344494e0d911a223a705c8b51171382645a88ba9c0f22d445b4d819b022322702cd811195380e6c088c69afb35f44c94e019afa26426bfcd7f138537fe6bf89c09af735ec4f54d799af227ea6bbcd77140537f66c188489bf7360c4254df9911a22526fbc88d112d37d644688989be722d445e4df1916a22fa6f7c8b5118137b66c088cc9bd736044674de99afa26526f3cd7d132d37966bf89c49bc735fc4e34de19af627b26efcd7913f937766bb8a049bb7360c4264dd99b0223426abcd5714692dde5bb87ca9ac335845114d599ab228a25bfcb7f0fc9304e60985f29baf0d2c1a08b40982b075c60a860a9bab182c23a85a09ba706e40de8b3e9ba3343c0824dcf97ca071c2ce4dcd875617d26e5c4710bdd30e661c860498d314146344dc98be614146e3c383065937162c18cd89b47368c2f74dc38aba181255cc5f507522ae41d14da388ea368a6d5c35d06c22b246d54dc1847217b26dfc23d046e184a6dec5f301e617da6ddc37b0ab930ae5948b409b6b2dec12d8ce90bd936ce55f8b3c9aeb024c6ba4db78212043c30785f70b06179a6cbcacd1681368e6d186049adb17d41c4827f0755368e30585ef08d611946d180fb0bea03d42fb8d910be6082432f820b1ada17c46cb860f1b6e172c2bc8db31b5e348426384ad1a4e2cf415883891b6a0eaa6d9c28b04fe17b459e8d9f1b6536de29885d89b2f182c6c885f301f603d42fb8da31ada082432f820b03e217e46cb8db71855365e07a85f701f617d42fc83850be217bc23584650be615e46db83ab05160a9c13f85ed167a367c2678b0507aa17cc1bd83451b73307419a4db781f60c142fa4d6d8bde17d41428d6d0c1e07c42fc8385060a0eaa6b6c5ef0bea0a1423584650cbe35b46db8db903e234846d78d970af20e8a6dcc5f9070a0fdc1608c669b6f17d41828c789adb17bc23584650bea131c2568b3d18f235b46cb85cb0bde17d41428d2718f20ac46dac32b065215a26d9c4ad099d36c62fa8305075536be2fa8ca91b2e36b61c383aa9b572cd45a04da9870e0e926d3c4ff1951369630781f10bf12e6e5cd85f49b47182c07d80f50bee17bc0ff82090416359c6b68da188ca310a6b6c5f5071235b26cfc43f0c0600d46744d9d870a0eaa674c43f19d2366e09786029b330ae41608b3c9b2f0c3c17f8ca89b2b027c2f64aa5813e17d2558c5ef0be217cc17182df154e2b045588613046e0ac4552832e9b27044c20085f69b2303fc3054d8f81f203fc6c6c5f50ade182a6c5c3810c0936262f985f518560ccc2bc8c1c9b0f0eac2fa4d858bea0eac1d183870ae632a25dfc2ab0bdd2df619e8364975b10fc3024b6d80ba2cea5b7c74b0ea12dfe5bf8b7796ee2dbc3ce87a896872d0c5b68bab0cfe19f45d6868f0c3a1a425b7cb6f16fa2ef43ad8759177e1dcc31b87749b0718144208381107d36066c085f91b0617ec462810f118536066c0860f118a0fec4614d83918a34044614d81918a33ec4614d7d931a2d4c4c74d7f9afe180c6be860d093e26fa6becd7d0be226f40c089be9aff35f42f889bf02fe26f26bec9bf18c626f26bdc9e716b227a26bcc9f90c0a30e44fb4d7793fe2d745004d579aae17e46bb860d1466301c5184d77946228cc6ab8c3d8b6a17e26abca3319ba) (ReplayFast.packedGroup 6 0x13044e54a9b953638e2789c3051cae0edc7344f119cae3c3e59483649e1b302472b4f0b9c8e0d3c7404c5d98ba331a6c9cd930c1d309e5828c269e1328446e98a0e9e0f183c782c10d0bf13c0e2378d149e03182c2318e7515ea134277fc2c505762cf277ec5f31cae19847274efb97a6216277ccbd11aad3bde7688bd09deb0adc15f86129de723cc09888f49de3200405d87fe9ddf04bc01c8e309ddb2c1459e4eeb825a31b2774c60b06ba317c2808ee79636333a772c12b16a53b8e23a8cc297032e043004ebb98463aea770c43d09953b7e61184d09dbb09047204ecb8a0a3b2a57bcaf717493b6e4008dd70ffd3b6612a8c1906bd3b5e21f8bca98370a141458c1b0be13b5635b8e290d713b4e4278d6310a13b465088c97141d3b2e61c85031d962fec3004ecf87ca0fcc6d24ecd8fa202ac3e74ecb8c7639da764cd51152638626a8c13d1aa1308e25a8c229d8f013c0268b3a9d8b10f42668add0ad132e6301803919713a8e1b28b7d1d453b0e30585730a02333a760c5f30c1613ec73a8b2b1cad37065c280471b82390275fc75b00b61d6275ec907028a241275dc4d10cee133265cccb90c053ae629a852f18a939662fa86431cb13a967528d2c984f2aec6134eb78b0635a275acc1d1c9d3ace6678e750ada162c59e4eb18be614246094eaf8a422d02592cccf164a30da756c5390bb13aae305847b196d3aa60d1819f167d3a9e508854f141d3a9633c8c289d470d145a04ea182662cea74fca5d001a18425a3c919122a2edc5a34e9d81ee17da5a3c931125a25244a28e071b0225fc4be8b471c0227746fe4e9b87c20fb46d24c3d8c0a13dc6968b271ce92dc61f883e31b492d1601285ec96df07c43074e29804e38a42f64d77808a012459d4bcb899a2bd45d24ddf82d211dc3054d798bde08fc67c4bdb97b625e26ffc925128531c6492893c98e723e44854bb5976a24425b0c8f91221380e7018b609c1b219c7064c7d98fa21526c1cd8310a931d63f6880499131fb44054deb8f861f525e4c7c30fb52f065e08bc89bdb37b46f58dd99bb22ed65da8c8918ea31cc6388dff18fb31f4641cc831af2377c5e58d7716de2d1267accf50c192d0e5a18b7097772d0c5dd4b7596862dd25d9cb43176537b65a18dec9bd72d0c6f54dd9968637625dacb43176932265a18c8898eb2d0c63a4c73968631ca638cb4318e137fe5a18dfe98fb2d0c63e4c839686320a6bccb431af1377e5a18dde97972d0c5e54d77968635da5a2cb4316892dbe5a18b6e975716541234bb18b7e106a5bcc5bf07312dd65ba8b7897672dd43b14bbb97762eca5b8cb710ebd2ece5b8876496df2dc45b74d579aae28ea6acca151ab12f465098d589bc337845064dfd9bfa28326f3cde717a137ee6fd8bd0968f379c4ea4b4d929e2d326edc94f1bb52ede4a68dda94b7247449a4bb9923624d26f7c91d126d2d7e5af890296c72d8c4814df59bea37ba63fcdf518fd31066208c7e970f217c43a4ddd90be21da52cc81514b135fe40a8d7e96ff2dfc3fe4bc796fe1fea5decbbd178d2de65bc8ddc96e32dc43a74e13947a29025d7c691175d2dae3488b6a9af735ec5054de99bd2384a5e8cde913ad38066f489d09afb35f47004e159afa2732709cd7d13a5380670089ce96e32dc439e4b7596e22dd26abca2f1aad356650c8d589bc327846f04dfd93be37826f3c9831bcd37ee4c08de6969b25945a64ddb92c62d325f0c96117c1381e4af8be097bf25745ef4d8192b62f7a5eec95917b938164ab8bdc97b725545ed4ded9bda24fa6f5cdeb124d37b66f589229bb337644864deb9bb224225dacbb511f537665da88f696bf238c5af4b6391c22d7a5b4c8df16d12d9e46e8b6696cb236c5b24c8999122d8a5b0c8d716c52ed65da8b6099132ed446c4def916637ba63fc8b11bdd37c64578df0990f22b46f84df3915637ca642c8a91be538264538e089c1722947044c7598ea382a701c8a11c152ed65da8e0298eb2ed44514df5911637d2620c8891be937de4438df69c2322146fb4df9910637e2707c8811c1d31ce6398e109c1b21f47084bb5976a3832639c87f176b2ed44324c7190d22ed65da88529bff2ed442b4a59905629626bfc82d14b12f664148bd89bcb209c5ec4bd7904a2f5a6f1c82317ad2f564108bd497a7207c5ea4c7d98fa2f4a6c1c81b17a52ed65da8d8298fb20745dacbb51005320e4038bb5976a1faa6bcc7ef176b2ed43e94ddf8fae2ed65da87c097972ed43e24bcf8f4e2f3a5e6c7a5179935de6bb8bca97931e845e54bb5976a2f226bbcbb50f452f1e3c18bc69bbb1e045e34bc58efe2f125e1c77d17892d165a28bc297831de45e14bb5976a2f025a2c77b176b2ed43ae4b6f976a1d825bacb7516dd2eee5dd8b6e976b1d345da873a96872d0c5a24be394862f8a6b0ca4517c52ebe33e8bae96d719fc5d74d599ab22dac6b04de19bc237726bdcd7b1aed37866f08dde9af735ec6bc4de19bc2320a6bdcd7b18f937864f28de09af7278c6bd4de79bce378a6f4cde91bc935f66be8d7e9c0338046ff4de79bce31c26f4cde918e535f66be8c409c03380463a4de79bce26ba6f4cde9135935f66be89aa9c0338044d44de79bce32126f4cde9190d35f66be8c7e9c0338046444de79316379a6f4c9891bd135f64c38d7c9c0326147004b6191aa))) (q (q (ReplayFast.packedGroup 6 0x17c261ecc3d0c153f7e6ce85f4993b32742fd4ef381fe3bca7bdcf7b0be13b960b38ee49cdb39b42fb4e3d9c7a17c2752cea50c093f766b18d549fb717e408681f11aa93f661da8f219e4217ca7ebcd6b0bed3f562828e529d5f14ac7574fd3887e369c295852119523cc47524af195e233627e8cfd10bf530ce2588c329fa30e0c5f54d739e7a35cc3014c3b8942132a74bce9718753f3e2fd83e11d0d3f362fd83ed1d0d37566ea860a9c5b213c7168850981b303457e8e649c9339242f94fcb8bee349c7354fc996f600ec1ae4b6d80aa2db27d6cbe11f5a25f46c08bdf1e7625027e3c5871ce93b067608ea29f8b2b1c56683649cdf349c7374fc386ba19041b44eb79d6e17da7e0c5f90b5639ca692cd250be13efe2f68099006a009409780471c612c7e58f8ac716813ef66df8cf8952b18342518d1c952f2a5c54a8bfe9f7711d42f74c7b8c1a05d463d4f538be232d466a81791a1d378625184d09bcf128c2f84bb7976e2524703897f128a36044be8de7128238144bd8de91bc227644ee4e099c16382444e8e0d1f723d4a7c7c5ed175e004c5b54bcd979a3e3a7dcc801068e1ffa7d6c97f1bce38047d64fb7850e2cf27dace4b1c9e0c1460e8f4d0be9392672786671c913ece29886049f630e346c34faf88c611a459e4ef38c1603cc2fb8dd50bdd3cf679e8ef30bd93eb64ee8dfc9f57308c3074af79c822bdc67c4ab59c822ad467c4fa98946132a769c84f10a23b4c1c885f89f4f20043ff8fa5868e03042fc4fa3871a39a27d0c5f90b1616246cc8c2d1cfd3e7e2fb8e6f0cde39aa7cecc431a393e6e73a8f99878233e27cbc1b718a93e564ee8d5913b635ea7c9c5a90c1d3cb67968b3c985734747328f1d0af230aa7c8c5ef050a39025e7c4410c09300e2fc83851805296622086049bdb11143024f6d8c1e0fb42fb4d498362352255dce451576338a57bcab515ed2b0e561835d06ca2aa43094b47878239d27bacf750bd92bde57b84cc9f0f391c55b8f869edf16ac6174f359e6a3dbc5a34de99ede37a26becf6f1af93b5676a8f6d1bd937667b68ed51bb1320e76a8f6d19052f1e5e38a589aff2f1c6bf4b439daa2d0a5ddced517752f267b68bc896eb2dd45e74bb39daa2eca6fdcf6f1bf52ed67b68ed51769379e7b78de69bc33cd46f04deb9eda37aa6fecf351bf935ee79a8d7a9c033dbc7004e159ede385263eced51eda31f27c7cf6d0f8d3e367b687c896ef2ddc3f14f0f9cae32fc7874f8b8052392a7c4ca711c6530ae6c98c1d185617da55dcabb15fe2cf274bce97039a182a7c3c4cb15de133c2348eec9f0b18142828b8897cb2f942e28c0718913e0e6118b3d0b7630ba7c0c5f11b3239ea618c60b08ce162c5f44e1f9b26387c6184f7f887e18127bec3430672184a7bdc03502f632d2773cb7b04ba3b9c65a4f79982a160c5ff4f77884610743094e7d8c1e160c73e4f758bde0a0c7ba4e7f8bf239fc3368e809eeb08e47204f7381f217d42f78385050a399a7b8c93b084e24e25fcc5ef04722fe2638cf3b18e12ef62d98d1c96e717c42518e7b16ff309c2684e2d81ba38b42fc4bc796ee2f1c3f487e716fe1f3c31e87d096eb3b545ba87750ee62dcc5de4f3b92a23cec4a94f6f934a3dbc3008ddf134d3dbe4d28473134d3cd65048f47140d2dde5bb8f6d9eda17b479a85f30f7e02743de4f6d8f7e0c643de4f358f7a0c2c3df4ed58bde1ae435b8ed5048217ca5bfc7e116fd2ef65d98bbc9de73bcc79a86009e4f2dec7934f6b847e39027b4c5f304720c1c7254f6780ba0b2459d8b5518853d962ee84cc9ec7160473a4dd58b063752763c7371d8e1ce27b0c60d180e394261fcc1d187d3d7e7ac86029ebb23cc09b88f49eb717cc72b8e4f1dfa0c2c7ad4dd19ba217e27adc5ed006a3d427acc60d02f631527abc3e108213d560f28cce9dd7068c7754f5398ea360a6cac03b047236547a8c23f0c0208e42f680471e9f090411c8e3b8bda04bc7184cdb99b6192471d4f4b82f22cea688c0fb0bde344430285310c1a3d1c7a5860b1a5e373c62a817b0a66180a7a6c0ed0bed3d2e07d84750c15344607c86050bde17cc65785370a6219ac29985230c161834301850502f611d47118c091c96344411c86010bda367c2654d198aa63462711c605045a182c27b8e229e9317e46168e729e8f14dc3024ee782f6180a6c9ccfb1b252c5e58b8ee69e8b182c2c48e7498ef2bd463b4f43899e19cc2684ab79c8a2adc7234f419ba62ffa782c5f518ca31e45738e3e9857387c0848c2a996732cc7824f3f920e192c4824f3d91e604ec47a4f338bea3ccc2f94efb9c16202477d8e0e965721644354efb9df621aa658c9c9139638ae0c28183167530ae6158e2b19622cac5a04d4d9a9a181279dc93b0c9a24e26a5c605162a14ec6a58da69e73308c2674f378c1e2d04654858f1a5534d629d8d349e6b23cc20a88f497072e0c3064db99b7217ca799ccd71aba0e1c798c4f909fe2d02797c90702822412796cb551a1d3cae21f8e249e5313146904ee583963b92793c2dd196938f666a86291c793c960ce8b3e9e4717cc7268e4b09fe3072790ce4d0cd239225a4c4bf169133de252849f094633dc3014f1f82e605dc59d4f1d8b62169c7834c2b9c5630aa78dc1371c6139b61fb85831cd93c665418e389e2f2d5459e4f159392) (ReplayFast.packedGroup 6 0x3a5c0918c489df33f442fd80ff0be63be45bd8c1b0a660dec182835c9df33f442fd864701fe03d42fb8ef90be610fc148827f1d763d4c6998cfd17ee397c0ee8c4906f6127c6e184cb1a1613fc153830506ca2cd46dc4cfd99fa30cc59e84650999397e699860f087e2fdc72f81dd03a2312410e849f036206dc0da84cf15de415459f8d4d167a17645a88c97163a33fa7a9c27f05220a2c1428fd10bf6191c07f90290c0203d42fb8ef91ea63aec2f980fb087e318c0bd80631986133c5778cc9054630cc59e8bf71cbe3054735831b06423abc67f8e9d163a2c847344e9d8636325c6a64f53887e2e1465a8cd51ea6318c0bc81751fc63ce45308e9d167529862f68a6514c131860998c609ea72e146b28cb518c610fc79c8d8b0be6133c2658c33054e397c79185410a42353277cc43f052209fc306852f093e415468e4fd19fa2182c148827f1df210fc23a8ee309962f2c24f8be91d2e31240938c9ea0a7353c7e54fd19fa2414c14585ed050a0a4413f8b85087e3aec74e8c9f024a03fc07a85f30bee3d4c1828cc49ea73d4c65a85f918c605e40ba83e1070a41547fa4e9d8c1e2d540e98b3d19fa2fda75dc43f1d763ce27e8c29104fe3be6306843f1df2127c82a50538c8e414c1138fd10c1d414e148827f20a618327e8cfd11f9a3a742f95053893e414a75dcaeb08ca3aea591cd1f1b862c8c6845055899e2bbc5818b3ca0a710fc2678aef09963ce459e84750c1e2c0c30582271df318342978ef894df08a4116860f0c16308c23a84d494db0e7c148827f0be635c466b82a7046e2c742698cff1fca2cf2579d00f202135c66b885f2951731245458d04951f3f8c5478af3167e29b45378d549bab08a41168dd50c1d41460bd8ceea09f3f8c04c8e68a08317b46118ebb099a180c5c78bf1025e059c8204dc79b8e17ca5facbf5167933ae2968cea996f11bc65b504d93b23c547d6504b92523eb680f8fac9f633ec42fa4d2981f217ea5b0cb750f3a3b4c6b9901f0fba1fd44068de310b621b46fc8bbb17862f343ec87f110122f4c42c886b1c1e37cc5b388ff0bf2227475f8e0b16862d945e088fd1bd6245463a892d1b06252c7068b4d1c062d844948fad928e3eb279ec5f901b63e32766cea30b6230227c6c5f900a6331a69dcd3b0be534462e48d109d8f351476385f69f7314c454a4bc7845611d473a4d7f96ee35fc5e38fb90bf12f1e5bb8d7f178e38b6778881696ef2dd45bb87dd1c5a17dc7c68ecd0fcd38b65ba8b770fba3e346a087e89da73b4c71685f49ae735cc3008f3d1a52180a6bfc8111afd412618a85731c7d411e58a8b0f0be630747904b758f3a2dd2595c5f5060a2bca79ad01f0bea3b4c430880917ae216c4368df9190a2d9c47f8f3511fa2d947058c751c1e2f5459550458bde2cf4693846519f1410e1938f9e9ebb119459e4d299a523d742f650419c66313e5328b3a9ddf3bbc2f64fd984723f646a94b818c0204bc0ce8d511702313c0ad80230c2140fe1dc8e34a07b14143024b31983a2ca45988e2ea07717d41428e3ea07340a43024e6f8c1a149c7374af58c1a17dc68e8e6f0b662cf460e8af51cd540de57a8b3c9cdf18342d88d1c985718342fb8d9318563c1c7374dad8bea0bfc6d65035939230cc4e5503380b638da818c2cd0bf140be0e98e54a05b378c5eb902b902e3bc44044f3f923224c4499891f1e7e244a814c0ff0bde03ec60985f4a04f074c5fb50259aee3d4a811c3b7075e30ba7cbcf970c1940860db8f589b97372c57b4f078b6616a47834c138be614241bd830518253d067a0860ea03f25dc6f68974a03b395c5678d5c99cf0694673501b86f23d5a673cce70c093dbe30783f71edd406630585051721405e1c1841099cf11043004e438be202040288e4295372a6c6734abb9c8a2ba455d501581e603fc5c985f6a02707c47284cb3822232ca74ac37d08213a5e74b8e949f6718347d98b8a9df717e444d8fb91df5307e2f884a11d4d3f862fc85f7070a3f842fb8b11183d3f862fc8c2d1fc23d2269ccb391a712d165a28e3aa02310fc265500f88ea17ba806c5ef0c16119c71a8af917d1402e3058d9b88ea333a5d0cba10c3e39e2773cb7b1dce09842f68d9b1c613f865858e889a673d1c2978d0499b3141466c4bfb8c16333c5fd8d3299b7045c67d85f70802183a54fc5ef08ea390277cc49f1a393a9e1308e449c27183c7098ea71df12a763018a9d153e336a631cc631fc217c2804c5ef1a4e38d2803c29b0532328268ac4a31a2940161168c9f0c0940065bd90009923098464850039b1603545f5500198c601c47224b7396e638d27ffc9211e7e247a7fecdc31646347a7fdc37d1f913fe630684930b5234727fbcf470a623d627b0c60d17ca193c7b04eb18be6392c7588fec9843183c2fb8d691842349c6548bf49feb33542f88f53167601546334c1f8b12307a7f9cf471fd53fc62fc8c2d1b323a243388e809fdf165c6914ee784b63b9a7f6cf4f0c013fae302843f18d13fa60db86029fcf17c46318f809ab317bc233829d1c693c3e1858f0e9587101c5614c2b985618326bdcd7b1ab12dde5bb87f89f1b2ddc3fb4b7596ea3e327f2c4b3096e184a7f1c3190bda029c18b85f49fc312940c0860c9f6b3ed42f94f839f06183a764ca991d913f4e7e986049ecf01547b34ee79dce)) (q (ReplayFast.packedGroup 6 0x3bc4306904d051617b47e88603006a0a14148827f170a18142988dcb0102020c79685f318260c141bd8601025e3c7c6778cd51f3a3a5c1d0857916a639bc2e18c431ece2d546878e7f068a0cf47988d889cdf17cc1bd860d0a62347482a8e6f19d23c8c6c48f4f09f203247664f9d81f62caa66ac6030c0204bc2f983050c1a00d42fc805700a601647728e970af22d4c6878b5519aa3e72772c5f90c06180409783050c1a39946058493188633748228b551e9e2cec5a98ee502ce39a41c58d55153a03145478365017a2e0278fc28b0bda3f4430186051e5a304c300812f0be60dec182904d1b9618342988ef1006a0a4413f8b8518c6018c68e8e6519ba3a5c1ce857919aa3c7c6638e6f0b663c8c69382a709a203d457a4cc7998e3a345338ba099ab2d5466a8f9316792e862f9837b0bda2e8471980c500520d9459c8f229e5b03fc8264f5d9f2a3fe47ae4dcb8c0a3bc414585ed1fa2180c01a8285052209fc5c28dcb1826180465a85ed025e17cc1bd83050c1a14c401a8c6302ee34747328f2d1d2e15e43078e3d19aa3c7c6878a650bf238cc73780291e4533565aa81d302ca2cf472a85af1872335a6e5c0ff20992f3e5e7823f1b953cb668e8f2d19a93bc682680f50bed2d4e0b38b529f2b308c2f68603006a13346778ded0882339c300812f004a38e4541904099f7339c67d4d339a661812826c5fb17d60df43024b319b4213327e8cfd10c092d960748e68955b2ab41b04ad395a62d944898b31125a243c4a5904c9c03380470a8f94a09b24a48264bd59c6e2f4c5ea88171de231d278bcaf916792ebe2f68b6b175e003c00886109f5b252c5a68faca0631d645b690311e2d38167028c1a9df72d9c5694b6d8eb62db43ac4d6997a638da575cb4317813e8e17f8fa29ddb2d945984d7390c22eec5e18bcd16ea1fd45bb87d90fe2203c5ec8ecb10e235fc7088df516c617e444e8ebf1de2321c5a18b6917823d246f58a5b1ae52e865d085ec99f730e46e14ebb8be635c418284ff09f23a8a6bdca171af531de08885f7167a349c63b4d1b892213545808d1a9fa33f44148827f1d76183c67d8e87021a17e408885f7070a33ec21f829104fe3bb45758465053a35a2776c1110bee41542678aef1dda32526b4ced71ad13cd630585052015332e1bd8cca9ae735cc79a4ed39da63bea5e6c79d1799407e80f8bb69c133b4c7044ed59ae63b4c3ce8ed49bb33b4c3ce8d731bb1320e3ce8c8297b7407c5ed4bc18f3a2f025afcd7316bd31ce6b98c729bf7407c6fd4bb59da61e745da4b639ae62d8a63ec79d1da631f26c1ced31b0535fe6bf8ed3170d37767698d7f1bb938de7698858966335cc47e4c1ba03e25ea5bacb750fbd2dde5bb8812a0a73b4c42d4ecb9da62172569cd7311fd3d266b989009db3407c4be4af7a03e25fa801cb750fb93d4e74b81c71cd134ce50b8e129fa33f446998f53180e0a4413f8ebb0c1e07c480185f90a66182c23a843f052209fc26584cd174a3b5c64f8491096e12cc5f48e271cea0e7c1ce850509ee2bdc2f98ea31db23d24079837f15a6184c5518fcaa0073f446998f5304fe0a4475d860f03e217e40f6865d0c1611d421f828b0bda0a4413f8ee309963b5c2488be91c4e39d41cf839d18ae30e428284f715ee3d1c0da85f31c52400c04b8e771d96414a801cd8b20063a8a699cd3316f6306c2998c9f01fe17cc1bd830506b9412e496890f1296412a699c27f05222e141428d33196a3aec3078fd1166217dc71b843f051633f47a981f10bf23f3c07f90290be6180453a8a6906f63f92534c60101fe17cc041860f03da19745348a850bda31b473c8c551e8e35346e98e8b03be07440e98b3f012229847508c6a9ba717b40e081bf1ba6024474f8ba09cf303fc2f9860f03e234c42fc4a75893e3abe6d184ca966303d407b85fb0be60e0c7494a6d811e026c59f4d319d2e071c5954fe58a6610fc13f85f3060a0d741b2825504b20d1419c8f23054e08dc2668fe5174931860b38c609ea7183424f8f529a6734cc2998c63087e3f44148827f1e723d4c30781f102f617e469885f71f9e03fc07d85f3060a0dec5958a6d06b934ce631843f1fa20a2c2f6829104fe2e1479c860f1ea619740f68203040e05ec69885f71a6617ec07f90290be618046368b31023e2bcc26584cf15de0c1423c82a7167a3c848238b0106423abc72d81371df22cfc04880cd14ea39e2598cc631fa23d4c69885f71a6617ec07f8b30a05f05948174b3184fe0a4421f8f390c1e3f447a9865d03e217e46998d651b1617cc1c28c070996133c57782a7167a2c147408b3109f213fc6164b318be6370c727852b166134ce74d837d082134c607a85fb06fa3a4a7a9c60d19ba14bc68e50318eb63afc8184ef983a2067472a4c6d8386068409a81b5014631b2536cb7d06ca095412c834506723cc45364f2d8c1a2e0c2d48f2d0bf13f467e885fb04fe10fc77c860b08ea3d4c6988af31796127c5f48e9718913436114860e9a6309fc148860b08ea10fc75d84cb0c1e127c114860c9ea73f4477c8f53183614cc5bd860b08ea10fc2fd829104fe318c0368f3909aa183c6198d3104522fdc6b28d0d1b160e7c1ae4f538c1611d42fd828504fe3d4a698c60b0c1a14bc2b78d3117d240de58190369ea710fc5c284cb1796318c24f8be9196a) (q (ReplayFast.packedGroup 6 0x182c536850506f6351c73a83650bb632a41a08acd1b6e2d4472b8ea9167e00945a280af1d923142536c5ed0c0204bc2f98025168a023c5368ea918a2354454c8a9301a6042c70c812302023122748c603035e06dc7a38e970c0217b401a860b02f6403c677822919363d842fc904d06fe0dec2f98025168a29b45ad8c2d1d020d7c16682cb1d2203cc59e82670bee0a745d5858b208a090c5518e6a9797182c2818441179639d2755c60b170a0a1414585ed0c0633bc13f8eab17d22c946678601179630e427e8505025e2fec6f6855b0ab233a42f98e3b1c662a6c62881b71fc629b452e83651d46354454c8a931bae17e4069810b1c31413e3058b85051617b413f856f191e3aac5f48b2509fa14143008bcb0be6156c2ac8ce9168a06dc1048fe3209e0d947518dd70bf230947ee4b979a0e3a1c305827f0c1a15bc3028475172e14142f985311cca310c6188bee9a0f327c302504d9e8e30f47514e87970a0a147e88603051617b4743904d1a0e183408d8f7a9a0f341c743828b050a3f443018b850bda3dec08d904c9a0f0a2c13f8291050a3f4474386051a0e183c7a185f3170a180c2f68035184641346c98bcf0c0204bc7fc8c630926310c6d08cef099a37b46748a9b1c722a0c8208bbf208a387c2fb50418bda04bc0148f4f1c6641045468a711e493fe63078c231e723b7c2328b3d1ff216a468c4f43970a17b47a18c631b423e527a1cc231e723b7c7a18ce708f21804601c025171d341e5c282851fa2180c14585ed1d0e4134683860d02363dea683ce87209a04442fb810d0bf22e141428fd10c060a2c2f686051b260a4413f8d0702f641446018b3d18ee119426884cd0b8e110464a860118c23d9a683ce87209a2e141428fd10c060a2c2f680350c0a0a44683810d0bf204442fb83850a6230ac631811b1969341e74380ff0be530ae6158d1c9d0f41342fd8d011d0d413614585ed1fa2180c01a828504fe2e148268d070c1a05ec595822d20a2403c30290370be614145e78601025e318465781af036633c46f6830506f638e47588f8b150638cc5388a65167e2cec0ce8bf2995f315c6748caea06f03fc595cc9d0c09341e8268b85050a3f44301828b0bda00d413f8605193a11d42b78d0702f608b482885311656180409790370be61414182837b0b4a3ac47c59033182a2f2c71985f919d229c45be81b30412367a81bc60501fe3272683d04d1fa2180c14585ed006a181464e8d0708ea15bc2f985050b4a3054301828b0bda0a4413f8b850a62304c182837b181639943008eb11f16337481b8c63188604bc71984cd0b0229c4674860f151a08ac6cfcf411a8d341e30280ff19392cae2818441195f2f2c2d24fdd9fba17e2778cd8b07063592826d04d051617b47e88603006a0a1413f8b851de205ec1168cef0c0a32bc2f98c13060a0dec300812f18c22cac7a385231fee341c6cf8f53150a2b3c1538029174a372c7194acf8be6392c7268acf1e612cae5c2828b0bda3bc47e8860302f60a148268cef0c0a32bc60986010be60dec182822d165640c47cb8d3101ea17da7cbc5ed02f6318409785f3006a31547cb8c491f122d5475d8a85033a13fc0148dc31c662fc46275031965632bc3f382850eea09fc1488b85051617b47788fd10c0605ec8268035196a33bc3028c130c0231848188bb317862f345ba87f516ee24842f9837b060a40d43a58083010208b42fc889d14ee015c02c8d0f18463b1c0b28b4317822f243f8880f205a2f648298ecb10e6377463f8a8b16be070c7a98d63170208046cf8da7099a2b3c1538f20970317e46828d55035e06dc5c0836496bf3cbc44e85f914721f9c2f9822d17c605ec5168f971892285c40b81011c261ffc4048bd31c6e21bc6fb8c8716be2ee43a589d901f603d409288610bee21e44698d4116d22d847a4891712612a2e2fc822d03e2326c6828a8b1ea606bc0db8d6306ca35545c0c0bf017a2e02595cb85051609fc14882851fa2413477885ed0c0600d40bd8cef0c0a32bc60986010be60dec18290330bf22cac3078c2316fa367c5988f3896fb0a2c2f68603025e17cc148827f170a06dc7c48ebb16fa067415380291b4e41046f68f1896574134778828b1fa217b4301817b0c0a32bc60985f3060a0dec81985f90c0208b45958e9701d208141078d311f46367c2fb8d4d1b86075427f8ccc965741347788b8505163f442f68603006a05ec3028caf182617cc182837b206617e4300822d01f603d42fb8b2b0af217345aa821d1b3e3aba5aac1b71f122d6c7514f898bda04bc2f981b3035e06dc59f8ebb00523e247a75033970a0a2c2f68fd10c0605ec3008c61025e17cc142803519de08b4148827f2066343c5aa8165167a310c53e902718463b7c2d48f39054e17647318ded19d2392c72685791c7206dc27c8fc508522d02813c60f03e2409a53ecc3314fa134426782a71bda392c61c8be6995f03fc8264dcb96aa313a53bc6010c1e08b40bd85f900ae07c464d8d0f1a0a341c5458f5302ca074c0d781b706ca358c5ff8d55017e29dc5c0cb81167d3bc6826828b0bda3f443018035050a0a4413f8b850c1a3bc46e5822b195e18143078c231ff22cf45aa84650b223dbc2fc8f2d196a33bc7ae8e430106015c02980591a1e17cc609813906f618047728e9716a53cb66318ede9b97) (ReplayFast.packedGroup 6 0x3792801d0030fe92f865f08af697bf2f7c76c4bd997b23b2a6f2cde51d952f5e5eb90529bc7378c8294bc5978a2f327e4c4a31f913aae75585f89c97392c2f94d539aa617ca6cecd9d0be93f567ea860aa09341242f75051a0a217c277ccef90c15404e11490129f1700947c54fb99f7218327b0ce971ec1359e6318d669fdf18147f7837d188a2faa825c60112423cbc8254e8388ca11ac59e4e4b89fe0c447254c45824e3fba621c60b08ea34bc6674fef8bf63fbc2fa8b8d0c0932fe2f78cd31c8211ac6934dab95f6349a79fc9311e7e24827f7cfef1b5632fc30283831d25371e66983bb1c9933ee61c8cfb1b8d32fe0938fef9fde182c32385fa9b67309c5828db31cd53fbe2f78dab1fde3a5c5a685f5197e310c6ca8603188a17d45a68d950c063d243024c458c1a19743028ee31fe63112621ce91153d32fe3078cbf0c0a3fbc2fb83ed188636ac1c18e82997f18142fa8dab1fde3a5c5a68e910a0a0e0c65f8e59008e17b411c8a9e9887049c7f7c5ef0c0a36ac2fd8fef188618342fa8b4d1d22141468d8bc70b3234448248fcb1b2a08e411f86030bda180421f849f013e00cc02380291a9a370c26a8e3106ee2b7409b8dbf1cb62aac7124fcb8b323a447204d1b88ea183c6d585050bf63fbc3238b92988708b411486051c13183c575c50508ea2e4a7f7c5fb0bea03b42fb4d5386f63da27a4c475172d381e7038af696d32da47a44dab9b56327c3024fad92523eb26d5c5f501f217ca5a6cb4d1b56191c3054d1588e234526d5cb4d0c8e17bc7488dab0c1a354c7f785f70c0a14c46188aeb0a0a17cc70485f51cce0e246218e6495d711d46674e0981f22d32769c8171da6382475f8aea99d327244e584c3097a184a7f7cd530bde2d343028475199e141407985f29aa736ac3068b4d0c0a354c1bd8d8f0be5354e2f78d530bee2d347f7860f08ea36ac30686050ade17d47488d8f1a5e2f1c5c486031eb60f0471a4c19983233a26a9cb4d1b5618342b780ed0be93fbe2f784750c0a3fbc2fb8b93169a36ac306856f1a5e17d2674c25106c530862aa8d209e770fb42084fef969a36ac306856f01da17d26f5c60f0b7234da6d5cb4d1b5603e46f55049853238d27dac3651d463ed26f5cdab169a08a43078ef31b5637ac2fa8e910bde41245a684751c461814114860f1d2e15d47f7812101e640542fb8c390a0a140c2cb86011e763f8c1cd8c0f06260c0c5ae853b0bda188c0128e7718420ffc1fe8ce906fe0d442ad8d531a36180a6a9cb5d1aa62b947e58d4f03663baa6a9c60f18461332674c5ed0c0218146768d0b1bda33a279dcb4d0bde11d474882290c0a361c79d83b11c6933a6301817b025e33a40d98a729fdf17d42ba8dab1bd63a442f79049169a11d471182290c1e181408e8121024603cc80a85f71872141428185970c023fbc7f1839b181e0c4c5ae853b0bda2d1401286031cee342c21f8c2106ea0dfc1a883ff1a37346c6938fcb1aa6353c5518243026a340c1228e5d17622ea27f7c5f50aea3a442f79049169a11d471182290c1e18146c38d851ada0e1c6118b411fde34842ad8b3914de3f44793835e9fdf183c30283651d46375c5688fdd1952301c7f78d2c9a6f183c1fb8d369bd72d342f784750bea388c74886050a4633ac6078d87070e03cc2fb4dab8bde2d3423a82290c1e181474885f30a0a388c5c985f701da18142f9850506f617d46d58305203a33aa5a2c5ed006a2d1252cc605045a182c2818e750452183c302822d0c1629647b28dea9e7717d43078d5d1b0a0e246118e7c969b17ec5f5837d0c09376e6ed8b4d1e762522692c60d053a0a5c6938c431a3a2c0c2684fb59bae35527a7cb8f0bd936ae30285f5209217cc18285051a8e40746544deb8a0611046794f0f8922126459e4e919d22191c7874d978c16119c7b14f0f8bde182c23a860b1e1e365c2fb8deb172614143024d978bde3a1c2fa80ed1d213ba616c8ee89e1f3c3c6f5837b0c093c3e748860f04521834115860b0c0a37ac28285ef08ea333c74b8e751d0e17d45c28f0f197e39642fb8d8f0a62370c21f86031b2a3d6c1e08cf89e1f183c74882290c1a08ac30586051bd614142f78475199e15ac2988d47187a3c3c6cb82d91b553c3e6c78f689b2f37ac748860f0452183430285311b2e1804115860b0a0a17bc23a8ccf0ad63e143018d471d0e17d45c285ed1f7e00d47878f4f02463ed46928b3318c6345a787ce871e1e17d2748c6050bf637ac1c18e929a2f183468b8d1d0ade34442fa4eab980a2cfc0fc8d54a09f127c8084bcb8b5617625cbc49f087e132a5e1cbc317992b4e24f90109bd737ac3024b678cba31126f5cdeb0bea17cc07c8c9e9bd73a1c2f74aeb95d637aa617c583185d38de2c08e74977b18342498bbc996f32dc3054fc998c6127c65a8fc90c052f4e6448bd31c6e21ac7078df31c122d9c5694d07817e2cfa7e8cc6309a93ab624f8eac9b03360476c4bc1978237aa743c27f1d0e2e141428fd10c060a2c2f680351a0e2e5c0bd8cb50c16403c3028bcb0c02413c041808105223aac1cf839d1d2233a462b84cd04523eaa748c60b0ae63a5c2f686030c0204bc01a860502f632d48078083010233bc7a381b3036e06bc748860f184613346f68e3914be29b42fc904d06f6156c80a85f294db17b4300812f0c0a))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc298837d1f92176466e8bed19f63f0c1688d5499f72d3c56a860b0ade3a3416c8b8d1c7d35565a782e71d0e17ba5f6cb4f15aa182c2b785310bf2304c1be8fc90bb233747108e8d184a2fb46aa8cb502f6180c7a485ee9aab176466e8d55169d304e7468b4f15aa182c2b78b85171a38fa5dacb4f079a0f441d682db0bb139a65bd80cb06b93a361be8bea9aab2dec1ae8d5500d2031c7464d558bb2337465a80c701963f746aa8b6d01c639a25f6cb4f169a3a4410683ad196a031c7ee4ad595aa049c1be8bea9f8717e47e182e700b63a3256ac5ef169e2b542f9830517da3a1c64f80fb1c7d2e5e631817b19e92b5607f8c9e96672ccc6074b23969e2dec01a8cc116452de65bc840497db2fb456a8b970be6406c07a85f6972f03fc5f6c37d17d52b561be8ad5024a2fb256ac5ef169e0df4298856f15aa2e5c07f85f3060a2ed42fc857b1d2e3a1c6098e950c0233ec6b58e5501f617dc65e8c151aba371c1f483eb1ada17b41d783b1005208dc6628e35171e11946d084cf1b662e247b68b5697133c142558ca105cd33ee5a78e951d0e17cc182837d187233ec72b8b890c0636546ae83af01ea17da5abcb4f1d0e15bc07f857b1d2e35ac07d85f71aba371c6b683b1005238d45c784651b42415459e8d1d16ae409265ec5f3197a08e461c8dc71fad2e5e1be8bea9edb35ac8178f6c95ab2ed42f78ad5169e3a1c23c8b970c063a547208e3501fe17cc1828d951aba0ec407a85f695ab0df45f54bb5969e2ed418285f301fe327a5dac5ef176a2b545a7853106fa0d942b78e971d0e36446928dd916722cd41a58e951a0234fc6b580fb0bee35746b683b11fba38d474d8da11a3934961b28ad101f635726ecc5f31e62376472b4ad58bde2d3c298837d06ca0d742bd8e8708f23a5456a8e351c822abc5508ac31dc2173469280f50bed2ed61be8bea964f2c9c7354dd98af22ca46964d639ac617e27c7c3bf1c692db673285d9180e08726b0c389167930fe2f98c3f1d6932f665e85f29a6734cc6b04e139c2635826adcd5b1ac13d2e1e08cf89d273a4c7a58c4894f724844968a7b16762db47c78dd9176a24ac4a38bdc9d2705d40f78c4897bb37fc5ee4fa790021ffc7d38d06969f17d45a7860b01fa03ec2f985fb06f217d45a7860b01f63a4a75cccdf0c093fde7fb85330c0529ee53d8cb120952d3e5a785f30c0a0dec75c85fb0c0a3d5c2f78ee3169e17cc23a85050bea3fbc6e180fb171a03b408d8be50bee3e645c486029f3317cc2828e751f3217b42c1860f0b1230542fa8dcf1dc637047f78f5b006a40f41e083b7077a0c7471a8cf9208a0c9c7a88ec50126029469a81f10bf23ba46778c67058e0b2c6df4dc39d7217ec5a785f30c0a14142f785f51eae11d46e78dc11b86180c7ad8ad301f603b473a85f707823e6467c8e350bda36541938f7b05b20d7275ccb4f0be6181428285ef0bea3d5c23a8dcf1dc63fbc75c8c530c053ae63028eb91fd5314e5a785f30c0a0e0c28285ef0bea11d462980fb171a03b473a85f71f3632ea569cfef1fed370e302843f0a66370a5a7c5f501f22d3a822cf470a6231525a7cc9f0c093d5e2fa8f5701f22d3c7ab85f501de3f3c2fb4c43988617ba5dec35d06c22c646164f579eae17cc5de837917d53d5e5de85f50be62d3c1bc8f5701da17da5decbbd0be6411430586050a0a17d4306900f15a617bc73a86031b2a33e455a85f70782392255ac5fb01da17d25decb4f0c1a18142988bbd0be60dec822860b0a0a17d48078ad30bde39d466786030ad615b47ad8ec1064e33e455a8f16a08b17d482280f10bed41162f9904506f217d407d85faa08b2d3c82283e1082141162fa80fb0bf53a662f782391d320a3465f4e998bde08e474c4eb59d6a17ca74cce9920892d3e3028b4f176617d407c837d0bf52d3e5d985f501f22faa5d9c5f50be62ecc2fb80ed169d2ece2f786050be62ecc1c1860d0bea2f145f1860b08ea39d477e86031eb60ef42084efd88ea2e5a5f1c5f3070617d407d8bea978b2ecc30285f3070617d46978beaa05f40bc3054bb38be618141bd88d3113a17d42fd80ed10f2218c3f385f31a82400c2fc8605171a183407d860b0ad617bc23a8f451db620345bb88711c22321c5b48d7f18822d8c75f8bb30e9635145a18bc50fb21fc44048bd710da37e46428efb123237bc51b8a2b1fde2f8c6978b911ab6355c73a856d1d2e14c477e8ad31f32276430189530bda40f401a8f5b1aea205c18e831f183a0f046bc8d6916ba33e4300892110d608f401483271ea204bc4988e0f1c6630cc0528ddb1c161dd459f8eed17823af448a8c75121e24b46c18929129638344a38e071c0636046398dff1c0a37a44ee8dfb1af6276c70a8bdb206a33a476a822f16d53bf62f785f3170a011c2f682391dfa0f046694d359e82351a75acf311d69366e6cd860a9e3b043466d8f1d1a6a183a5a7cb4f0bf53c362f98c1d1e1935e62f98d79047e0f047244d7d87fe0ff46df4c3386ba349416c8e349e8b182c27d8f4497bb2f7c6fd89dd1bd231c67028c7117b92d3e1bc8e929d3309f465f4ddf9bbe3a62715ce2b169e30ca7ccc5ef1f3217ca7cdc597077a3d6c2f74f9984723e6477e503d8c1617cc2fa903d1b2a3e6c7ad4bdb97b635f26fdcdfb1bf92f765ee8c1a96ef2ddc5ec4de596ee) (ReplayFast.packedGroup 6 0x3ec6c785f30bde413c07a8ed10bee17bc2648da1092635b414b8389197e0c9c61a8e6a9e4317cc1868f209da340342b7860b01f6363c2f985ef209e03d42fb8dad0af23b447988cd78be60dec1828cd69da340346c785f306f640346c785f3060a3b4428f8d1d1bbe40342b7860b207218046d18ae501ea17dc07d85790af617bc8278d8f1d2e35b459a8f1d1b5e39842328b3d161210847f4821c9b5f17bc6ce85f91aba3f7405b838b0c1617cc6d7860f1df23aac63685ed04723c841da8cd296132c245808b451cf53c76806856f0c1603d42fb85ef209e03ec6ce85f90a3e15e46c785f31d2e043478e860f1caa36bc69f4b35a01a15bc30580f50bee17bc82780fb1b3a17e46ae851f1d2e02ec59a8b391fb92b9628f8b11201a15bc30580f50bee03ec2bc85ef209e363c2f98e97060a36746ae83650bf20e2c59a8fb5167334fc78e8e549da340342b7860b01ea17dc07d85790bde413c6c785f30b823b441bd83051e662ce41b24ed19da240342f78d8f0ade182c07d80f50af617cc572846516792b962fb83051ad93b4680685c5146e170466e85790ade182c07d8d8f0be617bc82780f50bee36b47688d451a8240e44908879145a15ec3a587e715ca16a42d785b316062c1c7838b0b1ab6272c49d8e7b1aae3a344698c1d13b2415421f89531d6a1dd46b98a1717a13ad673d8065199236c260ecb410bee17cc60e8f311de23ad472b8d2d054a0e6c593504f9d0e2d3c2f885f501f6182c13d80ed0bee34bc8068b851b1e17cc82784750946180c7598ee11bc212bc5828c5b1b7a3f8c6468fbc9b7b2d3c62d8b7b0bea03ec3058d2f08ea39d407685f7201a363c2f98fed06f63d2a743c2851d0d403680680fb0bea03fc2f985ef060a40ea727c19d0342301281dc5f5207638fc743ce870be140362f7860b201a403c6678b8d0a0a393c6de500d8a62182c2f88b8d0bea386c14285f3201a399c07985f7186e11b461884971cf6176455f8cd09c9f17d43058e87201e30dc7334c3181e617dc61885ee9ce303fc5a785f3061a03ec07a85f70bde3a1c11c8f211ce231861da8cd29e9f3d3c2655051a0a205ec6304c3f81d239c27a7c46b1e712a7e54f8f4e9e4308e47904d13887a344a827c475209d392e2f982391c9630fa65cc603036e32e27a5cf4b1c9d2d1e2f785f3047e11ec7278b4719f12f7e57c8aba9c5338a476e85f29bff37fc5ef8c711c0133966b38e449d5b0df43024b97982e319256cc5f104c217c42508f869f5315d42348d6e9fd717c46508e44a037318c6f38c54993b03c464f4cd999b2182a7a6c38f1b0d3eb648b890f12623eb27ffc92f125a3ffc4874ef798c6301c2e38c489bcf3a346f34adb8be22cf424a8f8096cf18345b38c549fe73fcc3014fcd887e30ea64fcc9f0c1e3f342f98adb1dee3cec7a64adb9f9a0de42f94fcd993e183c07c80ef1f9a17da7c7cf8f1ce93ede13d8fb698d318141c18c6915b6351a7f6c23f1fd9327e64f85f301f232743024c9f86f2327c2f78ac30be2182c5f5841101da17dc80d83e907d611d47f584a31f52378456c8fbd18b62adc5828eb30a0a18127dec5ef04a6401c7de4feb8bf2183464d90130c063d1c7f54c9f9d2e327c5c68604993f32743024ef786f2316262ecc5d0bf129ee06188169e7f246479f4aa58bda2e141428aa51ddd37be8018de510e238446438b691afe31045b1880d1bc621b46fc8c851df624646f789151266376c5a7830d061e29ec77b4ac39586049c64f8604953f08e401485ec958718147468ac3153e2d3c2f78e87172e11d471a8ead19ca409c2fb8e950762337a813c0f30be5339674685ef169e2e5c54f8ead1d0e3392561cc9f0c09337e74b80e91ccd3ab63068d079dc6312254fc6051d1a183454f8e9b1d292a7e54f85f30bee03cc64f8604953f18145a785ef1d0e2e5c54f823d08ea38d45508e8d0c1a3b8c1c185051a0e3ab46678c571e8e337c64f8e95060a2dc47628ac29a0f0e0c6834ead8bee03d464f4b97972e182c75680ff0be53ab675690271c5536a617f8da8a04f0de479d4e2b972e182c07a85f69d5b18145cb860b1d5a03fc2f94ead8bde2d3c7438ce5172e183c5a785ef1d5a405c2fc810d1d1a18341c18d070c163a1c62481791c56409c7498d0f1e7a33246af501787c2405a756c60b0bee03d45cb4e2b99862d142358e2a968b318c0bd8cc1099d2e5e64f860497eb183c1c3838919522fd2609ce9701d238fa65bc0e91ccd339674b80e919c9341e74d841098c331846874e8d9d1a18127d2cfa51a0d2b5674686049ed717bc2388f6a986f40fc61b4d6187360ebc72b4c3198623582746cb4f1d1a0c4c2f683050be60c0c7f18ad50c1615bc298837d196e18040128c13172e2d143018ead087e127c7a48c4b16463c6c59b4f4988ea17ba591cb4f062617b40198b22972f182c5c280471cce17bc23a8e95186e0ecc07985f698270df45f54e8d9d1a04945a78ad50c1615bc6098b970c063d242f74c1398262d3c56a860b0ade3a346218bcb1969304e6098b4f15aa182c2b7853106fa104467d8bb506d12f2e5a7853115aa182c7468c130ade310c5e5837d16f63fec734836906ba180c67b8ead16da0f4c5b24bcb969e15bc5a68cf7179634347104c43970a310c71f4c139d1a04946098e8d15aa182c5a785f9184a)) (q (ReplayFast.packedGroup 6 0x376c494894b128e2f846838a2d1aae2f447d68bdd139631cc2588e031d3238345d78c8318fa38b46c14d078c1a079c6834ab181ea17da752c0f50bed2e8e6248c63202311d48084af398c62bca7b9c0f31ee617da533ca671745402e805860495e32bc46674cb79d2e32da7aace971ea92b76302843d15ba30a26b1c3911ac5358656185f50bde3a1c6ae860d162a17cc30285050ae6395c80e8d6115ae3a943018475036e359c2658ee115613a963028ea5195632a45608abf079e336c5bc8ba6a033404c3074add95ba133a58ac5f51d0e38fa80dcf472036132a64ccc990c1937562fc8c9b0c1d36ae64d85f89f5318142f985051e22351a7aacddf1ea93a467488ac30bf53a46748860d20161812748ce91169e17dc114860f045a3ea461185ef08ea3002748cb4f1d2236ac6ea8b13162a40646078d5ca033181411682290c1e40645618d28a03317dc2f9901908ea17ba6eacb4f0bee2d347488dd5045208b4302860f0b06389c7d48ca91a42301c6238cf30b6e2cbc742859b201133ce114860f0c0a32a45a084f719e536ae5a785f7169a3754114822d0c0a183c2c18e2707120e1c6548d21180e311c6d58b4109ee33ca6d5c605180e311c2db8faf0999311e5a7843f1982180c0db8c469cfb17dc5a785f9070a39f46d5860d1f9e3f042f78e87187e0eb47af8b4d045a2d9c302860b0c062bcc2158f7c9ebf2d3c2fb85f9070a17bc7438e7d1aba0eb46d58c3f1f9e2dec7af8f83201e356474785730aea38d460090491c522abc804829b1862039407385f31ed608e47f08f510c0217b471883f50c0604dc12a8f0f1eee36fc21d8e5a9f0717dc2fc8b4f070a39f47e085ef1d0e357407d860a9ebf3d1c3328f5e9f9f2d3c7e780e7169e17dc2fc83851cfa3f3c5c28d5c987f3a5c61f4eb788ca40225b3cb4f0bde3a1c2fb8dab0c1a17e41c2817b204206dc5b3822d0c1e182c7d483f70b063adc6ac82971f053df65a785ef1d0e403c2ba8afb95f640227e7cdab0c1a39f45a785f70bf20e147e085ef201a3f3c7be85f3200a3154302817b0c06318c2f98b4f1fee33041bd8e2506d2385c58e833d19ad31565a78fc10be617bc6ce8c55201e03ec3054c55969e0e143068fc10bde3f3c8028c551e8e3a1c7b586011c6a30045fc8edd053a17b43028ccb186a40840648e310c0604dc7878f2a9d73141475c5005a00a08a430586050c1e403c80c4f7d969e17dc2fc8e7d0bde30c46ce4afb89962bec2664fbf870a4032810d0210c1936ae74685fb1b56182c32386051d1a3b442fd500d9d0e0eb26cece871b3936ae80586049cfb2d3c1828e7ca017402c74685fa9f9f3a1c66f4e7d9cfa17cc2fb85f9169e0e147e78c31169e03fc2f7860b1d0e11d47338e35099613345748daa9fff24547ff4deb8c1e32a46f54e8fa01e390280fd01f17a139f62fc85f71cfa17ec7568e8e9cfb181473e900d1da21832806ce7d201a17e42fb8b4f070a181466085ef087a1104221843f1d0e18043018305062617cc7df8d911cce41247208e3517ca2a847be8e7301fe3e3a660c17b19812b2618283130be617b40d28c029f533ea43054b1f9d5a3162732c60d09463992747c5fb07c23a3a6e2ce8d0be2128c1714cdb8bf2336c2014ba78bee17e406f8ba6968f2d1c3054c35986a2d3a552c283154936a66d485f49b2311d46c84d6f9ade182a809d0130c1939b61828b4e9f832b0c2fd4e7da01a17e42fb86051cfa154c2ab8fc1045a08a4305860f1cda37145fe853b163d3f065a785f9070a1834805860b0456183c1fb8fc10b5614ec5648c0b0af23cda73ed00d0bf217dc3028e7d0c1a402c298860b0456183c2d58f29170539f611682290c16183c1fb8b91098e39f2736c5f7169e0e148058e6d1a1a1832806c5f90bee18142aa855b201a2c6462685fa96332c642fb8b4f070a191c3058ad5187208a45638e6d0c1d30e680584f70c1a2d041148deaa01b2d3c2fb85f9070a403456185ef1d0e17ec30286750c0230e46f68fe31da218347338e97209e180c7ac81b3035e0c1418985f30bda18fc0128035025e29cc73b504f887e1812806cac30c0a34bc2fd4ad58c1a2b5480585fa986303f464f80f90bf52b2e2f7858b1f6e4022805cb4f0ade402c7684dd59baa17ba606d00b171a17d2805d00b045230342f884a30a623992805cc0d0be2128c80585311cca08b466784750bdd402e27b84fd181a17c4307853120162d045658e870bdd2b2e6978e3f1596399a805c5a709461762606cc0d2016183a606c22b181a3cd42f74c0d845208ac7488e8d169e17cc2988c0d1cca126c6948c311ccd402e8058ef30be5402e3238505201617ba768ced10bea03ec3058b4f201a17bc2b6904f08ea2dca66bcf3119ad3b46806856f0c1640e430080f50bee03ec2bc857b0bde413c6c785f31d2e3b44735829d1b4636746ae85f907163f641dc83b5076217b45fa8cb31b42172c0f88fdb18da0dec7998b111f6931b62fc81f10c1631b47278c05205e3be40b38dd116e53686806856f0c1603d42fb8e6b01f617bc82785790af6363c6938da10be636b468e8f3119ad368e8068d8f060a17ca68ec51f1a3939ae76885ef209e38d261acb7b0066332a68ec5af1a3936868068ed10ade182c07a85f70af617bc827849320113f662f78fd90be53b46806856f0c16) (q (ReplayFast.packedGroup 6 0x3d42fb9039152e234a664c10d03e233227a7cd9d0be940e65cd80fb01fe03d481c86030c0a17d42f985ef0bee3d3c7e9831b070e3c3c7cf4f4f8c0a0dec2f94f0f887e0a7414b8f0f1e9d40e681c892101ea17dc07f85f31a821f9c801903b0eea1d2c2f78d4517762f0c3ec8a930be23afc5a18c5f101e2ddc6f1887301f621846bf8bc119122f544378df71bea2d8c43c8df91be22da452d886b1c1e37cc77d8f3f1bb6276411686051da228e45cd8a171e2a17d474386011cda205c769830506f63bb448a8f591e8e36a464d8c7b1aee17b47b48e4b1e4208e427c84ff1a960c746698c19087a110c14c8d3a9aef18046bb81652096384c51681e90a0a33c47c58b8e9aef35dc2f84da98c0a03fc2f9837b01f617d41828b9b0bde3a1c81c860101ea17dc74b81e303c2337c6d48e7118c22a7c6d34f5982f635048018bbb17861f6475f8b4318be203c5bb8de310e635fc5e08c8917aa21bc6fb8df516c637e46f88b6914b621ac7078df31df63cfc6ed89d914723d6468281c303ce34c40f88a2d1a662f4c5b08ebd1f4d39b681d85f102f640e449080f50bee03fc2f98d410fce400c3ba874b0bde35145dd8bc30fb22a4c75f8b4318be203c5bb8de310e603ec4308d7f178232245ea886f1bee37d45b188791bf237c45b48a5b10d6383c6f98efb1e7e376c4ec822d0c0a3b4451c8b9b1e2a17d430081b72042341474b81e703e207d47388a2d1a6617b4736889d1c163bb448a904b1aef35dc8284e6d9cda3efa81dc60501fe17cc1bd85ef1736181407d85f501fe17cc07a85f72076180c250843f1fa6132c18d82ff208d40ee81d85ef15262e6c302822d1da203ec2fa8e8701fe17cc07a85f7173a0c1470d8d5d1d2e3d846d68c6119363fdc11b823d1b4e0d941ae843d15520b546be8d2b0a9a38748038b48973b40ec07f85f30bde03ec11686051da217d474390211d2e2e72823d047070e0a947cf503b8bde2a4c5cd8605045a3b4407d85f51d0e03fc2f980f50bee36b47e986032076304c71f8d5d1ada326c7b08d1315d2125475b8c789a2717cc2f78c61047a08dc7228e7b1a263d3c5538d7d1a56155470e8e57097e408a695cd211a56131c81f503b81f603fc2f983050be92a4e07d85f50bde3a1c07f85f301ea17dc2fc83051fbd2e6e07d80f50bee03fc2f985ef0bea3a1c5cd85f9060a3f7a5cdc60f01ea17dc2f780fb01fe17cc2fa8e87021a2e6c549903b17fe404c6a48b9f0bea0c146ae503b845a3b443024a938c1e07c408680fb0bea17bc74380ff0be603d42fb830515263a3481d8dcd0be215ec2e68cc916e639ec2328efe952703ec2fa80ff0be60c145cd860f021a27642f78e8710c240e43a580f510f217dc1168bff1936180c4a88a931aba17cc6a087e72006205c6f288711afe38446fa88d316c6183c0f88c491472356c6a28bbb1d0e248430083851ac60e1c6648fdd113a321c5b48a5b17ee35946c58ea70be21dd475f81791f1a343c5e18b4319623cbc3ec8bc118be245c6448bd5101e378c498886f10d6181450b8ddb1bf2383c6428ed31df63bb4489890f1ffe412c494894b128e381c7d2880118ea360c7068e0318e637fc6ab8f8514593e962f98fa506962d6466b4ea798c63a1c0358ea697ef018c60f4b9b9d2e2e6a805c5ef18023a1c14e8ada9d1b3a342fd900b0c162e6c74685fb169e15bc305864717ed31866308e4c9bc7378c8158bd697ef3a342fd8ed10c092e6e07f80fb0be617d42f78e8717353d062c08d22951303b42fa4b1f963e17ea543cc310be9382611682291c12182a62fc7f10fe61fa46a08bc096370d7458d8c5e952f3ab479d4a939586307a752c5f51d0e0e9a5ffcbff01fe17ca5ffcbff1d4a03ec2fa85ef060a36725ffc60f03a208ac30681f117fe2a4c4828a970f9e285c5438a891e822fdc3028a391e12356c5ad889d15622a4407d80ff01ea40e42f7874b0bea21842f987e710f224846a28bbb1d0e35fc7789003188236b453c85f10eea3afc5618bc31686234c6b287d917822d8c3f88c8917aa2ee44078bd710de21ac5bb88731bee37e47078c87190a382c5b48efb1dda3cfc4878fff1252252c4a38be1196e39446248c9b1e8e330430189511c5e2bcc7988a2d1ee2407c6ab4cb7913a2eec5e187d90fe23afc5a18bc119122f544358e0f1c163bb430781f11ab607140f38cb7182628b47ee8cc9061e355c53d8a8113b23b6c6f74a798c1e08ac30685ef01f617d474380ff0be62ac40f88a7914d63a5c70d4a6b8bea31240358cc9060a357253cc0fb01fe17cc2f78a791d2e386a53cc60f045618342f780fb0bea3a1c0f88c491936180c63182611c892a46558889d0c1e0744115860d03e22ffc5498905152e1f3c0dd8a9117ee29e450b860515122a1c7848d5b0bde1d2c07d85f51d0e29ac6838bd11fc6304c64d8c1f0c052f46307822b0c1a07c407d85f51d0e341c81c860101fe17cc5fb8bd11892326c6318a7f2002180c73d8ba31caa40bc6ef816718ba2cec7208a6314cd2f4674b8e1a9a0f01bc0328c49199232da535d0391242049446980fb10c235fc07a887918822d8c5dc80ff0fce400c2f98d45177629ac51c85f10eea3afc0418bc3168627643ec8bc10fe232244078bd717aa2ddc439886d10d638446fc8e0f190e32147058b691df63bb479f890f1ffe) (ReplayFast.packedGroup 6 0x14c48248b8b0ade03d43055049a09214c45c5856f0bea15b42fb8fb90bde11d46f08a87160617cc28280fb159639d2824ced10c8e182a6c8c37b0cd617cc6c88ed11b1e30326c8cd910c1a0dec2f98b9b186203cc2f7860b0bee11d47524d919b2218327c8cc3101e617d42f785f71d0e15d423a8c17201136461bd85f306ea2e6c61880f30bde182c2fa85f71b223a1c2ba8f912092402471a8afb15422ccc21e8fea981b3034305822d17153dce7b98e8c9bc337847464fc19f82402a565cacb1d1936d66da8e8c972f2e5c7464b739f822dca7f5cfc11fd53ede7db8e8c954b2a947464fbd9f7a3a3256dcfc115b53ee67dc8e8c9dcf3b9c7464c1f9f82307a7d9cfb31d1939167e08e44a00f401c7464ff19fe23a327f3cfc11fcd3e467c88e8c9f433e847464f819f823e02785cfc11e153c167828e8c956f3f0455b4ef59dea3a325c5cb8b1d19386e70d8e8c9b3336647464ca7994e3a32651cfc1194532966528e8c99033f046404c6598ca3a3273dcfc11cf5347e1308e8c982f305c7464b33892a3a327fec4a11d192b262518e8c952b0b5c7464dc5850e3a3268ac2951d192b9e1408e8c9ccb09ec7464cf5859e3a326efc2d31d19379e1608e8c99c73f046714e479f82391a6b0cfc11c8936fe6538e8c993f327c2fd4bdf9f822f7c71a4b1f963e36fc6b085f49b7f3f046df860d1d0e379c2bd8ddf16e5379e6df860d1bce36fc67a86049bbf3a3458f8ead1bbe36fc3068e870c0a14c4732856f15ce182c68a84651b8a2a543008b0b167a2afc5648d611ab92b263028ac91ffa2ccc68f4e659d1a36fc30686050a6239926dfcdbf024e2c7a6dfcfc11d0e36fc60f86029b7f36fc62c83050be6181474a8b1f0c163b4464f80f308ea17dc74d8ea51d2e326262ccead1d1a3a1c6098dbf0c16181462c84111576364c64886031b9217cc56b84f709fa406c1b28ea31bae3b3c64c8fdd0ade0eb2767c5f31d3603cc2fb501b8ab2364480d4ad798b23a1c56b8d611ab92b5e6df8c591b9217cc6c88e7508220ecc07985f69b933a347e08dbf0c16181462c84111576372456b85750ade15cc2828c910c063a1c6098c991d9e2dc45568f4715ba359c11b8e7b1b222dfc1594aad8c0a14147438aad06ca34b46348b2895af182c2828d9a9b9318146df860b0a0a372411b8d9b1d1a104472b8ad70c0a316455d8c910c063a1c6098dbf0c1615cc2b78fa91e8e2b767e08c991ace3b3c56e8fea9b7f2e6c58f4aad9d1a3f041298aad19c52ca65948dbf066d2aee55d8ff308ea17ba55dcb9b0c152c3e116846f0c153fce7e085ef0c0a3fcc2f98127173630c40798ed10c1617d42fb8e87161e356471a8ea51d2e15d455d8bf506ae35725face8d1f820e141d883b90bf22fd464d8cc90c063bfc6554ea58bde17d47438c371d493fce7568411080e3fcc2fa8d6181f6327a7f9cff3060a18145cd860b193e049c0598ed11ac13fce5cd860b1fe618145cd860b15b2180c6508c111d2e3cd42f74c119d1a049c6084ca19f823a346508b9b0c163cec78185ed04b6391414185ee9e073f0478186010a0a300c7c3835b1b7532867468ca11736182c1c185051926104464f81270bea0c146b88e5715462b5c5628495093a359c5788ab916792b167e08ad90c0617b42088f03158a18047c58eef170a2b747f54c939d1a3f045cd825b193e049c2fa8c9305263392650cb9b19423cd42f74ca19942049c6b34ca181623a347e08b9b0c160e0c2088505158a3c047f18dc91cae2b5c5518ca1156e3e1c723843d08863bd47d78aed199d32862828ca0958b2b1426884750bdd32867468add19412b667e0843f15b13cee7468ddf0c0a3cec7e686029e77181479d8b9b0c16377c2828ccf1cea2e647aa8383082217dc2688ee10bc2183c1148fc1158a17bc64e8e451cf638d47208aa7184e36fc2b68b71193132767438c9d0be92e6674681b70a0a0e0c2088ddf18c6359c114860f1f9a177c5cc8c290c0237b465c8f749e773cec5d68603036e405a79dc5f51736327a80bcb9b0c0a182c6ef8383202e141479d85f91eaa2e5480c4bad975a3a346ef8c3a958730c42fa4e8d8be23f067e08e8d0c1a1814561860f202a3a343068b9b0c1611d42f74ac395863a343068b9b0c16403c5a786051d1a18345618b9b0c163eec2fb8e7d045217bc7438ee318923a5c61b8cde9cfb3a3430681f11cfa3eee3028e8d0c1a2b0c5cd860b045203cc2f785f31dc63eea561cac30bf53eee746860d1f76182c5cd8fc09b7736ec3024ff3836e3fca7ddcfbb158617ea7ddcfbb0c0a3a34624837b169e3a343068c571d720c145cd900f1d863d1c76081f1202a183a760c5f91cfa03cc7604fbb8c0a3a343068ac30bf62e6c74b85051f76333a62bcac31d1a18345a78c570bf618142828b9b1ca62e6c7dd860aa02b2e6c3058e8d169e40542828ec31cea394c2c18e970bee03cc07685ef17f23a1c2f68ce10c020dec80e8603198640842828b4f060a3fdc7888d469987180c5cd8e7519862d3465c8ded1eca32b280ec37b1736182c5a78ec30a66351c5a78505060a17bc743901d19512c3e3058b0f161a15cc62550158be62e6c3058cc31d1a2d3c07990150bee39f47488c011ade2f9474b85751892308c0f88c21169e17bc07985f71d0e3bcc2ba8afa95d72bac3054b9b9736)))) (q (q (ReplayFast.packedGroup 6 0x180c7b08fe31dbe3d046118d209dbf2b9c76f4fe38c1e33b47f184c5172d3bde23a85ee9c4715bc3068e2308ea17ba60fc56f0c1a15cc74b839f0606181460f860f19da32a477b8e230b3613246b08d2c9def0c0c2b98e970ade0e7c60f860f19da1814654860d0aea3bdc7f18c1f0c1e131c61184c51cf62adc6ef8e349fc718147f18d2319d6165c6964c1f983e2c7a596cd8d09ee162473a4d219a422cb2711cb1f045a38fc3058e230452183c52c8b0f0c02361c60b839b1ac62dec6318b96982f2c7c302822d0c1608a43078a59182e0c147c885f29b0f2c7c6c88604982f305c3058d871c4e3d8c68a4b7b8ae6181452c839d07362dec6da8ca69ac72c7c116860b1c4615cc3028e3f0452183c1cd8d631e8e07f46c88b1f1d460d947da85f915a232a469c8b4096f72dec1ae8ad119d53bde2e28ef6962b2c7c3028b15171a17d258acb1f0c0a2e3458f85ef08ea363458a8f4b1d4a17da5dec55b1779329e6768ca706063b7e1c98d869a2b363471f8ae71a2a329c76f855b152a0d7271fcb1f0c1638fc7b986050c1617bc79a8e971c7e17bc65190111fd1328e651860f1f6617bc30584751d0e38d43028aeb0a0a17dc6cb8f451faa15d452c8b3d157a36c27d9cb1f19462e6c58f80f50c1a183c7d9857b14b217bc74385f716e611946d68e83197e3c146938389208536b62f78e870c1e18347d98a591b5a15e45648e7b095a2c2c6908ca90c092dce3068fb30af617bc7438b7299472c7c6518e3f0c1608ac30686051da22c7a651c5ef1946323c64085ef1d0e182c23a8e350aea17e452c8fc10bee2b7c6c38adb15f22e1473a4c81991e17e41828b151d0e320464f85f6991f2c7c30584752026323c282860495bf2b7c58f4ca397362c7e58f85fa9e03318c7808ca29ee717cc6188f730be603cc2fb85f50bde3a1c23a8d8d186e399a7b9c5f301e63dcc2fb4c2f8c1e3d1425685bb185e17da653cca71f5e11a45998f3896f72dec1b34d6186aa35826c6cd8d163e03ec2fd4d8d8bea2c7c2fd8b9b1c7d2cb67a285f69c8b3a1c7224f8586f63e12616cc2d19d60d827a7c6051e9e2c7c2fd8c31165a36327a7cb1f0bf63d3c0798b2d1b193d063078b3d18463d02713cae718ca3ebc71b4f4f9b1e17dc7a783531c4d3d3e2fb8f4f0bdd389e2fa8b1f0bf638fc11682290c1e160c713830306b237ac5fe8c0e9ee73dcc2f78475186217d47438e970ade15d47c88afb0c1e3dfc1148c989ee717bc23a8c310bea3a1c7b985751f22402430781f116663e027b9cf731de636927a5c30501e617ca5dec4f70ab22ef256fc30501e617ca596c1231b1d38fe71f860c9fc73f8c3074f459e8a17bc7438aff165a3d142f78e8715be2ccc7a58ddf1c692cb6596860b08ea17ba57fcaff1ac13d2e7438e7a965b03d458f85fa9e8b327c2fa4fe38afe150c6914c2f8c1e0fdc6174c9f81da03c464f4e3f8ade3eca7c0c5f915c32b7c5708f809fbf071c3054c81870a32047ef4d8f963e17ec2f78d8f0bee03d407680f30c1617d42f98e87060a386c6c3857515b611d471a8af90c0a141473a4d8f963e17ec6c785f51c7e30c42f982fd0cce0c247f180fb1e8a34bc3024f458c1617bc23a85f30c0a39d47a28b2d1e9633ac5598dc51a5a329471a4e3f963e17ec71f8b1f0bf6363c2fa80fb0c1630c42f98605168e141472b831b064233ac6464d8f8bde363c5f58f4e9b1f0e142f78e87060a17cc7b980ff1d2e363c305860d1dee35642ba8d991fce338c624834d07be3a041fb8b6e96272c4c1818b1a994b32945a0853d0a7e401a652c5450a8e401e14d9007194a338a57fcaff19c5320652c83ac96f719ac1af4abf9b32338a71fced10c092e5e26885f5096a2e5c71f8d5d1cf615d455f8ede970b14143024dc58bde37145c2847516f6320456580fb1ce92dee5bd8d1f1fda180a5f5c38517d640326cecd9d0be93d8e573860b194e2e5c2ac8f629f8f182c27b8fc695b70e3c56d4cdd8c16162c2318e74963f2c7c2f74c07980e33743064a5997d617ba587cb0f14b12fae5f5860b08ea304a6efcddf16fd304e6098beb1cea3ab4697860498273ab45f5860b0ade18342ba857307423a5c2cc8597182617dc6378d9b1dee3e82609c0ed1d59366e2c18c1f0c1d3bde3068e971ec23bdc3018d1f1ac1326664c860297d703ec756c5fb1d5a2faa808cffd20212d1e1bd8c310be5307e64d8c1f0c0536362f98d8d0c1a2e6c3058505168e17dc07685f50bde0c1474384751b36307c6098d871c6a39d42ba8603157a2be459e8adb182e37525a3c5f31b1a18345cd860b0a0a36445a38cd9171a3c4c2fa4b478be636343068b9b0c1614146c885ef08ea3d145a38f0d18122c5c6464b478be636446c685ef0c1a2e6c30584750a0a39d47a5823d046e2d1c3008d530bda00a45c9860f1d2e148c7628c8d1fc60c9c7db833b0a7e15a45a5843f07ea36ac3014fb79b1a18345cd860b0b1617bc23a8fb71c6a401c5ef4fb79b1a18345c28fb71dce2ccc77a8e46991b18345cd860b0bde11d42f985051d8a2d1c3008e751e96354c2f680290b16395c64683c11c6a39947db8ed71666180c2688aa5095e3ef41ae4d8da09236342fb8c0d0be63b4470485ee981b363c2988c0d1da136362988d8d181a3b426c6d049173603b46c65049a0922e2c07685f49717) (ReplayFast.packedGroup 4 0x183c589857319da2ef46168d8d0afe39d42ba8a591f5e0e7c2318abe9c7f181471f8ef7202630bc30785750ae62b9c181839b183e0d546548bfd1fe2303c57185b91e812b9e809860f1dee3d3c2ba85731b1a29645738b3d1f8e3a8c6758f631f61404e58f8ef7202630f41cf8f4b0bee33746f38aff069a39fc57e8ae099bb2c7c61e8f4b0bee3bdc3028303073e3d3c2ba857319ba30b455f84631659337658f8c3d0ae60c0c809856f0c1a3d2c77b85f70c0a0e6c1cf82290aea0d541a68cdd0b36402266ecb1f1b1a33746968d99192e3a2473f8d93180e3de471f8e74987b181458f8a591dee2b9c61e8f47202615bc30682291e9e15d46c68e971e9a367459e8fc7163633ac1c68fb1152a33d47858c0719163c042ac8aee9b3b3bdc52c8f450bee36742f74f4d9dee29647d78f450bee36742f74ae795ce3d327d7c4631f5e31947a64c3d9dee3d3c2b98d8d1d4638fc61e4f479dee3d3c2b98d8d1e8e3a8c61e8e3f88ea17ba809cb1f1dee3d3c2b78e97183e404c64d8f470c06347c1ae4ef7963e15bc6c68e970bf2307c77b901319363d1c3018d1f1c7e0d7277bcef71c46183c2fc8c1f0aea15cc6c68a590c0a342c6548edf1b0a17dc7a28b3d1b7e155471b4d859b1a36145c885511a29342e3078c1f0ade15d42b98a591a16)) (q (ReplayFast.packedGroup 3 0x3a5c70d8fdf0c0a14146674e759cea17ca7c2cf851a7a17bc2fa8d1f1ffa39126c6c4751b1941268248b1e9c13382458f4a8995122c7a768ced1163d326e64d8b1e958708a458f4d2f8bea364470d4f859cea3e142f94e759a8639d458f86051a5e17d46c88b149ceb39d46c88ac29ceb17bc23a8cce9b1b363473a4ccf9b1a333a6a1cd43163d357658f80f50c1534f669e8b1e9f0b3e143024e878bea3a1c6ae4ef7963e36443058ef71736183277bcb1f1b22182c3238b1f1da218126aec3051ab9364658f86051b2215cc77b8f4f2026183c71f8b130c0a32a46768f450b7634dc2fb4ced9c7e181477b8f4f2026) (q (ReplayFast.packedGroup 2 0x38242f98d431c1217cc58a8d91186217d2704ce090bea39d46978e87070a35742fb4e099c12327c2fb4e099cea18147048d8e9ceb39d469e85f51dee386a73acd2f0c0a141473a860f14b22a242fb85831b19296652c8475199d39d673a85f9158618147688c9b1f0a180a73ace751d2e386c7ef84751cea) (ReplayFast.packedGroup 0 0x412470485eea093183482486049c13))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000110020010000000000010001000000001200000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000110020010000000000010001000000001200000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000110020010000000000010001000000001200000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 57, 60, 96, 112, 160, 173, 184, 188, 225, 256] 0x10000000200000000110020010000000000010001000000001200000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
