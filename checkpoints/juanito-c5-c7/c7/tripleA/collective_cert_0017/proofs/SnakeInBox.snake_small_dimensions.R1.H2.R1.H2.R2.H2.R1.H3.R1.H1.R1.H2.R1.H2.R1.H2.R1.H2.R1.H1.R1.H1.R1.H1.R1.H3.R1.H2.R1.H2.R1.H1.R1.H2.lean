import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xd5da4346)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x12fe584ae)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x18ff182b0)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x12a8a4)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1546a1540)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x11862926c)) (leaf 0x1c23746689d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe05b924c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x13f6774ec)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x10ce12422)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf75e725a)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1706d929e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x124e42482)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 40 7 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xdbdb035e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134e624c2)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108e0a264)) (leaf 0x1e234466891)) (.fork (leaf 0x16e27c4c897) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xf15db3b4)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x104a07) (leaf 0x1626bd296)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x11ee36270)) (leaf 0x1d639c71863)) (.fork (leaf 0x1c22844e899) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe5dc4386)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14585a)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x112e1e26a)) (leaf 0x1f23846c899)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfbdf03de)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x1548f8)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12a64d498)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1d22a452889) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 12 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 50 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 28 2 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xd95ab248)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x13e8cc)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x105603262)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x63e)) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12b826)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15b6af55c)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x17e27c4d88f) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe2dbe24e)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x145683286)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x10f617268)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x17627c4e89b) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf95eb3d4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x152874)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0x128649490)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16e2a453887) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(finish h)⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x12689c)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1408d0)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x10ae0e264)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1422644b895) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x1696cb29a)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x121e3c272)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1c62ac528a3) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1298a2)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x15069928c)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0x19216424845) (leaf 0x114e22442)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x17a2744d895) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfe5f525e)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1887092ac)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12d653278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762b4558a3) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 45 6 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 100] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd75a7248)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xc217428821) (leaf 0x130e5a4b2)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x2b9)) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xed5d3254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1576a754c)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x119e2c26e)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12781e)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x14267d284)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0x10de14426)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3605009912c25044018) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf85e925a)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x173ee02a0)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x126e46274)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a29442825) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 11 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 47 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 30 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xdcdb2362)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13766727e)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x109e0c264)) (leaf 0x1e234464851)) (.fork (leaf 0x16e2644b817) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf35df258)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x165ec4298)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x11fe3846e)) (leaf 0x1da394718a5)) (.fork (leaf 0x1c22844c891) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14d69328a)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x113e2043e)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1422744d895) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xfcdf23e2)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1558fa)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c651278)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 31 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 44 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0xdadae24a)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x133e604be)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x106e06262)) (leaf 0x1e2344678c9)) (.fork (leaf 0x13225442815) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf05d93b0)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x15eeb6294)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x11d633270)) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1822844f899) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x128820)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1448d8)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11161b268)) (leaf 0x1c23646a899)) (.fork (leaf 0x13a26c4981b) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xfadee3da)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x19226444885) (leaf 0x1538f6)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12964b494)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x16e29c51827) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(inc h 12 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xdf5b724c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x104169) (leaf 0x13be70280)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x10be10266)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1b22844c897) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xf5de4258)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x16ced229c)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a844)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c62ac51883) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xea5cd252)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x105177) (leaf 0x15369f28e)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x11662526c)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1422744681d) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1005f925e)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x19a27446885) (leaf 0x1578fe)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13d84a)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1d62ec568ab) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 26 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 53 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 16 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 46 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 29 2 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd65a5348)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x1306594b0)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x340580a012223044010) (leaf 0x2b5)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xecdd2254)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x156ea6290)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0x13783e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe0dba24c)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1428d4)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x10d613424)) (leaf 0x1ea354698c5)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf7de825a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x150870)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x125e44274)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1ca2a452885) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 20 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xdc5b1360)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13f8ce)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10960b264)) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ae2644b887) (leaf 0x1822fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf25dd3b8)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x14c8e8)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f63746c)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1c23045089d) (leaf 0xc3d8023c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe6dc6250)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11361f43c)) (leaf 0x1f236464899)) (.fork (leaf 0x1b62744d81b) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xfc5f13e0)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x19226444809) (leaf 0x181efc2a8)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x13c8c8)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 31 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x12581a)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13365f4bc)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x105e04262)) (leaf 0x1de37c6788f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xefdd8256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14a8e4)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x138840)) (leaf 0x1c237468861)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe3dc024e)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x146685286)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x110619268)) (leaf 0x1b235c64899)) (.fork (leaf 0x13a26c4988b) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x106131) (leaf 0xfa5ed25c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x17aeee2a4)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x128e4a492)) (leaf 0x1e23a454869)) (.fork (leaf 0x16e2a453827) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 18 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 23 0 2 (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xdedb624c)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13ae6e280)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x133836)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1b22644b895) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x14e8ec)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x122e3e272)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c62ac538a3) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe95cb252)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14785e)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x115623444)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1ba2744d88d) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xff5f725e)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x188f0a612)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12de54278)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2ac5182b) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 32 6 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xd85a9248)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13165b4b4)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1318b2)) (leaf 0x1a233c6388f)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x2bd)) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xee5d5254)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x157ea854e)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe1dbc24e)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x143856)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x10e615428)) (leaf 0x1be35c69897)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf8dea25a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x176ee62a2)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13b8c6)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x15229c51827) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 14 2 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xdd5b3364)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13866927e)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10a60d264)) (leaf 0x1ae35469853)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf3de03be)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14d8ea)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x120e3a272)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1822844c821) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1468dc)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x114621440)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ba2844e89b) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12f8ae)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1962ac4788b) (leaf 0x1857032aa)) (leaf 0x820fc1c837))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12ce52278)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 32 2 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 69 [71, 85, 101] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdb5af35c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219431825) (leaf 0x1346614c0)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1328b4)) (leaf 0x1e2344668c9)) (.fork (leaf 0x16e2644b893) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x14b8e6)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11de34466)) (leaf 0x1d639471863)) (.fork (leaf 0x1422744c891) (leaf 0xc1d7c23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe55c3250)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14968b288)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13583a)) (leaf 0x1f23646a899)) (.fork (leaf 0x1b62744d88b) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfb5ef3dc)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15226448889) (leaf 0x17e6f52a6)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x129e4c496)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15229c52889) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 12 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 37 6 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 15 2 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 43 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xdfdb824c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13e6754e8)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x10c611420)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1b22644a889) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12d8aa)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14f8ee)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x124641274)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15229451885) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xeb5cf252)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x153ea053e)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11762726c)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ba2744a88d) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1308b0)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x15a2344280d) (leaf 0x18c711620)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12f65727a)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1d62b45588b) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 26 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 54 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 70 [66, 86, 6] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd65a5246)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x13065927a)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1025fd260)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x2b3)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xec5d1254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1488e0)) (leaf 0x2023fc7c8e1))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x118e2a26c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x17a2744a81d) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe05b9370)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x142854)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x10d613266)) (leaf 0x1ba35469895)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf75e73cc)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x1706d95b0)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x125643274)) (leaf 0x1d239c648a9)) (.fork (leaf 0x15a2a452825) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 10 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 17 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 20 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xdc5b124a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13f84e)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x108e0a412)) (leaf 0x1e234466851)) (.fork (leaf 0x16e2644b887) (leaf 0x1fe3dc5f8b7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xf1ddc3b6)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x14c868)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x11f637270)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1422744c821) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1458da)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x11361f26a)) (leaf 0x1f23846c859)) (.fork (leaf 0x1762744d81b) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xfc5f125c)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1816fb2a8)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13c848)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 12 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd9dac248)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13365f27c)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x105603404)) (leaf 0x1de33c6388f)) (.fork (leaf 0x13a2644a885) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12b8a6)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14a864)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11c63126e)) (leaf 0x116a2b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xe35bf24e)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x145e84286)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x10fe18268)) (leaf 0x1c23646b899)) (.fork (leaf 0x1b627c4e89b) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x12e82c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x15226444887) (leaf 0x17a6ed2a4)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x128e4a276)) (leaf 0x1e23a464869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 30 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xde5b524c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13a66d280)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10ae0e41a)) (leaf 0x1b635c69853)) (.fork (leaf 0x13225c4a889) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf4de2258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x14e86c)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x12263d272)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1c62cc528a3) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe8dca252)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x150e9a28c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x19216424809) (leaf 0x11562326a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ba2744d895) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfedf625e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x188f0a2ac)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12d6534a4)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15a2ac5188b) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 13 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 16 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 4, 100] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd7da8248)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xc216428821) (leaf 0x13165b27a)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x131832)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x1a62cc4b893) (leaf 0x2bb)) (leaf 0x15a29446885)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xeddd4254)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x157ea8290)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11a62d26e)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12789e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x142e7e284)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x10e615266)) (leaf 0x1b235c69897)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf85e93d0)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x151872)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13b846)) (leaf 0x1d2394648a9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 73 [75, 89, 105] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 70, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 20 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xdd5b324a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x137e6827e)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x109e0c416)) (leaf 0x1e238468891)) (.fork (leaf 0x1ae2644b817) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf3de0258)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x14d86a)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x139842)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1c230450899) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xe7dc8250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14685c)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11462126a)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1422744d88d) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x184f022aa)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12c6514a0)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdb5af24a)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13466127c)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x107607262)) (leaf 0x1e2384688cf)) (.fork (leaf 0x13225c49887) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf0dda256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x14b866)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11de34270)) (leaf 0x1ce39471863)) (.fork (leaf 0x1c22844f899) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1288a0)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x148e8a288)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x111e1c268)) (leaf 0x1b235464899)) (.fork (leaf 0x1762744d88b) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xfb5ef25c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x17def42a6)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x129e4c276)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 12 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 37 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdf5b736c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x105169) (leaf 0x13be704de)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x10c611266)) (leaf 0x1b2354698c5)) (.fork (leaf 0x1b22644b889) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12d82a)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x14f86e)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13a8c4)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xeadce252)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x106a0b) (leaf 0x153ea028e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x116e2626c)) (leaf 0x1c23746d89d)) (.fork (leaf 0x17a2744a88d) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x130830)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x19a2b446885) (leaf 0x18c7112ae)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13d8ca)) (leaf 0x1da394668ad)) (.fork (leaf 0x1762b45582b) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 16 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 46 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(up h 70 [66, 86, 102] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x124818)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x130e5a27a)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1035ff260)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1a626c4b893) (leaf 0x2b7)) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xecdd23a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1576a7290)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x1378be)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe0dba372)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x141e7c284)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf7de83ce)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x1736df2a0)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x126645274)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ca2b452885) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 77, 105] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 20 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xdcdb224a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x136e6627e)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10960b414)) (leaf 0x1e234464891)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x2023fc608bf)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12c828)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1656c3298)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11fe38270)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1822844c891) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xe75c7250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14ce9228a)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x113e2026a)) (leaf 0x1b23244c859)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfcdf225c)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x15587a)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12be50278)) (leaf 0x1d638c658ab)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 12 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 38 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12589a)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x133e6027c)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x106605262)) (leaf 0x1e2344678cd)) (.fork (leaf 0x13a2644a815) (leaf 0x1c236450899)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf05d9256)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x15e6b5294)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1388c0)) (leaf 0x20238468861)) (.fork (leaf 0x14227c4e899) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xe45c124e)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x10316d) (leaf 0x144858)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x110e1a268)) (leaf 0x1f23646b899)) (.fork (leaf 0x1762744d893) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfadee25c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x15226444885) (leaf 0x153876)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12964b276)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1ce2a453827) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 37 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xdedb636a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x2d03a03c0700d219832028) (leaf 0x13b66f280)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1338b6)) (leaf 0x1b634c49853)) (.fork (leaf 0x1422644b889) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf55e3258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x16c6d129c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x12363f272)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1c62cc558a3) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe9dcc252)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x1478de)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x13683c)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ba2844e88d) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xffdf825e)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x15a27446885) (leaf 0x15787e)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12de544a6)) (leaf 0x1e23b46686d)) (.fork (leaf 0x1762b45588b) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 13 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 60, 20, 116] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 53 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 16 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 102, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xd8daa248)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13e84c)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x104e02262)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1a62cc4d893) (leaf 0x2bf)) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xeedd63aa)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15aeae55a)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11b62f26e)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xe25bd24e)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1438d6)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1348b8)) (leaf 0x1ee35c69897)) (.fork (leaf 0x13e2744d893) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf8dea3d2)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1776e72a2)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x128649276)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x16e2bc548a7) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 73 [77, 89, 105] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12681c)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x140850)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x10a60d418)) (leaf 0x1b635469853)) (.fork (leaf 0x115197) (leaf 0x2023c4708d1)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x168eca29a)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x12163b272)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1c629c528a3) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x129822)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14fe9828c)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x114e2226a)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x13a26c4a88d) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xfddf425e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1568fc)) (leaf 0xf21dc1c837))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x12ce524a2)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762bc568ab) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 28, 59, 60] (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xdbdb024a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xda19431825) (leaf 0x134e6227c)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x108609264)) (leaf 0x1e2384688cd)) (.fork (leaf 0x13225c49817) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xf15db256)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x161ebc296)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11e635270)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1822844e899) (leaf 0xc257d23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xe5dc4250)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x149e8c288)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x1358ba)) (leaf 0x1c236464899)) (.fork (leaf 0x13a26c4581b) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfbdf025c)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x19226448889) (leaf 0x154878)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12a64d276)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1622a453889) (leaf 0xd0599244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 12 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 43 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xdfdb836e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13ee764ea)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x10ce12266)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1b22844c889) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf6de625a)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x16fed829e)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x124e42274)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2a452885) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x12a824)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x1546a128e)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x117e2826c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a2544681d) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1015fb260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x158880)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xc217c2e859) (leaf 0x12fe5827a)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15a2ac4582b) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 46 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c1094c71879a0f5c60f4c6f8d4a055c0ca817498db042c34a86ad0ac2173c32b4c678a3e17d430d4c2b944630ac5124b1591d630a44764c5d98b220a462e8b1498b3315462c8c6698bb316462e880098ab31ac62a87e298b3315462c87e698d71f6c3ee8c6998d21a5c18b869498d3016434983190d29319e3fe8807101d315662a8c4f0fa5315662a8b170f8531566288c550f6531466328c510f4131963cc879b18c33184180869698c300dc17e869298bf316c62f887c98b721bc617887098bf317c62e8c5910d6216c4038c5b10221ffc40087f30fca1f74198869498b7314c62f8c5118aa2c5c62c8c4f10d6201c436885518c621044138c5b0f421ecc63087c30fa61f9a631c85b10b220bc373883098c3314462a8b17189e216c42c88271052205440b880f0ffa316c3d087b30f861f4c3f187db0fba01b41b4869698b7205c40a885b10b21e643cd806f06d61a5a62fcc5318be215a629c849184e212a62fcc5f18b231744228847105e20c462987e510022c544138c57902a1b8c40b4b15900e2042629c831105e1f6c37087dc98bb316462e87ea98b3316462787d498b3316458b87c498b3315462c87b498bf314462f4c5598a231543d14c5198a2308c3c74c5198a2308462687790ef61dc43b987630e9e1d24363874a98bf317c62a8c5918ba313c58b882d100e20444158817102a1e8c3da87c50faa1fac40087e50fce1f6c3ee87d30f861ecc3d087990f3601c41b7869698bb317462787d698bb317458b87c698bb316462e87b698b3315462c87a698ab3154611879098ab314462a877e98a33084628876498431d74610875e98bf317c403881298bf317c62c8c5d189e2c5c6118c51100620143f887f318a61e443d387b70f8e1f5c3f487eb0fba1f543e287b50f461e3c58a87650ef21dcc1998694962b1d7458a875e98a73154628877d0efe1dcc3b28b7b0ebd317e62f8c4f162e317462c8c2318aa314462687ed0fde1f6c3eb87c70f6e1e943d387990f221df43bf87710ece005c3a4874e98b3308c62c879298471e1c611878898bf313c62f87d8989f1f2c61687cc98bf2c5c62f87c8962f1eec61287bc98bf317462f87b898bb317462c87a90f561e643c98787162e1e2262fcc5f18ba1eb262fcc5f189e1e5a62fcc5f18a61e1262fcc5f18ae1dba62fcc5f18b61d6a62fcb0f161a1d1a62ecc4f18b21e52627cc53189e1e0a629cc5718a61db262bcc5b18ae1d6262dcb0d16161d1262ccc4f18aa1e02627cc53189e1daa629cc5718a61d5a62bcb0b16121d0a62acc4f18a21da2627cc53189e1d52629cb09160e1d02628cc4f189a1d4a627cb07160a1cfa626cb0516061cf2624cc49159d312e5668c498d522b2a61ecc3d136d311e61e89b4988b30f44d94c43987a26c2620cc3d135d30fe4d68c3d8d4226aa61dc0090e0a002a61cc0090e06002a61bc0090e02002a61ac0050dfe001a619c0050dfa001a618c0050df6001a617c0090dd2002a616c0050dbe001a615c0010db6000a614c0010db2000a613c0010dae000a612c0010daa000a611c0010da2000a610c0010d9e000a60fc6ab0d461af260ec6a90d421aea60dc6a30d561ae260cc6a10d521ada60bc5e7001530562f2800a9827178c0054c118bc2002a607c5df001530362ee800a9817176c0054c098bb2002a603c5b7001530162da800a980716cc0054c018b5e002a5ffc5ad00152ff62d5800a97f716a40054bf98b4e002a5fbc5a500152fd600585a300112fce00585a100112fc6005859f00112fbe005859d00112fb6005859b00112fae2bb800697d315d40034be78ae6001a5f2c571000d2f8e2b7800697c315b40034bdf8ad6001a5eec569000d2f6e2a7800697b315340034bd78a96001a5eac549000d2f4e2a2800697a3150c0034bcf8a82001a5e6c53f000d2f2e29e8006979314ec0034bc78a72001a5e2c0070a6e00125e1c0070a6a00125e0c0070a6600125dfc0070a6200125dec0070a5e00125ddc0070a5a00125dcc51500052ede2898002976b14440014bb38a1e000a5d8c50d00052ebe2858002975b10bc0014bab885a000a5d4c42b00052e9e2148002974b0ee40054ba3876e002a5d0c3b500152e7e1d9800a973b0ec40054b9b875e002a5ccc39300052e5e1c88002972b0c3c0034b93861a001a5c8c30b000d2e3e1848006971b0c1c0034b8b8606000a5c4c2ed00052e1e1758002970b0ba40014b8385ce000a5c0c2d100052dfe167800296fb0b340014b7b8596000a5bcc24500112dde121800896eb09040044b73847e00225b8c23d00112dbe117800896db08b40044b6b845600225b4c22900112d9e113800896cb08940044b63844600225b0c21f00112d7e10e800896bb086c0044b5b801208640054b59839e00125abc1cd00092d560e5800496a707240024b51838e00125a7c1c500092d360d88004969706bc0024b49835a00125a3c1ab00092d160d480049687069c0024b418346001259fc1a100092cf6002819f000d2cee002819d000d2ce6002819b000d2cde0c98000966b032c0004b3381260022598c09100112cbe0478008965b02340044b2b80fe0002594c04d00092c9e0258004964b01240024b23808e0012590c04500092c7e0218004963b01040024b1b807a000258cc03100012c5e0178000962b00a40004b13804e) (ReplayFast.packedGroup 6 0x3062729c6af0d2e1a641538b53183239460288079164e03b2727c69b0c8e0ce42334e4d8b9e188a718ce310d61392e3f883290fe5392615986b09c8f30b460d4e4580ba0692721c89107aa224a720c3d10d6938fe2ea86229c7b1b2403b4e3b83c21aba71cc10b0d5938de35385050e52140a71ac1d503be3062719c2c50d2538c63178e249c5f1ac46da8e249c5b06fc3564e2b8216173c3564cc582ee1b146624e2998463192713c0e101d9382e34b80331c15389633d86b09c4706fc1074e21937213844dd4e1f939627340b2816d0d65387634b81b91c12306402880789c372c8460c4e199c2a074c0ee8ded1832385e0d982109c2b084c10781b91bd93846708861e9c0b38147004e1380a2016c6f64e118332370c3524e0f863a38361938c1a9c1701546c14e09836606e46f24e0781a2110434f4e058d4e1c342844e038d6219dc391867c9c0314143534dff9b0637f602a86929ba70d0c34a4dd99bb2374a6fdc6af03a60a8a6fcc39f0d2d37de1df82db07c537d65b18c1c9be7126c250869d01ae1a6a6f8c05d00a637b26f7c43d0872054a6f6c1f103ea30626f5c4690d3537a607986989bcf0b842eb83e29907320c0f180789bcb018c0328c189bc717d428f861e9bc31a7408d8b27023d377e15286ae9bbb1a6406b80f29bb713b427a86b49bb304d424e869c9baf0e7c0f18d829bab04cc09b869f1ba7128c34d4dd18aaa156c60d4dcf8d3e020c0a64d1b80d2346c60c4db59b6a18fc34d4dcd8bf210d430d4dcb8d2e00d403a4dc99af6187430f85bb1b8f17b460f4dc5831e1a9a6e1c6230e56187a6e0c0a7183936fe1c786969b7b1a541708565068136662fc824f1b32186a6ddcdbb053e1ac26ddc6690d5e0a6434e4db98d5a173c675865e9b6736cc3628c7c9b6f197c3564db599d609bc3564db38d262c7c592801c9b6301ec34b4daf86961a526d6cb1f164a31fc34a4dab96822d4458f8c189b53195c3564da583ea08446d28da78a461a9a6d2c1970421368e080869a9b4317542e782830d592c7634d8b21163a04026cfc11d0d39367663080351b37356c3534d998a3e1a9a6cbc099013a1a4c6cac2d707c5364e2498d91887213326c7c6b10d0a18bc250867a9b1b078c1514d8b8d4e06546c4c157031d361e358812b04ca33426c2c69707161c241c44d8380e61a5a6c0c1750d4935fe34b838b0e220e3a6bec24f054935ee30285fd183d35e63098615183d35de1a8835b0d6935d6093815299e30f2c6784d7385de0bcc35a4d71854e1aba6b7c69f0d2235b621c84c29ad70aa43574d6989a60b126b3c6af0522359615486f9054d358e09381509ac3182c3018c1e9abf1abc0e9828f054d357634e836f080612026adc5f51ab310e420d4d5781fe1a6a63cc6ad0d0231e263bc6ad0d0631da6a9c6930d96354a6aac2ab0d5d354e00f86929aa31a5c2c083a50709351e6a38a509a8b351454f4d4f9a8e294a6a6cd4714a9352e6a28aa09a931a5c2bd83610711351e5268c33149d351654d8c391539350e3578297054d33fe1fc8cfe9a831abc0e982a716a6085269fc1f103a60852686cd0d14c934f66868a669a7734345344d3994ea07f453b4d3781d61a6269ac127029d34ce357869901da045c1534d3186b2346c6828c33183134be61b82209a5b1a5c1b2857d071134ae5ac8c189a5310fc30d4d27890a1a72692c5850d5e07b43534d2398620692690c41b084a303467f4d1f81d61a6268ec1790d49346e1b1806b0d39346634f839f0985345e15186ae9a2b106c2128c0d0bf6307a689c48d092a13225a1c6b116862d1415e4d11854e1aba687c3d5014a1a6a686ca61186a298a685c2d7077a0faa684c3ab09852de615c8b790579341e30e861b1806302460f4d058afa160c60d4d0397b60c9c5ec869b0256340633c86b099ff0fc460f4cfd8cb61cd432b4cfb8d5e2d041514be58d6219d45f2867a99f30be42804cf7810a0e8c34b4cf597b2306a679c587183533c61e98c1e99df17042e48c1e99db0fcc1fe8c1e99d718dc318869b04ea1ac2674c291054d339e2e985250c3533961078ce383c6078434b82ff0d4d33861e083bb183d337e14986690d61337605480ab1839336e15f86b099b330e460e4cd7837606d460c4cd58c0a16ec3114cd381e21a62668c2bd0d61333e34f8c830985333604180871997130c34f4cc98d1a020c34f4cc78d5a1974398865a998b05ec3524cc396022c42615cc2b145933066158a2a997f30ac5144cbd9856289a58acb1511f132ee58a88f699732c5447a4cb7962a23ca65acb1511e132ce58a88ee98bf317c4474c5b98b621ea658cc5b10f132be62d8876995b316c43a4cab98b621ca629cc5310a932a66298852994f314c4284ca598a6213a651cc531099317662e8842994331744204c5998b2209264fcc591045315662a87fa993b31543fc4c6b98d61f8264dcc6b0fbd313e62787d09933313c3e74b17962e1f0264bcb170f7d314662887b098cb31943cf4c9598ca1e72611cc230f19324e611878a984330843b14c9198421d82626cc4d0ea1323e626874e991b2c0c39d4c8b8d561902644c6a904ed321e07a8698990b1a4c00d86bf0039320e1d686949903132434f4c7f85ae0b8c63ec0250d2531ee35886af054e080c15e4c798d5a31de317865898eb054434f4c73841e)) (q (ReplayFast.packedGroup 6 0x3c1e7838d4c9e133c246a74e899d12351a783ca411e0d3c2651f8f089d1328f47444c3f933230fa787cf0f1df13c467888f0a9e273c4c7864f279e4e3c8a794cf291d153c8679089611e493cae49c8f2a962b2c5477d4cbb99763c6a65cccb91e3932de65b8f30996b32d47994e8d9d1a23546594cab90ba32aa651c833194531466288c6a992f325c64d4c5198a2313a64bcc97193131466288b16992f325c3d78c950eea324a648cc91191a1d327e0c1c11dc73b8c3524fbf95fa2bfc6614b8f971e1a5270ec1b31c39375e1d68dd69907320c34b4d5d86f63572722cc311c8937fe17f8dfe9d1f3a3c34c4ebb824e3aea75ecebd0d3136366c686ae9b3b00cc6ce4d139a261a7a684cd090d3d3ef62ea82349f77175411b4e719ce21ab27dccd630d3d354e6a98c7c96f32de43584fb782421a727dac11b0d393ece15c86b09f63122434e4faf898e1a7a7d6c4cb0d3d3eae262869e984f309c1ca4fa988fe1a727d3c4810d393e96241869c9f4705dc3524fa185021ab27cfc6730d613e761c586969f3700843494f99803a1a4a7cbc4630d353e5632c86ac9f27121c34e4f9188d61a6a7c7c4690d353e36232869a9f170e1c34b4c8999d632227c4cc350af13e1e28186a69f0b30ec2f44f83987216e27c0c4e90d493dfe15d86b09efb0b043584f7b8a0e1a9a7bcc5090d4d3dde27586a49eeb30dc2d84f7381de1a627b8c0ed0d31322e6758c8a984b309401f4f6f82a61a7a7b6c2890d593dae14386ac99fb33f43564f698cb61ab27b3c14d0d3d3d960a8869e9ec70aa43574f6187121a5a7afc3850d2d3d761c686969eb70b243494f5980ee1a5a7abc3410d293d561a486949ea701e434b4f51986206927a7c1910d4d3d3603a86969e970d1c34a4f4980461a4a7a3c01b0d253d1661283049e87139c3524eb998263ae27a0c0dd08921a6a79fcb5f18392e9e5d386070d69337e28086a69b7736ec66f869c9e7b172c2e18c1e9e7730c42a34f398c1a183c35a4f378a4a174430d4db58d5a09947734eb9980a3ae2675cceb1b693b061c28dbf178e2f8c7604c299852033279ac3f90bde109a610cc210eed3a3674688fe9e673a344804f319d1a240a797c94f12a53cb64a789549e57253c4a84f2992ee25ea793c97712f93c964bb89789d173a2c4c54f239d162632790ce8b13113a267448a469d0f3a1c5374e859d0a2a5a741ce83154d3a067408aae9e3f2b445694e619cc22b6a733ce6715d53c7674689049e373a344834f19929e255a78bc94f12b13c564a7895a9e2725dc4bf4f1192ee2602787c97713053c36745898e9e173a2c4c84f099d122922783ce8914953c167438a709e073a1c5394f019d0a2a6277fce8315513bf67408ab09df73a344844ef99d16264a77bce6715d9316e62d888c9deb2b4456a4ef39cc22b7262fcc5f11493bc63468e4c9ddf10041fa8c1e99d7099c67586ac9ddb096412d8c1c9ab331842fc80c51ab13bae07586989dd31a6402d8cd29dcf0a143564ee587ca2e6c1f14ee38ace1a52694c5cf1a51381e70385cf0c353b862e78edf887e0f8a76ece070b9e0f8a76dc62f1b6d3ac620d841f173a3ac26ffc69718c20bec6ff4e999c563a6276cc69918d20c4c75180ea9daf35ec7264ecb98d23b2a76ac2d70d253b4e16e82d30d693b4634a83e508a60d2a767c62f0d613b3621a861a9d97028c0754ec9980a307a763cdf31bd13b16134828a9d87043c6694ec1972a306a75fc105024a054a75ec0971cf93aee09281290d621a6c31786789d732e8460f4eb78ca20f8a75acd150d4d3ace0cc86250e3a3842758cc13183d3abe35882910d393ab634d8447063a119a755c3bf05ee106a754cd1f165a334a753c05118313a961ab836118353a8606f8ea09d4702643494ea1812a37a274fc2c70d253a7663082f705fe362c3494e9b825a12dc34d4e99886a186a74bc69b183e33c422584689d2b0f0c69b4e93851e0af2748c69300361b040104e8f8132014c68f4ca187e2108a62ec69507420d046e98c8f862a383a626c69506820d2c2ab855d171a306a631c2d70d29308e06b80e30d3618bc632ccf108d1314e403880c98bf317c62dcc5b18a631546358c4f162e31446328c2318421ddc3b9877105c61a52629cc5318b2201c4064c5398a621a4654886718c620f2610cc21189a323439c8737191e1d24361874a98a7314c62e8c9f102e2054650882f0dc620c2746c8fd086e23ea745ce8b0d3a3a3434f898702522612745ce8b0d62261c25889849d1b261c6ec89849d17261c6ea89849d13290c6188a449d0f3a1c34b8a6d03ca29aa743ca6d1a4a29aa742ca93186e2a52741caa50baa2a8a740caab18762ab2733ce670d3a1abc5748cdf15cd399e5748dbb15cd398656b8ad91cc236d66da86b09cc3398473386ac9cff035c0784df78bae37da73ec0df01d92d5634b807700e61b74107821318e62cfc5aa8c189cf733ac3178cd09cf3028c73bc4331bcd39d64dc84d5137539ce34f808b029d39c614486ef050139be233869a9cdb041c0784e6b829e1a7a734cc351835399e56b826715b1399657c8afa9cc730346098da70c3e1c743124e6195ae33ac56c4e5f823e1a7272ecb27183138361a28694971f1a4c1648345171e38326d3c1971b4d396e30f871d0c4939661268c1c9caf03ac34c4e5581b6) (q (ReplayFast.packedGroup 6 0x40a480386991bae1a4c1d683ab073e1a5c0f1902d0d4e10e4817841b18c240145aa502f84a2345a6ebc39f0d2e367402a8dd6a05b37fc6ad5007891a1a7414b84390d5a1a341d5839f0d2e078c1d68d170bf2401c6d38d28a00f1a641078e1d200d40ae5b38d1ca0531ab41d6839f0d2e078c34c8e0b20061a4a813cda7032a186c2e686a4a04b173463c50238d2e00ec0ca8b54a0431a5c107821318e62d545a98c19007606e47e886a69d3f1a4c74f870d1eb5407e3178e6ea03b33c41f24e518d32394434b501b9c1e18d473750198bde0fe420f4d139a261a6a80bc4d3201d405634c839f0d2e078c1d68dd71eb2014402d8d2aa0271a9416c84d31e854046107821316a6335a807cc6900aa38ca806c0d91bd140163468da70872401430d86a70b9a06543524e09836a3822805ca751fda29da6bccabd1af22aea6b4cd690d25402660f8d7b0c563892803cde70d4935a616c8d68a00b0bec6ad4fed8b223fb2801c2d71dc1400655e861115753ffe396861c9ffb175430d4e1183c6018c7088cd700ae348a7fdc215055e3db2708c0631bca335c704c21516923db27fac1e305221ac46bd8ff51c1238427fcc2150de6084a7fbc55d1835320e28e86a69c2338441074e3d873e1a5c0f183ad1c7a320a7fac6a50b9a14743134fd18d4a159435284d30b9a0b647e84ff39a0e36da7f8c6331ed13fbe1fc8c1e9fdb163c60d4feb96a630627f4c31b18353f9e4fd84f313f13f864ee89d9162e3f827f2cded04293f8e35383231c1e1ad45f48be30a2e38027f0c9f113da281c5018efb19273c9451b8a35192632cc5438f309fbf12542508eae9fbb16ec3118c031f293f6e6d38e11032a30447bd4fd9851a0a54358849b0d393f5e25284971d5d3f566758ee69fa70a443588d7b1c493f4628e8f429f9f013c02b8c189f9b09b47734fcb9bda335c10a4c518386158c3564e298d2a0b846e94bb58d4e18847bc8cdf17062ed477ac2f50d69314e1e28d94995b279c5004eff93ce27f2781c9bf139d30fe4df89d49a9b353461f4f219e4230fa796c9211e593cae4908f2a9d1b3a344884f059156230277ecefd118d3c2e45588c6992f221444b4cab910a2272651cca319553c8e7918c971e1635366a68e879d0e3c147818eff1d033a0477ecefd1e3f3c7c6568c531de9320e1cf8c8298a7314c7144ebf9d7e1a7a610cc2118a132766108c9c98ab308462a4fc398423f0a791cc211e45325e6108c969e1730847854d4d98423532743cc211d0d3c166108f049e0730847814eff98423bfa740cc211d013bf66108efc9e3f308478f4cad984232b277acc211de938a66108e2898a730846294fc98b260cba7e3c27b04f13f1613d823a98b30a8412b4c5598aa31627e1cc55103d327664e8fc298a3314440d4fc398a22082629cc5118a53bde77b8af4991b3bdc5794c4995863122635cac118913c067808ab89e633cc455c4f079e0e31aa78ecf1d18d5324e7838a7e992b3c7453f4c2b941a30aa78dca0d1e352c5e5058f1a993327844fa4c4f93be27d2787c9e113ed30f661e89c89e1b3c344e44f159e2a3c3a686cd0d1e1d3be678a8ef89937343477c4e61923624c2654c91b12652c564688b149a8b23446a24c5f98be22e264fcc9f1951316662c8e6098a331444054f3395ee2bea648c74b19213bce3a58ef29d0b3a1455b4f099e123cca635cf09150132ce7848a7a9d133a2453c4f339d1229f2628cc510fed31566288c549def2b9477b4e6795c6399a624cac91891312e5638c4a9e032a347804f3195163c02783ca3b1e0d3c7651c8f06985728846154f1b943e30aa660ca1d19813bee50d8cc0997f286465f4f25942e32fa65eca1519793a2e5098cbc9e473c8c4e84c97992e2702791cc97137930f64d48c3c9e1b269c61e4c47934a311a620c9a3188d31164d08c449887267c6214f0b9e16310261fc99b1881325e64b8c3e9e17325c4ce4f0f92ea3c3a77cc9731e1d3c464b88f109a8f25bc7884f1392da3c4a6a7c96b1e253c9e4b48f269e53259c7934d4d9a9a3ca2790c9631e51325e64b8f209a9b325c4b24f15929a3c52686c94b1e293c5e4a48f169a7b251c78b4f19928a3c6269dc9431e313cb64a08f2c9e5f24fc7964e879d0e3cba795c93b1e5d325e64b8f2a9d0f24f464bcc97123d3c164918c97992e243a781cc9712252c564738b149a8b23a458a4cbb91ca32ea6a5c8e3197532e64708cb89d07237c65c4cb791ba32da65ac8db196d3bfe77f8cb49d1b235c65a4c97992e3a3277fc8d9192f325c45f4e819186325e64b88a89dfb22b464bcc9711293c7e44c8c97992e220a656cc97110d32c64328cb0995f218c6574ef59dea32b2655c85f1959325e64b8caa9deb325c4304ca9907e32a2730c83d1951329e41d8ca6994b20e46534e299c523292651c8351949325e64b8ca29c5320dc64bcc971031314e64b881c98ab31546294c9d993a314a64bc809192e1fd2610cc211c51330e57f8cc299231cdc6484ef38e723242624cc491de5312e6258e609893312477a4c4b98963c7a780cf011df93a167428e809e033c0477f4e859d0a3a0a780cf011a953a167428d449e032a447804e85951e3a12783cf071e053c267848f049d133a247434f079e0e34ea784cf091a793a267448d0c9e0f3c1c52f4f099e122972744ce8914b5) (ReplayFast.packedGroup 6 0x1dcc1718770993f3f0c64f5035a06a41f43524bd197a22f3471950d185ae0efc1f150cf8c5a3e52866c6f51ed5432e06c8c1c9d9317ac7648ffea1931fc471787f2a18f318c34950c58d5e36ec7b14d0b99e2342a6fec3bf1bfa3a52861c9b902be26ea85ac3e907ca40fc1e18693006a42d2860c6af03d6345a85fc0b10d3942f624a84cca1773c1474650b980aa34da85bc03b05ae3a8c85ac2e10d4a0b5c349805521670b8c16b869302ae3d1a858c5f90d5e078c68b50af820a1a6a804d0090d6138963028e24a15b3d0464350ab8d3a33fc7c950a981ba334a853c1eb0d4d3a6e6ea8e9aa14b33c42228f8ea147318483950a185b63d0a84fc48f0d39427620e871b083d426e211841f078631847a35099812e321a84bc3bd1af5425675c83e8a12702f469b50919dda336a806c0952019423e5c38f38a11b273437889caa11726e40b189baa1131a7c843c12b1ec942160928f64a107205c1b18814a0733ca44628f2f20722492840c9fb0dee27e283fc233183941f64dc84d9137541ee2df85c7183d31c64498c71112141e68398d26a0ef27340b489caa0eb336477750739b061b8c03e4f539b621b4c7a9507187d60f8c2e38cf0a0df0384669506d9e6e1a92835c1270d6141a60969044a0cf27ec0bf89f8a0cb30d460c50639e5e3ca282cc36520b1418623d841ea0bf36045b38c1ca0bb3184210505b8c5e36da649cc3f13de282477d8f0313d6281464950599a360d646198c1a96eb2dd47a750579d72108282acce107d1414e7b0840f1f4d414668d8d9ea09f33c43198f8e9d373a6c358504987b64122826c9fb02fa27e267acbe719e9412e53a8a7703e607dc60c504987b2307a823c0dd01ae3e9a822c0dd01ae349a821cabd1dda2aea820c36506b2306a81fc3e90e0e0f9281ecc371dd940ee34e80df0152397a731c34f1cc540e665a891497233e5c5c88f8ea06f31ac6465035937205644dd4fe5917a02b445d4e6386aa1ad2819c4430a56186a7facdd51ec939061e78e40a0430f3c1e88d76a0471a6c7078c1b088e3e42662ccc50d4940be1f18ee5205d3f6e34b82f718a70c4c7af4f7b8d2e0bc47ae835506ba306a80ac2e31ead3fee3588dd51f65348e6ea86b0967322f477788ba9fa31a5c2be8be71eb9384634b848f1d4a35fa7fec9fb13f23ff427786b49baf2af46b08aba9d5f12642538eae9c7b1a7405480e71f6d33ce2c48cf29c5f018402f8c18a023369c30d4fe3877e400a7e5cd0f1b8139467af8ecb0835362635380391b113fbe2118ca11fdd301e35685c11f2a301c1f44ed598d2015476a8f569a27205c03388149ffb27ec27c89f89c1327340b589ca9b133624353500788721a6480383ab073e1a5c0f183a7075a0e646dd8e091ffa12fc25c86890d62345c14782910bf21a746898d8318c2106c20f83c3200a0efc1e083f907de0fdc72890311e821a4c7e5869b1a4e00d46188cf11fc63e42689c05100b63f2a7fec699200e0eac1cf869703c60eb47fe8d13202238bc16b86931c7a01546eb8f71091a045c34e4d1388721a64803839f0d2e40141df86931c7a015408b8d1f20621a740858d129ffb10e434c900707560e7c34b81e3075a0f0c8088e2f05ae0b8434986a51c7a01546eb8e23032a2d646c1848d1b4e1a9c00c869d0bea3ff470850118872401c1d5839f0d2e078c1d68de70d4a345c71185f91b4e34a2704c3ad07560e7c34b81e30d32382c34990071b7610fc16b8e091ca240446d38fd1097e12e4344868d0d62345c14782911f96094c1278cd70d3a2ce402d8d230d4e3fec80a8f71206213842ea8c611e821a6c7bd83e51f26314c60b8cf09fa30eac1d6839f0d2e078c80386991c1239448088da71c161a4c16b843f1fa238bc1de83c51fb61ac46bd90230d4a174430e5023a0463acc35390298bee345a7edc3ab075a0e7c34b81e3200e1a6472890111b4e10fc1478fcb19ae2ce402d8d231ff6405481881870baa1a6c35383e50c363ffc6048cf09c5f10fc6dd83e307d617542e385d10d4a06fc7388f6d1ff61a6c3588fdf079635ec7174fd187560eb41cf869703c6401c34c8e091ca240446d38e0b0d260b5c21f90030b9e0ef41e283e51fa21ac46bd861c9fa30eac1d6839f0d2e078c80386991ca2404421f828f1f96335c59c805b1a464054818818718c21a6c3538cf11fa213842f58fda9c130eb41d5839f0d2e078c34c8e0b0d2610fc803809d1b2e400c2ea8e09202a031468b50078872401c81486ad0d1a1a641d5839f0d2e078c1d690210b9e0efc1e083bb07861a4c71e80551b06318401a86a70bea3fd434e901919c21ab4818869b1fba33c419f83e4a0430eac1cf83ad0d5a1a3434c9029013a173c8108da70d2e078c7058693078a0ef421f90331af61872819c39f075a0eac34b81e30d3240a404e8e510d5a1a342e790211b4e10fc705869305ae0f941e283bd200e36ec35882912066398c02d8fe51f82341c7ca4e638d3a1a647b890311e821a6c7c98e6319e140ce3588da70d5a1a3434c81e31fbe1a6c818805b1fca3f046838f94a0631a6469b86eb1ee1401634c83bf07861a4c02a8f70a05f2ffc6bd5007a0521ab425e848d08261a7414886b10d1a3b5e1e083bb1dad408634b81e30d32382c3498e5120412e7e5cf8b9b1f1d3ffe7ff862299eb2e3467a50298d5a)))) (q (q (ReplayFast.packedGroup 6 0x40e28e5c69d19fe472c85551c98ac23f042b286a503c247228e9cdbb0522349a8c5cdbb23153b6e3408eda9d9f04940938ecf0d35474614781d31bbd305660a8fb0a39f160c75251cd98fa1b147cc51cb97d63ec28e4c195041d3ebe2668faf087a05528e3c6a70cda3ffa8e2c1f50429375609a8dd50d3612dc3584eb597da2fc467181e11d6945f6357828f03a63442691cccb1f5a1c9c6914fc78b9a461281bc6b11e66400481b4ee99dd23a9a644c1bf0d4a0b8434a4b2b856e2cac64481391f8e04ea77ac2f11de946162fc9184a22344443574f9f8d6234043998f9e9a4b34948be8696974f16f45d351c381be03da7f5cb491fd54706194869aa37f1a547078f4aa37b0c8c1908d72a37734147af4d5b85fe356a8dcc0e101ed46de5c38dbea36b2eb435a51b39a4a46c667181e31ebd46be2fc85f5234a1a9a8d6c9e5211a278a8d5c10b087e1a7a8d4c5f92181469e8d386aea34b469435751a7849e46960f08d16a3471abc87d86f92189468667b84bb233f3a6c7b24ba787ee43cc5d385190c413f3635681b51f99467634f810b1ecd466e2708692a25701748955113a226106a8ccc3e3232f10f421f8f6699ef33dc34a4e31852238c28cac5f9231133d667a8d00a3271abc1cf869703c6401c6885191820a421a853c2f7214d463e28f8e06a31b1abc87d8d1123170a4485550b3a1661a928c4c51f1a51461e64186a4a30b320c30d51838d5e401c357839f0d2e46060f18d10a2071a5c69290f698931a542ab83271e953a167428c4898b7316c45b4c5598aa440a8bfc3c90d26028c34c517d83de1aba67bc3ad19ee1a7a764c5f11d913b5e38d8ed6a2f70b5c34a50a7a14e1a5a7eecfdd0d593b0676086969ac7358c34f4d6d9ada1a7a8a9d1530d2943c68788696a01b403434c4ea19d421a62808c5f92021340e74d8d0298af315c34c4f539ea61a5a719c693062638ca5a7cb4f1ec545e626d8f74a2ef1a7409382911cbd38ce16b8e32a2eb148c3104e338d260be471951738c421ccc30d5171852a3d8a8b2c9e913d645944f2516f893645aa67cc51d19f145b614d8c1c9ceb422c73a86a6a2d71ac46ea8cd0a2d306fc352516792163d04486501780aa405a8b2c9e3211a3c0a8b1c1f90d65458681d8c1ca02f1a4c16c9016a2bf33c4897501780aa1a4c17d9016a2bb33047988a3522b73c9465f908113fd456605183e897432e6c5d08422967302c459c51579c1e3e5a8aac1f722a9407e80f869aa2ab07cc7f68c2d183135b63468d6ca2a70e7c1898f56a2a31a5c1cf8fda99f31a9c2698cf8a29f2ffc5cd8c1ea29b3b4c89050098d621a04804514b8d5e07646a151498d2e360c6d881e91bc9451e61d8c1ca28b3e845a28f6a9e0f33ac07e8f8c962f2c5c5038efb146e280c7928a351e0e27fc7458a331e123c048a1ca891a723a228a0c1bb03b633660b08e449a37205c40a90831a361a7259ccb392252336285dcf291e4e257c7959137217544fe542913d9d0a2afa882c6931922004c7794caf995e441289dc95f08f2257289cc40b080a0fa289bc8bd07f622ea798ca371e0e32cc79851358d2e0e847ed5133862a306a898c3e519e242bc34c512f87ca1c6c1f3512d8aca1a5281ac1d103e2084a845d08b206a1a4a895c05318313cc65438f30a093224c8248890a25322f445d912787f602d434e51258d363e443918f8ca24711746e951218d2a374c38a8e0ca23f093c68b511d950e31245428e84a2370f3c1e88ddb19e144664e684e31395445e7e588909907093c6414e69863e39a288ac6890d61444e6718dfea22307841278d16a21f31a41e18d369cd30cac7348e2ea21b1654107510b98d2334a884c49509361a6c13286b09cb3092472c51079ebe2f8c6df4cb19a0a3d8258ac45d1f293c8e24984911f721a7283ec6a70a3a38dc66f8be9099e306a66dc6b10d5e0a3466d8b711ec53556357828d048e3552649c5290a4a083a86bc2a70d5d35be34f84931add42e634c80992171435686a90d719253f8686a90d71fc13c2686b8f08a1a7434c83e8f229d0f434c83e8e869d0341f48698e809e3f434c83e8f1e98bf317c58a4d4598be3512610d07d1841327683e8c9c9dfb41f48698efc9957434c6554c5598aa32c27e1d07d1f853c7686b8f1c9e0f435c7834f01a1aa3c0264bd0d3192d3cc686a8f309d0b43547424c95a1ae3252659d0d719653a2686b8e889a9b41f48698d4ca20b434c4445103a1a6222a62dcc5b114542e685c8698a20300b41f14dfd9bfa1a62724c68b0d1a1a0410a8e491ec92f8e5c68be3183543fe2e78c66a1fb10f421150fb9b7634427f9c1dd1831428635284d321412fee6948bfb1fe543e61298622a1ef1a5c7528f9ca1eb1ab42ab8635198d43ce1fb83ef0d6943c601a81eb1b05429e63082fb214e360a877cceb0c5e336a876cf411a4d43ae14782aca1d310fc26650e79b7a1a92872c699021637a2871c6971eba1c647af50df8d2a0c4c86f50e18d3a3e943908fa6a1bf0b5c7ab50dd82be135435250db93f613dc4fc50d98d623ecc7bf8b65051a3072856d0ad0d31327e7458cbd1dff420477f4c57820a37727a0c0e31e821a7262fcc5b114e317a62ad07d18aa20c44178c57193d420650790811421435e52b8fc114b1435655a85f91565316e62d90d390fe0f0c440507d8d2a) (q (ReplayFast.packedGroup 6 0x352e6a59212997332e490a4e839d064852653cca721852fee5fd86ac9f5f3ebc7b24d319a621a5a921d24321353ba6774869896572d245954d918d1236428cac68f23292e0e5c18694a4a7158434a4db39b661ab28e8d1d10d5d421e843869ea31f1a2c8c751898d1e462280accf7202935668bf8d58a4a317e412a524f887a034a5d2cba50d29433686686ac964b2c7c592513f9a4a0a8a64fc5c50be2186a908c57f1c1d481635289e520ee48126c7c925115e363a684c5c7078a0f8a8aaca7522aa29da5c1c5611ead487634a8ba51eae1564707524da49a4322846c9f1211a279265bccb72439425e5ff90969ef33de45c18cde9af335e460f8d0918d5486e21a90d0988b173c8178e4ca047455c8114efb9df6482a620cc41241d310e6218c41188a486c907921113b2274c4ed89f313da45764f4915c974b383438b8dae9d3f1a4c74f82fb1749456e8ad8c9f227d48066d38d80a443234c8b390bb1a2648825adc9dd13e23c6c8218c6b13b22d6c4f68c1d14123824900524d9862487e3f887f3243e0c7c60d524b88ba0fb2924c33b1f19491e25084cca103173c6ca522ba456486a5d2cba5084130ae9198f04a47f48fc9074f1b9e3630ac8408a06a09b1a9c508904ca04b1ab42b29024a48b319c3534d8f918a488a6e1cd7b1b8544fe9069219227d302e6048c0b1b1d490e20f870b08453fa61928fe8a273170489c524196fe374a867c6ad0aae433a91fcd471881342686d8f309ffb283c7fe4c978756325c6845237984248da657cca3195d333e34f8cf7199e325e3928faa994b3294861504da09a3cc2910d221192d48f63178f9ea47702c460e5237994648da91cc5f91a2d48de7908caf992e32bc7954b17a186329465388311d0b420c6104f259e4a4832919cca3192d419e21e843f1cd53efe35882911f7d2d6e50886a716b6419c8219232a1ab3c4c8ff4efd9bda085a7fecffd1e61317e67f8c5ea44f10f491390fca23b32cc744911c9b0f474c6c351f5a41222cc90b8c9d194a430c44d88af119632ec909892d1a7a47d490a89291a763c44620920f1dfa3a0465b921d124a3cbc7898c45242227744f88f291886486c4ec89ed14123bec9058d451e2a3c3464c8f1b1d1a3cac79090d5187e39d45028f25241a32cc5438e85150a3a2490c8c9f1e06434c4e689cb02da2c5a91acc43243627649164cb5a43a32d465b88d31fca3c12919cf3118d548c633290aaa45f30646f681b3042d32463498ef31922003400886b2a45b30fc4f78e7522bb28248ae51f9a3f21a4a80dc69b2036306a915d16718854576615915ca4531c9c7d652278e26109281cd0390d353a2e7459218a44b353c8ffcc452421458e00781fb22c53f866228c432422486c7f050d5a1aa30fc8d689ef23fd2c5e45e88bb01662c5a911ccb5243948866108ca2967322f459c88baa43f1fc419587f29cc3310c90d4f4585be3d1258bc0af0d6547de8fb8814995f3c1474651cda39a1a4a712c6b1215618e47125165958a3a1281ccc1b1c1e18f47375167a2ce40e273ace7522c9430e8618caea3d747ac58b50bba2ce42ea86ace7523d64352869d167218639d48694e87a2ce430c7434e81a1863a0278fd0c31e3d3bf68618efc9947430c6514c3d9cea30f2781ce751e053c768f58f1c987f39d461f4c95a3d632526a6d16721863532786ce751e193a368b38e8c9a8b35148b38e609953459c6a28ca8a43b459c48a521b9cea270a90cd1eb1465316e62d88cc98ab3154450521798b6233a90ad167122d484e8b38918a42339d44e2520f9cea271a906d1eb1469482e8f58a36a413315444f52078a3a17443105037958a40da902c9ed13a647fe50491fea3af12ac2548ffc9d93186c7728ec907c943368668ee6a3ef205c68991f69b6709841188f6c9a5f08cc0ae824d013e34ba592c693164a36ca7f0c9dd1e1e3cc68f589dd13b227cc5038efb18563cc47f08a35235a475a774cee919a5371e2f98dc6a407455410b5117a22e224a900c9d323ff27a48aed1eb22b944366d38d252219327e6568c9ea2bb28148ae4e218d3a038434e80631b3d422e70b8e351c29385e0fa8e16a193392c864869a98bf3484389842298cb319434d4b9d8c462e746bd4d4598b6351462f91370d39317e62d8d4518be3f944694c5b98aa229c62d5167a2ce1a6273ace750d4a422c71086a69a8b23346a251fd8d2a1ab42b28f9508b238a262acc552187216c67b88589c4338848618692981b33c475c8c0d0c4147ee6348f70a3f3324400a8ef2a3ef0d9c34e51f59d0632e48f9c8d31fca2312846c9dd13e227cc4f1908d13ad44fe6598e89150e44fa7dfc26319a146068c086aea27b44f47df8c4b1cce2bc288fd11f0d5d430612790c0a3e317fc7c24dd1863a37428f7cc691a6d3a9e02d8ea6a123424435851ed878e106a5cec41b173a107a8f5ca311b4e28ba8f4c69f22123eb27c1cbb11f05479e0ab8f4ea3cb10cc85ec48d2179478e1238c1ca3c317e486251df887e13328abc69b0c6a2f045dd91569b8b33ac2ea864d1ed52dd65ba8dc4a3bb107c20d8bff19fd473e34b8f5f239e35fa5e7cf5f179e441a649c51d1926078435351db85ca1a528ecc43d08723d9a8ebc9d31e4a27bc50151d585223d8a6c8c49b1b2134c66bf8f5f00d234c2842d0850d3d40e634e895d226e) (ReplayFast.packedGroup 6 0x1a648d4868d0b9e3bc46948da7199a124c2468d110d3a0a5c14886b11dae387467b808319763eac3368fdf1be63e54736869a9c3b083c70e86a51cee1a52666c68d0d321abc8d48d291b4e10cc77885cf165a078c666820f18e61ac476b8ee119123e5487d862f0cda1a6c6408c63020a1a4c02a8d9d215239fc5aa4c73965a1abc0f1868d0d3246a46948da70866333463982131c26330c148869d0d2a3f8c8038693217a35b434d810520622cf473c908a99871abc0f18d109efb1ac413881f51ef941e61488fdf200e1a742468fac9a33124c68c4b558d3a2cb40f18b55091e41e281bd037198539967328cc29e673ccc6614e999b4e3a62910c91d241245144968d3d1192234c74189291a763c446208d451e2a3c3464e8b2d1506329444d88af118a488c4928f2f1e2648847f04ff18b823fc28b2c45d22413ba66568cbf19662a1c7749164a117422c3524b2d965a404c34386b0a027404c34c8c670d5a042c6288c970d3a020c7dc4c97886a325c34c901318ce1ab408586af1bfa36342fc8e7516be1a9486682631c421a9c77b869300aa334c0418db09c43319c356826304c21a64809810b0d5e3634123824b183a38847544b5f8d2a1a648098c670d5a042c6fe925a98cf1a2c5965013965a1a4434f4c518d222cb28a2c8c9242d42e644d8c54992f1a643578d8d165a1a2c127824d04921ab435386910d0e1cbc34f86b1192e042c85c86930d2a45147538ea9183a09846288f6aa28b1ab48a2826318a317548668ee718a2404a710cea7192f07647a9c28f1a21473659491cca09f1a6c5f9904e9e7b17bc2fd8cf0a25322f445d91292475405e170901707820eec6788f3d225d405e1f18ca11e792cb634c8b2d0d5a405c085869f08661a6459686ad202e041c34d869502161a7c7a986af24323eac64b84a11fbe1ac47108d1103d607640f486a718322d0c1318f6d0baa319a80bc4350d32405c2ea8b5f00aa1a4c868869496bf405c3578b2d0d5a34dc7548b5f205217542fc9245046241b2922d245183940a68148d16a48b091c92250298d5e405c2ea81eb18ce1a9a807c249052a0ab280bcb2d0d5a10d46fe8fa10d2a496c0df86a4a4b70b842e883e2a35346a42fa86a69ea72cb434c86ad0d2a0eac34f810b1bfa3d4c92d86a7202e1a948668ceb00aa1a4c16b82fb201e137c26e8c69205233dc8d0843d0e2e17d46e28ef71d3e1a747dc90850d621a6c6bd8be5171d371692d86a70a3e17d459686990d5a1a541d5869f021637f47a990170d4a433467580550d260b5c17d900f09be014402d8c69205233dc63a91a1087a0e6c1d480bd21ca37148328ba496b30a5c5ac869d24ba3d6292dc6990d5e2cb4356869520520eac34f810b24b607ac7a980550d26014402d8dfd087a46a46f18dc5a28a17546ca4de3887a0e8467b8c191bc631847ac8b591a21378e73a8d430d39496e35781eb223d3d4e3578699165a1ab467b8695074240a41d5869f021637f463a8f530d4e334c7a08d37017a468421e925b1bc617d467385c7241e371407c8b451bd636c482b4f539a6e02f4669843d03d63d4c68b8d83021a17e46309122974b1a9c7a080f91bd61a6c88d8ba5242238125d1cd7b1d722e8c6f551239cea1a72814ccf70756467276acd251a2d397676280db04d630640de828a9b6337fc0f482ff18c237fc6d881d91cb93b160db8ec4a4bb318473a4e7f8d32041473f4ef7877e0bec73a50858d3e04148425191a3221a7a852c69b214a307a733ce671ded2cb621a8b2d0d3e020c596869f0b9e1a5434c86af0ac249740f18ed524b61a9c85a91a92052042c0828f950d3611748918dd31e961a4c85b83dd21e20e0c1bf841aa0531a9c34f869918ea3bac6698e9b22fe3d048408693006a43c4839807d021a1a742488d271b763442596c5cf0d2a1a64357856124ba078c21f8b2d20521a9c78081491f56333c688869d05223f7c358869b020e3e5468b866d0bf23bc2814d02923113c06596843f0b9e1a5434c86af0ac2497476a8f010d2643c46b7810b18da04147ca869b1a96364a780c5cf24352cb621f85cf0d2a1a64357856124ba078c76a8eeb19a645fc6cb8b2d20063b846f383e90d260b4c16e86a518ce495c05086a71a52393401a81571b4e146c5d58b751e02372c92f869d022e344292fc48d099a108c24c90f29e03124c6c9841b1bb237cc6b9849f1d5e3c0434d525d8b9e1a643578cf70d2a0e8492e869300aa43c4353843524b5497634a85cf2435496e28f92598bea186a92bc5f91a2d4956668909b96d63dfa85ec43921792d5e5ab8f4e9dd32a1477f8e88a14f429c8ecd1d91ceb106c38f84209e031ac47809090987f30fc73a4bf78836107c5fb8cfe99cf43347b58ce70d492cf634c8b3d01b63ba2861d0cd0d493f567ea8e6ea42b3c0c6565213a1223932907c5d50b9e3e8280ed07b203941566789054a41b11748974cbd896a12cc7694eff9d163bfc65e4ee39da636ba628cc511dc5448e89186949a97191422a90b50d2932ee76a8694a2470b5c891903e9cfb1a6404a8e7ca43337640a08faa9e0309cc60e4f1d9e3a3c0264acc951e0132f665e9218a42f485c65d4c5b98b6352a905d2171a95315662a88b4995731544595209a41222ca651cca319553306660920a997f32fc9064c47988e483a65dccbb2425))) (q (ReplayFast.packedGroup 6 0x332621e83e2a0a3414434e4ba18b7e41ec6708ba107d533365eb910698a71a5c17c8c52973f0b847724d2b8d2e2efc5e1831121ed39a634a839f1f8232246c69121062a39a283ac2f7062636fa893d12720e942fe1fd90bea11b27748464d599db23942853d1ef241e3f047ab502da1ce3072863c1d31a85439e1348ec521ce3b9a88ac6af04920a546b54ec584623b1283cc3bb0782407271ac43f20e133e667c86a6a0e70e7c8f78f9c9b073fb4679821497b32f5460d8bdd21ed2f565ea8bd91e9534a62fc8d2898eb0b5c016869296b312548ef4b6d96da3312914d229199538c66dd8e309c4706547114dfd9d5e3b4a8a5c2d705c21a4c352802d18dd3db64629233116144f634492469d172b1454186a513ca38244f689d3140627a479289ff1d163c245438f1d206e31ac69c8c8d1d1244f2803d0071fbe13328c2c5d1230948ee893923a995f38dc6578f86a387025c8e14caf82be1a92615c0e902453cb67978f2d126e3a347218c2aa0931a6c717832c987b056c7224c4798b624b469e8d471956232474189291a76353c6238d45193630f48ff89dd1e1e328c45788c5244624947978f291cc2276479889f3245a436c7909049195d36367e08c891ead46061ee8f8c9d4f3184064841a997706fc64491930d4945be884916e9c8f391c60c4b3d88b23d2a8d4cdbb05592cb634c8b2d23521ab459e869f0106042c8ce843d1976016c02880550d263a9c35791811b1a078c0618f6d19ae452c34e8dfd16b20bdc73a4f6d9dce3fac10a4cbb99763a9c7b6869923521ab459e869f0216334c7a08d3722fe020c63a8e9b233a10f435791811b76043c34e8e7518c2360c83984911a4d3a9e2fc8d8c9edb078c3574cbb8d3246a43568b3d0d3e042c69b8083233a02ec6c64d0b9a1640727d5c4951f592cf621c8699167a1a547d585d500aa1a4c1df8d949f571a6459e8695230246a4357900708663eac65d8fc11eda3a9c34486b09d4f1a648d486ad22fa098c7534faba3021a6459e86950d5e401c8d486ad19763f047388fa10d36042c7ef8faa967b46048d48b3d0dca345c35780830d2a33dc5b986990d5a10e471a81070d363f7c83c91151f55464e2e88ede967b46048d486ad0d322cf434d86af03c63f7c68b8b73087e38d4085869523263eac34490790d6138d63568d371d5245a48bf8b61183a3b7c6448b659f422d947734b3da30246a43568699020e40c47e68b3d19a645fc71a80d70d3a431c24691af0d5e345c81690a71ab21a9c349807d228234aa863d0310d3246a43568107087e431c8b4c5d122d2483a8d4c5cf23512e8e5d18b9f084144f6542913ca35310d434c91a900aa1a4c8688694a35346a45968ccd0d2a15944f286a50106265434f880719ee1a643578a83123a35146648fab199e1a744af8d131f86384c7ef8fd905221a6c49b86b101ae326c786903119a645fc6cb88a7020e0f8c80188d315be0cec3498d19235e1fcc75e80a115de20c43118c21183a445c81b8ca52466328c3378e09217222c47858a77189e482c4658cb9244624b449489251a7a34ec7978d471a9e42ec6214e138d5e078c6884ccd965a46a47e086af03c61a6410782151b4e333470986950d624724353868124b133368d48fc10d5e078c34a85650d4a33347a8815b21a21a4a666c6af199a1a6459691a91f82078c1078da71de21a548e486a724b21a0435882910d3a42c410a82b31cd63924082869b238a36342fc86491bfe030c73a8e5307760f04802841f20323d0460692492039333635781e31a2142c659691a91f821abc0f1820f1b4e42c482e4ef1965a46a47e086af03c61a7c1078da720ba17e468b505d8d1a34a2863c69922fe026486383e2a353173c34c91a90d2a015490d8692a35310d42e791a89ca7124438f8d171ca6360c2fc917f20b946a68d48ef10d3e020c34c8ccd1b9e042c7618c749b9f373c35791a9199a0a44358862f0d023e52666cdcf1c861abc6668ef10d3e020c45381e30d321a7489b84910e3e2bbc68b88311b0617e40648c61084234cc1df83c107764014082810b0d263d0449a8adf0d2a201c8788e4b0d4e283c8988c79132e1ac47328d39191a48846eb8ac518d544c61e090db19c244c482782d305ba475a6e7c6af199a3bc434f808303c61a6434d9085020a1a746e784911b0631840608d339a2e37f42fc8e74a3531abc0f18d10999b1a6466680550d2a1a4c1df84352101333621a86af199a36ec5968ef10d3e020c4cb88a703c61a64541891d1a8a2b148d485cf1a6645fc6fe83bf07820eec802903102161a4c6eb8f410d3624d456f8695100e390c63c8e4b193a48243588e651a720a4434e895d226e2c5c64d91451192226c786892d115e34f44628d47197231044948d3b1a9e47fc4ee8f0f1c16234c8b38e6115de323463590a319fe0fe41f7904f07a6407425590b505a60b747fe86a69c171a742068e0b006643841b1807c9a67173c34c86af235233346dd8ef10d3e020c0f18d33083631846c1807d20e60de41bf90690d360fa470e8c7519a63a6c08990ec9c3b042c7a58c79089a114c8e986b0a0d31a7c0418699020a31d48348cd29a671abc6668dbb1de21a7c04181e30d32345c06480c3018e01f48398e6b1ee234cc74d90eca147107c85190e0999b1abc0f18d109de310cc59686af03c6) (q (ReplayFast.packedGroup 6 0x3916722821699bb45046f652158d4a278c88c921498bb1a5431a9133237d40ae63086a7032a3a7417b8b610d26055c04b8b750b9e10d460e9101205631ba7d5c1271f553cb61f1910f1da13d665a3912a9bcb37b460c829d1cf5342e6d38210a3ef47dc9148696994f32746528ca71a1620c27e7c32306423bd27b6cd3b1e3224dc4928e431eda488a8a4d14900ae3f3c6f281d91eb1363e6518d8f1e59342e9148c209a130b5c6848d0aa43b1a5490e8c5d0aa644ca667c6ad1f423a8483f4e459c8a37b26d9ce17183145968b283e4962b1a54170856507ca2c54890516d8d623bb47d9c6b11f663dfc130916c9fe71a4c1e284df1c65389e34c80531c4d2f6e5ed8bce98a71a7c09581051edd483634a85650bae0b847b4920d22412e7e2e88b9ea23b32b465f8eff223945be67b808321be1a5a60acc151a4d368e5de8bbb0d2a44cc7ab4e69891e344a6b6cce90d393eae80f86b0a3771a5c17f91ba9bf31a545968df8a213306c6eccbe717d634028d5d1ab102d36460838cca9f5b3e3c5bf901e96e70f447c751279c86229c91b5229902e410440a4e85993a329444d88af118a3c2c7f292331d0a1a728aec9db13a627c48ae509f93de27b48d689d2a3cb11dc21351559a724554358516b8cce349a5a8cb511f6942be6928dbb1a213d4e7a986aea3c7092c8f1524785fe337a749c1f11d2548d66d386209a2b1a5c60d857b21ed2fc67a08de89efb3df48955099983244ac84c5019a032338462fcc5f17e2345284cc0e521313c9e7908f2724692ede35781dd19d1465668b911f232a1a9a665c6ad19961ac42198bb69b131a9c0ca8d88976f1a1434a8b2d0d2e0e7c7098bb7248e42ba84dd09b22d52cf659e8f94a2670c448995219887e41745d98e4ca1670b848594b6f96de3312674cce90d5d3f7e3578fdf1a21332e356868d199547f60ad81b91c89453634a82ef237a4532665c695165a1a5c1cf84331c26133466581050d3647f435292190d5a47942e786950d5a15842198f950d5e427c68882051cf547f635685d723f9479634a8b2d0d2e0e7c2198e131996041434d91e50d3a05248a88693235e3a64914912722fe02646ad8d670d4d48a634b8c692325449e34a8b2d0d2e0e7c8f2869d1ee2038470c86aea48f1a1492350bfa17e449a7bbd155246d35f60f08d7c96b31a545968697073e123c5ac509f965a1a5c34a8291213e401a658ccb10d2d2ede59686970d2a10cc68c4d898d4e07846c44c019c2647a291bcc9d194a32ac4648e83125234ec6a791ff113622bc4629223124a3cbc7948e6113b2316c4968d3d1a8e31046a28ef91e1a2774787908d1e3648149168d1b246d2fde5de8fe722aa3cc2658cea519612e9e352840d174e10248798bf719fe14646008621176e3dda8dccdf1237237b28c9c6af052246cc68851e9a2a21a4c8f4843323261a545968697073e1abc914810b21ca47bc74a8b211b1a46cc02e8d111a2e2dcc7d6869d1b221ac48be8c1921ce098c773828b16ba307406c869b0d1a47926c8d193086648a4357810b0d2a2cb434b839f23de46cc7d68d910d393eb63578d110d2a2cb434b839f0522315c358913d0d3548a635791510d2610cc8c98695165a1a5c1cf92291f5a1ac46ec91090d3a0a447d58d10a2131a545968697073e10cc7d68dd924521ac488484950d36041c6b681bb036a39a46d180db1bda3064147916e9adb10cc7d684950d36041c8848d6d1dcd32ee8958d36a357416440a515f8782457a8f4c6af23d246ac65d4fab8d3a3efc02980e11ee13efe0ee81d30d6237b47df8c1899771a545968697073e47a4083869b19763eac34e8fad1fbe376491486b118a60b5c34982e10d4a32247f98db3199e34bc66e903b1f6a30748078d2523660774671831520b23d82667cccf19c634427f9c695165a1a5c1cf8d6ca3d332ec34a8c5305ae1a4c6449193165a1a5c1cf843f2452332c358868d22fa3b9c8f482630d3a44ac14880f71a2203847f94cbb8d2a314c17086a518ea0b4c16b8c8923262cb434b839f021647bc35784332366345c68885f91d4e32ec8b48d930c46186c7eb8eaf176635cc76991b7084d32ee68886930d121a3434886b11dce3e848be8263055e44ac10b816f1e8d314e629810b165a1a5434b839f19761a9c8c991ef1afe400c17f8f5e98a72cb434a8697073e32ec3538c53087e356c9148ccb1f5a1abc358868d1bb235542e891690d4a041c0df8d2f1b661a6c24a8e351fbe30ec8b04d55887e0f8a65dc43f197617541f14cbb887e1a545968697073e32ec77091171ce23eb434d86af1fbe07846884bd18aaa0c9c8904c538d2e1a54349831305f2314c5e88d7e9dbf45a476f5193a2fe1a545968697073e10cc8a88693012e028404c8d5b0d4e464c2ea83e305c20b7416986a5046230746aa8d931c76129c66791af05de3ce471f4e3b965a1a5c6ad86a71c761ac26aac6890d6238ee71d8d54a32745443498099165a1a5c8bf8d5b0d4e32ec050809708661a541cf914b07c6464c77086a5222e48a466586b10c3236cc8a38ba0a22f042c7d0500386e636bc8018f56a2a31a545968697073e454417b831305ae437c6df8daf20072f1c8014bd19b5e3d5c5e8900397ae2f8a7f6cfed042d3f663668cd29c27124c689cb2d0d2d333e21c91af08353d1629382f31e89) (ReplayFast.packedGroup 6 0x36ac0914dad8d5e466435685cf18f21ac47098ce903c61a5c8ea8bb7052239446758e7b18f637b4735906701c202dc05f91651b5a048a63bc6ad0b9e1abc345856118ee3e543588ceb052247547eb8c7b20cd4666709869f0d36315c728c0950136384c34f8e510d5a042c88a8c1d23323f045b251999ca21ab4709869f02160264349917f23322cb434b51998d2a0b5c86f8cf723064662728c0990d26173c90d8694a0bb344c4af51c79bba37a47a08f8e9f8f1abc1488f629efb1abc35882911abe3bb47be4d219162390c9194bf99cea2fe46904e8788ba114c7cf4f279b7a443c6f34ef99df23b7c08586989df31ac413086af0d620a4463d4d478d62344c34e812704c21abc1488d4718f63b7a6a3c10b0d3137866f08fbe99af45f466b4d138922344a78fcfc119124482650c3bb19412c8e591810298ab316c7e18ca51842328c62a88c91d0624bc78f88b1118a488c4958f171a8e31046548ef91e1a3c1474689271e32353c8ff89dd1e1e42346c78f271e3e3c147468f2b1d0e390c49b4ee99a722a0c774506186d641826e8cf571ba236ba5e8cbd10d2931fe5948c7e9dbf3b7c0aa4ff78d2a31247fb4d598d2e35647af51b39bc237b2757cceb1d2539267248d109f5f33dc7ab51838b9e45a43564edf9b663d928d8cd2523612c9e0298b269fa736ec7e94ee19da61ad41f58b7f0699490634a86b51da649041f54db3a35e36ca849d093083536ce6d98b2d0d2d36ce34a8147029636cc70986af1dc210f476f85cf07d22df4346814323063ebc5d48eaf1b363b648d94eaf8d1a1abc709843d1a2e34440618eaf243235cc20d4edf8d3230043564ee19dc23b7c3564d9b9c2607846718d9a9acb35943574db39b663f1c8e38e130296051c21e8b2d0d2e1ab434686af22fe0efc1e0905d1c9a3b5c90c86931b4e1ac47288df91b262eb477592531fba3ac48878d1105de1a546fe8f569dd71a641098df11dd539461df86931bf23494596869919c639427e3ce13028e10548bf8df91a6e2cb42fc8c691ebe349468b4db39c2647a434c51b5976646d281ad0351b65471e21e81470296050c70991c71f8e1ab434685cf0d3a45fc6a091950a3e327c76487070d26341c5fa8699165a494c8878f951dd62d3c6454d078d5a1a342e78d0724a63e528cac6af087a051c0a581431c26471c7e386ad1a823f5c34e868d0b9e1a9c8ca83e520e63b94295851b21813b9621e8fc70d5a173c1f28ee50d1a381c30e8bfb1812453a839c3a5165a1a5a860d17f1f5e125c34a86af0d5a158489f90c10d2e3b64839834d16fe35da8cac6af087a051c0a581431c26471c7e386ad1a823f5c34e91950e0e1a4c7088c931b121a92708cfc70d5a1a3420c8e069a831ab434685cf22fe35046d48e1118d234da708d1a70d4e1a7434a855d1c213506356868d0b9e469c353869d232a35043578c031f2a2f2c84b4e11965a1a546fc85571c21425e8bf8699165a37a469b910f1642425c349912b186637e470850979ffe1c1c84b8ec90d62369c6498e190d49300e34685cf234e1a9c7ff8d410d3a45fc3238c030d322cb4775910f0d2e322c349870722a5322e34b805d225630cc34a8df916b23d5c7a58faf1afe0b4c24d849906ae322c8248fc90c854656356868d0b9e3f047ca8ceb0d1a45fc7758de9221e2c8459f8df91b7a3ebc352849b232a06cc60c51959d261aba5a7c6af1fae2d3c8ca4fc798021a626d0c3e11b423f047ab51c79c2645fc21e91c71f8e1ac4344869921ca37cc6fc84cc9f8f1abc14891c71c2645fc0a58147087a47542fc824f0d4e3f1c34c8b2d21ca35c4887869701c2349417b8cf91aa23d7c35284c118553f1e35791d5017e02dc14891c722fe050c0a58147087a3f1c68886930d5e46143448e8f1f7d461634986af052245fc8c28c7d0d4a43341319149164a30ac6cc83a507c2429a615ce1922d24042592cb2518553f1e148868d087a3f1c05b80bf1a523f5c3528da71c322c9409191cd964247328e3c43d028e052c35685cf22fe471c3588ec71db6315c34d4ec78d321a348bf8ec6a38f10f40a3814b0286384c8e386ad0d1a1abc8bf8291176e36e45ff8ddd1a6e4754674869b016e36ac8cf8fb49b731abc14886ad0d1a173c6d48db91f822c7460c92531a7d2c7659686970d32038434a8c87073e2c7458f8faf233e367a8e3c6ad0d1a471c35786b105223a848ea8e590bf209341389212a38f1a64356868d0d5e45fc8e38ec79d8e2ffa8e3c6ad0d1a173c6d48db70d2a37e48e491c71f5d41fe762907e98fb1ab435791d5230a3964352826121992ffe2e786990d5e45fc5ff8ddd1a6e37a434d8b2118fa1ac46058c2298fb47546cc8fc71a521a946d38e18981717f46058e4c964f318407b8b29164e31f417b8f4c9faf1a2c2e78d98a09f1a2c30d50c1a1821aba8c0d1811b5d343e4488d0f1125427e4ec909ea33f12548cf4d798d4e283c6bc4ba788162e9a72ec1071cb93d1621d8f449a3310e468c51519c2645428fbcbbd23ed2e8e5d18d7a974f101c5d34b15962a1ab272ec2311cb9339e21e8ce6988b1a046225149a2921a5a84cd0990d313d161ce8f44a22f445c3564e939d261ac26becd7d0d5d3b6e76d86ac9fe33fc43564bed97da413a753c5f91d4d47568ea86aea3ef2f048fb514f980a453a807ce432171))))) (q (q (q (ReplayFast.packedGroup 6 0x437c1cf843f099a37e48d785650d4a1a647348fc11be63b5c6f48d5b1b3640ac20d50dfa3820e7c86f86931c26477c21c84cd0d322f1c66586ad0b9e3e5490c869d20ce1a6c59e8455221e0fa290cd1c1178e1ab42e78f951b52384c1cf86af23be37e421c84cd0d32332c24c8497243244f45ed910f180e2fe25edcb2d17b63d2a89ed1c105e60bbc9208ed3221e3d5a90ccbc70d5a46bc90c51df9a3247025e3c6991c2647a2883cb5d18392f5e5968daf17ae441c5e38f5e999b2cb466651538d3237a47b190c51e82043c7c94d9183ba345a5c6cb95171a407a734c10b199537e66fc86ad18021a626fccdf918021a626fcc6990d1a37e47348ccb1b221a548a98693013210fc8ef913d16b2401c74d86b10d3a40ec5db8f631cb246e484d51539bf2454a6c8c69b0d2a36445968df922a61a4c34a869b0d1a173c7348dbd0d4a493c6bf8b4105ba0b4c6c18f5f227e470473490e9087e3ffc5d68b971d36026466585f9049a34a490c91b51cc635dc1af8d050d3a38f486780d71cb23df407b4d8385fe47025a0cb2d1cd21a949278d7f1b5e3d5c5eb8b8d2375454e59691c10d2a39a418982d722a636bc2ab855d05ee441a6c8d1c11db2364434c50e98d1a43a2734ce690d3a391e8cc86989c631abc1488f629bc31a7435882911bc146ce8d986b097ef2cb441751c1965a1a5a717ce2f238132be71b8caea0bb049476f4c09981210828e3c1571e91329e0858698a04b0c8c7cb4e2383c2388a900c6811c9932be7008caf2401382670491289f8b042c34c51b3a3663342927c6a7049e36227decfbd249e3f1406a51f39d0647cc65c50678d3204146ee86cd1cfd41d683a86969fcb33ac1328f949a33346434f4e518d3e049c7b75035997244dc4624e15832a38540ed9034a3f72cb48fd8f5e9bab41fc35251998d5e384c34f86952332049434d8e4b1c86049c35889351baa201c728899715de3f9483386ad15be40942e786810c5e279476d90cf18f22f2c7e08561123a2cb46538a831a8a1a5c417900f1136469c8639229228a23243538c21125a48cc6908d3d118a3c5465c8f0d125234ec7888c411932471c09f88a7196a40dc4928f2f20ba3c4c73091ff13b242345fb8dbb021e38c475d8f710bfa18147238b4100ba360c7f98e969c8f3c6c8aa8e47240a30628e3d1a70d4e2cb434b8bcb0d361ac431786811baa37a48e391ef1e82043c1e7901f1c9e435c7078d2517ca37643068fcea0cf419c709869f02161abc8cc81270d6239448728ea118ee043c8ce8d6b087a17e472c91691b5a45cc7629186a0cf384c34f810b0d5e4664728906721ca3a840878e591ad53f3e7e78f5ca18f431c35750679f82384c34f810b0d2a46647288b650aca1a947628de91b5b1abc070810f1ae207740e98c18a3331a547288e130d3e1abc8cc8dad02163d9421a8cf720ce3f049078d1f18d23a146a390e716ca195488886a71ffe17f46848693218e44aa742ce13132e3f948cc8e430d5e1a7c34a88a7241245146d69067123a24b47288c57126a34f446488071c962cb441786971d0a32e44948d3b1e2231046548f151e1a4394070810b1d42347c7b28cf7158a10d488a8aef183a396461b8d6b1f8e33ec08c81170d623ccc4af88151a9e30848ff923313ba32d478789251e5e3ca47308d2f0d4a157c2b28b9f05c22a0c570901d2222412c6468bf31af134be7508c1d186e3f0490786951a5e333c34990810caa193c16b903f17363cb47e950679c261a7c6d6810b1eca394463bccf7222a384c34f810b0d5e1a5459690e51a3e3a8434b80e118d2437c7ab869305c201743528d2f183a3b1460c81d31a8536b635786950d5a173c6d68fc10aca1a9463b81dd187a486c3494c778d5e384c34f869523322b7c63b8a830d5a36b42b285570aba419c2e789971fca390c4539209228a23244038e4b194e226c45788c5197224bc48e89291e2e394462b89351a763c4462089e519523c547868c99165a20bc34b9229184248cc65a89251e5e3c4c8ff905d1cc22fdc14b908d1e36276457791551c8e306490290369faf32f47374e478d2a389c90d869297ef423478d89d9234e283c35386b115de1abc86b81d303ba40dc8aa8bf7240a391a833c6af1ca20a445db8ce920ce3f5c83386af1c261a7c8ea82911afa495472c80df22ed35f670989971fca466472186af0d3e1a544539209228a232440386ad1b5a155c725855d194e226c45788c5197224bc6548c7719d2078c4178697245230849198cb512563c5c78a8f0d23aa357c1488d7d141e1a9c5db856513ca3f042e78adf1ca22bbc340891d18ae249449a8f191e5e3c447898c4123fe32648468f1b20ba39848008e591a2640ea800d0010bf227943528e0913ae27b45048efb1d163f9c60d8c2d183209c4161861121f23acc21e8e731f45417682e8f289f471a9434a8c2d06220c7460c8daf04e2059c63a82c316c63e8a833c0b923a945de3578d1322ed36b635786950d5a173c8cc8c790d620a448ea8ce91b5a331c8338c7b04063dfc5b58e591a2640ea833ce511c261a7c62b86af18ee1ac467481e30d2e34948ea85f9052235f45db86ad0b9e39ac83380b71fae33447bf8b6b1cb230bc06f8e7d2076048c238846f1b5639bc7c78b731686369419083cf0c422ed45fe8d609faf07d46f680e11ee2) (q (ReplayFast.packedGroup 6 0x2a0a8d1cd0718021a7c34c810b0d2a1ac48d18bd98d5a10d42e783e3067a31e28d1cc010d2a1ac42568d070d3e39ac67b8699020a042c356862f1d5a483c35391a31a26173c7cf8c7917962f627e9cd130d4e3cd479e8b9b07ee3f4a683cc011edd35066a08e609d933a6c0938d271ab21a628cacd13064e0c748e78e4f1b4946b68d68c1f0bfe180464c51ad8c0e182464cc323237a35dc6df4c879b763442812c51d0b7a45ca720c69b1c82409435a4cbf915e232a656ccad197d3cb67528f2c9d5f33f47578f68970339ac3768f66976334947c54f819e863e045d88b8121e53e9681d8fa49adb344c6b64dd58d3204248f78d1f21ca36f489580d91ba93a8e6c18ea318d2321a787cf0f193246b44ed4d41926a459a6feccf120e30b848975079a0f241c2758d01d1b7d487e90f8694a3f347e48694fdd98d23a5476c841aa4a730dc91d4eeba49e1a926c9cbc11b4a1a9a759c9e50d4a1a64600869f02162b7c7328aef191a1ac43578435132e041449a90831f86329434d900f1c86226c4038e4b184234844659217206a24bc69e891d125234ec7888c411a8a3c5478688a724663c4c8ff89dd1e1e360c3498e4f21d2402c63491a7234a359c4698b7323ba092c8b38fa31cc23aca5dad2190d32300434f86b1086a041434d810b0d5a360c3498fff18d215846a4851f1f2a31843538d671d16468c22a844f1a4d3696689920f1961466e6898d2aa1bb43748cd4b73a41e344c80c4dab98021a7a73ec0c1017a3d1a789cd4f1e26257c79790df1249370679e84269a1f224c4488d0f1b8132be2ea85c10b861a9488bc6ad037e445a837cc19225641ba8b4c5cf0d5a300434f8ca722d12d4634e829716a2350a604ceb918112dbe352810b037e35c41458b6f2385368e2ae8da2982f305c6574c2f8d2a3df45c14b6b8d2a3df42b0921d2242486433584531e1142b685687211f1942b68118105215a11b27d1cc61241e42cc3534eb3812e2d6a7f3c6951c9e383c7f39132a1f31a547ef855d1ead3f9e2ab9120977348641e98e4119e233fc27d8f8917723e12745c3e522b242ca800d0e91c9e406a784c44d091535d66ba869e997f32fc77f8f089e3329dc0f98a74a01734e480586b09caf44ac72b514385aa0f9286fcf0b21bd3c26784914298031a6460086ad0d1a384c34a4f1d851a377a8a1d1431e3945de35686350aa23e526becdf91bd203ec7c74bf7914e2fda7e9ce4119e22ff466f8baf1f0d2db65b18b6c9e5b34147c55095a12a188a62fd20f18bd36ee6dd86ae975337c435852398d5e46c491c8b9a972f1abc8d190af0d4e483c7af516b8d3a48648b54bcf8d3646f47374d039a062f3a5bec69d07c60fa45be8b9721e63e4a5abc6a703ae2d5a8e1c295238630725cbcb9717521ad267accf51cdd3e0e3038f830c412e6e2118427234e483c353503f8d3237a466980bd0d9a3aac3494d798d3235646fc8693017a3aaa80ecc770d253156204847b1f1535666fc91c19e823f62830d06123812cb65968d589a3334648e04bf797ee315278fcf1f2381449e8e08bf7224d34865fb8d2097a32f448e05075965a41d26c7cbf71b1d317662e91c0a2cb45948e04d2f85ee47026d1cda32381487690e91c0a35746ac8e0520da41a4702815d02b23813fce7f991c0962b2c548e04f6d97ee3db28ddcb2d2375410682091c0a26744cc8e04c8f991e4702695cb2d1a553d167a291c0a327464c8e04f77a3822fdc7bb514da29a4702658cb2d1961414682891c09a2b2cb468a4bd9965a2f6291bd1c117ee48da914d2292381311e5fb8c46a4672fdc9194ca397ee328a652cbf7194947d65fb91f4979f2cb45e74ef59dea47028e7cb2d239d34c65968d309c6738cc8e051bda37a4702881cb2d2205448689091c0a26b2cb489a4d1b9a364702791cf23238143de59690f6a1c72cb48715083a1064702829cb2d20a5416682c91c09fa32cb47e84f7b965a3dea7edcb2d1fb5408681091c09cc7398c8e050d397ee434a740cbf71d0135365fb8d4c9d832cb47604eab9d56470274ece9d23813b6676c91c09d4b3a948e04d85965a36126aecd5d238135fe5968d7e9aef35dc8e04d739ae647026a4cb2d1a9134b65968d2c99f70bcc8e0511585de4702684c58323813e765968f9c9a8f0d4c8e04d059a0a47027c5cb2d1f153a162be91c0a41f0bfc8e051878af647026d6c581238131de17b91c09d430e748e04fcf872e470286bc37d2381393e18a91c09d2f1c3c8e04f7d8742470271ec377238134a61cf91c09fff1c548e050e9862247026c1c31323812d061c091c0a1370d6c8e051b986a2470281dc36b2381401e1b791c096b30d548e04c0786ba47025edc35f238144f61ba91c0967b0db48e0521986c247025e3c3572381477e38c91c09b370dc48e04dbf965a36fa7b0cb2d1ec13d7e5968f5e9ebb2cb47ae4d5b9df644727efc6951c1e36ba6fccbf10d31374634a82e11ba1454659690e31ebe466434e5247a3821a9c2fa92469cd347042fa82ff1ce947a683c83e29997332c34f50df996e44dc7824e13a3823464709869921be47a435650dfa3822cb486f85650d4a173c2b08e13073e10fc26686991cd23f0435791af22a2186c3498da71bf21ac47ef8d2519c635627efd17d0d323f7c10b8c3d245e1a6c6f88df381b6334a6fcd1c11c26) (ReplayFast.packedGroup 6 0x10d434a91eb1a52265c89b90831f863294683869f0dda1a6c80791451192201c7258c211946348481a892f195224d469e8f151e1a1abc6538adf15de3df45418cf721be472479686991c5624744538c791252390c3588e651a7648cc76d81271a7232347888f051e26234c4ae8ac5188247fc6c78e8d21763c3c8468f2b1cc23c844ec922d18d635941588aba9e5b341c34a91eb1a521a7c37686af1efa344c86f8cf72392078474d8fff241e1a642fa8e2b1e5a34247c5911f2032107c23b8beca1bf1a548f58d290d3e341c37686af1ffe344c353920f0d3238ac86f855d0aae3a947c58d231a09437e34a8fff1a521a7c37686a71efa2474907869b194e2b7c74d89971d423f3c67b8f2d1a12437c19b83e322ca457c89783c11ed217bc88d8bd31f0d437e68986a7241e34247c58695141e2bbc34d8e4b100e383486f8f911e7a0f7479a8fd322f233c286fc935226e420c7e18ca50d36403c8a288c91842328c6909035125e34f44948d3b1e2231044538e4324663c4c8ff90df124a3cbc6548f151e1a3c3c5418d13088a11dc89d8f291cc237041e083dd1f2e18cc3178ce10d62399486d8d39191a3cc46eb8ac518d537069078dc107d13cb634a86ed241e344c34d86af1d363cb470690d124322f1c811901b1e7a0f748f250d18dda1a6417086a51a261a6c90790d10d263a6c7c58d251d0a3fe481183d307ba317c6cb8d23203634147a08c331ee244ac5a98d109a471a6c74d84471d5a3b3c8578d269e5b0c9c18e8f2ca3d7341c68991eb0d3e10e469151eb9a0e1a5468986ed1d361a6c34c84351c5647ac353920f232a433c1f48c691c9e43a41e98cb118be2f046cb90011e823dc28f5c4351a0e1bb434d86991a2604fc35791eb0bea46548d39112a3d7341c35786ed0d361a6409f8695239210d47158ca718f21ac4562812712ba2b7c5778e65191a34e4098812f1802265c89b90831f8632944538cab228a24744968ca9126a34f478a8f0d1192390c44d88071c96308469090352466437c4958d3b1e2231047878f1323fe423478d89251e5e3c145088edb11a63a3485d8f2b1cc2276484f8a091df63c8461f8a05215a17e46b282b1157631ac91691eb150627ec4fc868b1e6e06040c281831f2a1a944f29165195a31d47818c251c3d31b645390831f863294721889b100e1a547258c211a4248cc86f89251e5e42ec7309137195645144968ca91a7a3c5478688c9206a24ac69d8f1118823c3c78991ff241a31b435289e515062d6a683cd0718021a7c8d1869b020a1a628d1cc011cd633dc34a869f1a0e344c34c810b020a1ab435791a322fe0f0438d83bf0d2638ac8ca86a703c242b42fc8d5318c233ec88a84091e9e3e8c745915f16d63b4486b90071fce19ac5dc84ab064244846138fc1225a163435286b1032a07f410b4ed18d2a368c6248ed11fbe36bc87b8ea517c23c227a7cd0718021a7c7358cf7234645fc34c83c10e360efc689810b0d5a1abc7158105232a0eec6a98c610d4e1a4c856824b048e17e40f0808101121a54634805d00a631246de8d650d4a36ec0ab81951e9e2d5c8958b191b4644bc7ef8c2f1b5e43dc5ee922f1d0d2c6635281b3032a1a4c0ab8c7522963e6c68e8b19168e059c5898b37042e3074359868b165e2cc46148d611c7d354e34c810b0d5a344c76d90ad0bf204146a98c691b7e4274239847717da33fa76dd1a70d4d354e3538d130d2a1abc85685f9048e092c84e83f919fe41e46fe8c390d4a307463a8d5316663dc2856d1a50d4d46568bf86951a26483c8ca90cf18d2393c8748cb1178218d47f383dd2159468e600869f1a0e39ac67b869902161ab468991a3241a27943528aef020a24d448e90831f86329440386951c9630846518d21114e390c91990df124a3cbc4cb9137201e232481a89291a763c4c8ff9145125e32a478b8f151e1a3c446208f0f0d5e2b7c562843521ea173c76d83e90d6239941e583d3191a371c6368a8317f21a9c90790cf1c9e43a46c9913297f334e408586ad0b9e486c8418c212466229c0828935226e344c0f091a711a639a47f790bb186e39845ad8ce912b931b608586ad0d1631b28d1d1a31a0e300434f8e6b19ee1a6408586ad0d5e1a5468984350b9e486c92d83e90d261a941e98bf9249e2f6435891a31a26300434f8d071cd633dc34c810b0d5a10d42e783e907a60f2c6e3842719fe18a4357869524361a4c92d86a517f2493c86790e9196230cc04c8c691ee23d048d383e3005a0b740828d5f1b263d1c80080c9095644fc7e94f478d263d1c0ad91cd1831433e62491ce97b31ab42e78d130d022f6486791cea3472bbc6838c010d3e39ac67b8699020a24d448e90831f86329440386951c9630846518d21114e390c91990df124a3cbc4cb9137201e232481a89291a763c4c8ff9145125e32a478b8f151e1a3c446208f0f02161ab43578adf1a26483c63b86a71aca2b1421a85cf24b60fa435289e507960f4c6e391a719c646940ca88d31fde092c85d86291cc2468c6748d3912ba42cc62490f7209e2a0c5ad8c8d1cca0ad463c8fc1042d2d6e8468c2124663c147468f2b1e422764916909f187e28145088a091df62d6c8fc911ca09f165482750b3886a042c35685cf07d20f2c1e98dc724b61a941f1920f0d4e31846898c6917b242cc759902b041a))) (q (ReplayFast.packedGroup 6 0xc9c60c8e0d18fe3dc279dd1eb087a030c82f8ccb0d36329c3568d131db617d48c79089241e38ac79d8ea5227e3e2a79dc6ad087a461c76d85f5231e483c05e80c301822efc2ae8d091f163cec5e991a51ee2491c83e8da70d4a473470c4f3b9a121a4c21e86ad241a3cec66386a521ba45940168e7ca11317d49078e2b24361a4c82f91d119961a6c65386ad1a26014c89591a51a2e30cc6928f8b178e41f475286a50aba38646d3917519be38045e984db182236567f890549d471a647a08c691d4647ac05e8f709d473a8c34a4da59a26473c6de8eeaa39f483c8e7505f828a47aa8edd1db005a1a925bacd1d16ea417a820d23b21f939c63578e710d32332c8208c010d3e36943538c351b2a1a7490c8d132112199c92b90451d36468483a86932282036c8298c18a4af344c80e8d2524ae38f2829ce710d32332c6ca869d1a264864600869f1b4a1a9c76f8cf720a631a475891031bd2091c12580d9183a06d48735053a0a61a646658e711b2a1a74844826d1b4a1a9c0da8ee703c2417434a50538d32332c8208c010d3e39c421a8d950d3a3b7c67b90750d2642243338cd31e82414c68f917f1cea02847548da50d4e35a486b8247036a40b2829c69d1a2648642fc8d6920a542266ca869d0d32332c6008c350d62422467b90750d262ef48958cd31caa1a646658d950d3a39c460086b1211233dc83a86931b4a45043534bbd8d32332c8208c010d3e1ac40958e7104ca365434e92191b4a1a9c5de8d251ad2495c66d824b1c7a06d40fa80d9051637d486c4bbd8d32332c7e686991996365434e8e7118021a7c358908919ee04ac83a86930d2a2f045de8d1321ee47bc0508ecb2432407406c843504ca30d46f386a51cba336c60e4d699a4a345a881cbbd1782440c68b4ed59daa35a26cac6991996300434f8ddd20ce1a4c75f869522fe10f48c18d949bbf091c14a8dde9ce3300434f8e710d3a3a5c83386929d2f1a646008e710d3a3afc21e91870d2943f621e90fd1d2e10828c3c3bf22d236527aecf9d1d2e3d72738ce710d5d407634c8cd31bd231a4366901d1f1539c66d286a70d5a39c4358918703c21a64665904118022a0c333891d11a644dc62d892d24322b7c4cb8d45142247dc7e18ca5178a2ef4805869520ba2f745ef8aef234a27ec2fc8247049640dc68790b91136232474189291e2e3c54786923d126e34ec7888c411e1e38f406b895d1a9e47fc79890df245538f6689869919a637a48bf8eb119ee38f48ec523da47a1ac282ec6670d32332c689921918021a7c5de8bc120ba43dc7b08d85206a442c8f791151f123d04823904522fe162c5cc8d5d07e20fbc1fc8cef1da60f8a82ec6991996300434f8cf723423ffc82e916b208a3e2c6fc8cd318ee1b343494d858cce1a646658d132432300434f8da50d4e2ef45e090f71b0a3d8481a910b23de1a4c63091151e82411c822917f1aba0fc41f783f9095e33bc1f18de71da61a9427e819523cd461e34c8ccb18021a7c3338d1324322ef45e08bc5230e33cc3418f890d2a3df42b091351a2a35242cc8693206a442c88a8cfb175e3b2c7a09047208a35741f784af248148f6256923c9ce31a64600869f1ce240c467b907520ce1a4a818c69f19964172738c6af0d324104600869f0256464467b90750d26341c21e8e7107f20fc468992190d5a3694353903122fe3ac4050809719de078434a8f1d07d2379c60e8fcb0d4a30e4139910119fe3d242f98e749e931a4c6d286a70d4a055c0f0917f0d32332c600869f232204ac61a8c611e9240ac10681b920d6036c5914f1d848e3c7283ad21920ea1a52758cc690d9a3ac2818c6991802464467b8d1324321ab46d286a7178a2ef461a8bc1206231a468a91031b7e31dc349805300ba41ac6de86a49ce336943538e711b763592738c6991996344c90c8fa71bf21a64665904118021a7c0958d07087a4864689904722fe109463b86930d9a334a665c105020e332a820cda5234e1a9a83acd1320e935a690c8d131f1540d66c190670d2536966d29035024a300434f5035a06a300434f50358d3a344c34e8da502561ac433386ed1d3648645e08bc51a0a1a64822920f1f1631a46694da58d2a1a648a2869d180236948425145a43245126d2c69918021a7c0828cf717822f145de8da50d3a035c9078d05206a1ab483390e5221645fc7ae8d69208239c435250358d5e1a6481a8bc1178a2ef467b8da50d3a035c9078d0518ae3d748208d9f05221ac4340869918021a7c08285cf234a37748338dcd22fe13fc7194c578d321a7406b8c010d3e04148854ff398021a7c0828fcc9caf1a64600869f020a395a81ad03518021a7a81ad03524322ef45e09041241e2f1468285f520fa1a9434e8ff30d5a1a548338c57086a42026f7cf651bde33dc7964ff39ce2042434e81251bde1a5434e906718ae4206349917f210139c60df81090bea1a74092920f1ce208cc82e843519ee1a547968d9b0d32419c62b915101ae3fcc8bf8fb7217e1082796cfdd1ebd437e45388aea06b300434c920f17822f14682869f020a1a548a2869d01ae421467b910b1eb945169078bc1178a34145de8da51a263ffc7c5506b832a48ba7e2cfc51a3d3ec668983f91f6134a667b8d291ecd3ec674d848b1f62199483551eba3d61ab48a28c010d3d45160858698a3d7) (q (ReplayFast.packedGroup 6 0x3f6634c8c010d3e329c7ec90e4a3d310d48f44d1b8d32346c0df86a50d2a300434f8ca7235e10d478f8f23233a40fc92d8e951642335a78fcd1b191210d4600869f194e06fc35286951f8233dc92d910f1ead2e7e62980db207d331e68d81bf0d4a09fc663869d180235d47dc843d19ee3c9a663c6991802331c34d8d1b04fe06fc3529191086a33dc793cf270d29331e68c8c010d3e344c68d81bf0d4a173413f8695235e331c67b91a11f7210d4838925b202e2e7c6448f1f07a611341e08c151b8d331e68d81bf0d4a09fc21a911e9a371ab47e085cf18021a7c68d8cc719fa33ac6d4869d024e0a4466881ff19d136a634c8c011b521a6c8b791909b53247489b86ad1a32234c62d892d21063f0c6528fc10d32300434f85cf1a3636a43458a8315be2bbc67e8e65191a331c4cb8d45086a2b1469c8e431fe2403c44d8b7311921a9c74181e112523c5c78a8f0d23da45fc1df83c107761a4c6e38dd718c231ac34a88071c9630846908f6d1e223104787920d0d4a06cc0dc81571bca25746a791ff20023abc826812b1a8140063798a83123a34e4800910517ed37963498c010d3e049c1488de51a0e39ec87780531d222cd47cc8c850056458a906cd1b241a1ab260acc15239640ec8038c4ca3db1ab468c84351f82346c7f88d130b9e47b47f785ed20a947b63568d19086a3f0468d869918021a7c7f88b730d4e07844698d1315be2bbc2e78cfd1cca32346d4868b198e265c48e8ac51a7230dc8f6924b0d4a1bcc8be916f1aca359c1098e1312ba0acc49a8c6d1ec9492e34a82e12496448268dcd1b0d4a1ab4600869f22fa384c34d84350b9e3f046fb8b150d2a1a4c34082e124b641c4890917f07820f4c229844d23ba1a740938291176e389c5a18c18a3bb46bc6898d1923ba338c8c64d1ba2de1ab434c8c0122fa384c49a869b235e265c21a85cf1f8206cc0dc8d1b0d2a201c8648c1918f23d9c8c38693220a44ac72f8d131a32328c4f2817102e6405c1fc92429cbf1a64600869f0d3a049c14891d519d2389c0708ebd1cbe07fc0508b7724aa3072651c91d1f8632948078c21194634844659217125a351469e8f151e1a390c91988a71e1632e44948d3b1e2231047878f1323fe423478d8e81196e24947978adf15de39946468c2d235e1ab421a913723d6346446990bb1a9a398461f909f140a28246608cad21a625746b38e270d4e45fc7344cad9a261ab468c84351942173c5628cad18d63ba46eb868b209e45dc7be8ea30c52306c5da90f69ecf30048d784350b9e3c8c7dc8f671fea1a7481f8d7917da34645908b2923ba2dcc7558e9518c21a9c3499101238d45be356869918021a7c8be8e13126a1a6c5778997123a10d42e78adf158a34e47e08cf7041a081c8b78695100e2a0c67486931c9631e434e895d1cca417c89b8d19191a234c88f86a5036606e48959099224e34dc63580a12085384e34c8c01235e10d48c88c53199633dc1068207041635b481f80db2002447c3525001837248ba875c1d321d5447e34a8de7221e36f269acd350d3d3a8e21e85c50be6186a76fcecf1dbd47b663b85f323d943fe21a90fe9b8f344c67f8dc7083d36ae5cd86a69a3334646d5868d0d021a7c35786b11a0e47ac74d812b1ece33dc75186a703c2447a751c6950d36344c8a2920f219e3a8c8004d198d3236ac34a8d191c26341c8f58d291d36340c629869b231e2f0c5dd8bc118923a8c80d518f8d2a36ac8f58d291736469c3534b9ba28a2e6a681c6950d62340c8c78d89228a44443534d898d2a36ac8f58d291736469c353518f8aae18b42e786609737344c89991ce9a071a5468c8dab1a0e47ac6948d13234e3b643538b97241e473c68185571e9536ae6d586af1736463c21e86990d2a3ffc6c486a51bce106484d91d10d61426e3408ed69b13030c2e7921b0d2636242fa920f17363f3c7ff8699231e10f4689909b1c0e393428b91d10d623b5c3078edd084e0fdc769509b97363ffc34c918f0d0247443584b9b8b9e10f468986af173634940f08ce31ec21a9c8dc909b0bea311434091731dae145c290842708f611f423b8b7c988b31143578b9b1a26338c6928f61243246c463486991b66463c05e86b11f8a464434d869521ea44ca5cdc0c31a2d31168d7843d1a26311420b84111735311634a8c450d62173c34c8db3231e02f4061843d1a261abc8d2913f23a2464435391fb23363d84727869b228a46546e08f4108e6406a622c5cf24361a4c8d780c3087a344c3408ed722e648046228de71766183c5c582d30d4a35dc6d28f61227e1aba6d2d20f1b121aba843cd25235e338c6f78694a31f463c8438daaa31f31a43578cf70186344c8d88d16a10f417c05e8d36a3a310f434a91870d26474460090871eca3a6c8c78695087a461c3498da501861a548e8843d230e1a4c6008f651d36421c7dc8d590d36173c05e8d131efa3b6c0298df11ff243947a091af17da3b241e08f751dd63a948e98d6a9d9343148554eeb89b6135c7754d599a2635648628ec917da42ac3148ea49ff31a548c386930b9e344c90686a51b123fe470a8e19241e17d46928da722ea3e2c66f8e0118223a9426d8bc91b29463e5e18bbb1782356480d4edb817a34dc8e8cca723d6332c356843d0182030c05e869b23a23b6c6c885f5231e422479d8c330aae) (ReplayFast.packedGroup 6 0x48c625692309e2f30044cb51f598021a7a926ce71249a1a52648cc9123e931061598216a2e345c43574f119e223102655ccab241624b469e8f17126e24a47218e83113632fa5b1cb63166a3ef2879c69f087a0f7c7b78e9b1f1d408634e8d131a4e3e4c8dc902121e60fb45bd8f9098133024678501d9a263d0423b901ca3bf477c7d44f9d9f3a35fc69286a7049e345a653cca70d2932263408b9c994f1abc600869f194e3224694843d1e461ac48d7868119aa358c34e8d131a32426c34e869918021a7c8d08fef1cea3ad481d8c8721da495a6b1cc010d3e329c6448d29087a358c8428de70d49421679186b10d5e1a64600869f235e1a046538c891a5210f42e7862322e6369c6b18cf7210a3b7c8d08f7d037e388c8868ce51dba407c7a08fd9230e1a4a76ec60f0c1a1a6c340843d1d423f3c19c83370646198476e86b521fa2e8c5c48bfd1f0d358e79186b1235e426a791cf2318021a7c8d78ca7191233dc6b1869d1a3234a487e83f91b3d3c8e600869f235e329c6448cf71ac61a7468c8f231a5210f47b291a122fe37e46cf8bef17e63ec483090aa9b3f1abc34c8c010d3e329c6448cf71ac61a7468c91910d363c8c694843d23423df48d79017207e1a947a08e2317da2dcc35350e398021a7c69281dd03a63d748718c190d3a01a4148812701c2367a6c6c5211e71322664486af0d32300434f91af194e10d42e78d8d1b2e344c68c91b11d5632843498fd91ae21a6c06c8dd51cd239d43538c6119ba1a049008d7b204e30dc88f86a52202055c5ba4cdd886a365c68c8c891b1a1abc34c8c010d3e46bc6898eab0d2635c434d8dd51cd21a9c7ec80db194e1ac4095826519ba447c7498f1f16f13756357869918021a7c8d78ca722fe426c74a86b11be204ac1328e9316f30a2c5bc8dd49ae31abc6cb8d19086a1a64600869f235e344c75586931fb2328464491b11b1a173c6538d710782426c74a911f18921ac459086a5239e1a9c0ab81951c8a158434590331e9646b47264d719ae21a643578d971a3210d4600869f235e344c75586931fb23d0464491b11b1a329c7348e750d4e450468f86b11dc6361c32a868b1c9245f480a911f0d4a40ac0ca8b27245d361e2e784351c9a2ecc7664ee38d5e1a648d78c891b2e344c8d88d19086a3aac3498fd91e8235c468f842307de39d467d91151cd21a9c64c8ee31b0e193c7a54ee389563b8a6c3c6b119f63d046898c010d3e2f3c23680db204233746c34d1f9a2610d468c842307de39d467d9201095a18343178c871932349c810846c9ae31abc6cb8d19086a46bc6898eab0d263f6464491b1023235c26cbc5cf086a322434c8c010d3e46bc653869d1b2e347c6ee90e51bf22c8434d8bab1f7e1a0476b91730c1a183c3178fc71d36043c7378fad179e0c846b88d651a4a1a9c7ae91510a42423c2104fc78d3a1abc34c8c010d3e329c6cb8ddd1bf2439468f8b21175646bc644843501be3efc7e385cf22e6369c34d862f0c1e18343408cd51dae36347b7911f18921a947708f75063a0c848de90c71ae2345c6dd8295018643f46768ed307da2e0c6d18fed1d0d33b66768b87170a30dc7ae8c1d1a0a3b1411886a72256452c7ad4f758d5e1a64644869d18021a7c6538d971bba37e48728d1f16422eac8d784351f7e1a0476b85cf22e61a6c3178ee1223e1a946d385fd1b1a36bc7a58f8d05ae31d4329856119e21a4c7ba821702be431c7ac8d1c9dc3300434f8ca71ede183434d91af1a4a07846718f5d22a21a9c87e8521170e3b847eb8dae9dc30c8c1908ee09f8f18443578c010d3e329c14881271f72431c6748bb70406306413182c29f7f1abc600869f0d620a440938fbf1ae12eae21a86af18021a7c8d792010d6233a40938fbe9b2f1a742e784350d5e1a64600869f235e329c8bf8d97175648043588ce91f8e049c6ba8ef91bc22d848204bab8b9e10d48bf83e30b9e1a6421a8d9722fe32246c686af18021a7c8d78ca705c20b5c16e82d30d4a1a4c8808fd920ce025c05086cd22b23d04070869b17563dbc87e8eb916de3d2c8ce90910ca63b347ba8da702be34746c08b6704fa470c90984b51dc235c25b7c6af0d32300434f82d70d26419c34d8fd901c20b8435282d305ba32241908ee1187a2dbc3588ded22d92dbe357869918021a7c35285cf086a46bc65391731b4e35c45b7823123853b866928fbf211e3d725d5c4350b9e0b5c34991590d362eac7a082dd1b2e45fc74d8127021e3b3c3588e6f0c1a0cec19091bd1dc210845c38d711a4a3d72644c6af0d32300434f91af194e31a476c91ef221645fc7a084350b9e379c1f483e319120ccc8ce8e4d180a3aa474d90950d3a40d47d550958d4a45fc6898e691cea3fbc75a902a9d531abc34c8c010d3e46bc21a8c69194e3b648f7910b22fe379c2e783e319120ccc8ce8e4d1d9a2ecc1f48bab067a1a947a08d830d2602847548f651ede3c7c87e869d212a40d434d909108aa19845fe90c71dda1ac425a8cbd229a2e247ee8b411f0e07848a0914b1bbe41fc8374eed9dda33a433882031f654246737901f19d61ac41489090a33b1a647a086af18021a7c653864b0d021ac48ce8e6f025639fc78f869ca33b1a0435886990d5e300434f8ca71d363c7c34e80e11f7e33a278fc6a522fe300434f91af1a2639a473a90872055)))) (q (q (ReplayFast.packedGroup 6 0x3c5e78b9126a0cf419c8fa4c539802314a7bbcf171eed48de78b9236988f3c5c623519198024642730cf171cc141368269036a34346848fa4e9b9d3647d2646d04d19193c8678b8f209c5738ac8fa4fb998023ee288dc12723e93af606791f4a43705148fa4e29827a47d25dfc12b23e93dbe6008f6e9ecb30047b251fd83ba47f269accc90d02234c34c8d35177e356c3588e29040633a2714d1f50d321ac4714921b0522049c66892551d7a3dfa714cd2519d13af634a8d830d2631a467481e103a608242fa8699176e331c34a8ebf0d36483c7188ebd16e2307461b8b5d0142389c60c8b4b198a15947a28e2920e238dc190911aa4371ac41488ebf0d3631245db8d051eba486c828d1f5024e07d48288deca43747d434a921b0d2643fc6de86a50d62331c1488127197e334492a8f7f19d238c410490e316e22d2c6628b5d194e494462c8238977f413478b895f1d7e24d448e88a70d36390c90488070d2a392c64e889b115e232c8f989291a7648946ad8bbf17862f1461690e9237e48a47f38dbd1f82158461082d70d4a27945778a8324663c2c65a89251e5e3ca473091570d6239941488bb7191a37b465f8a0f158a344469c8bbf178648a464e891d0d36390c49a88a71a4a438c7ae90771726313c7798e80a2af1a046644d359802332469a86810d612e4634a869b1fce2fa47cb8b9122ae323c8dd4be9a41e3cf41ef83dd0835356e6008cc919ee34d434086b0989f3c5c4eb89ed13a627a45028d451936313c4538cab1d1a48fc795908d22ba3c845048f031ab5332660091f51d7e1a6c90785cf0d2a33246038be919ee3df46948fff1ce634d474d8ecf1f2a3f042ae8b7b22123cf434c8e9923322ec41074be9a3ea300475f869b0b9e1a546038cc917d22e5c6758ecf0c5e31ec7354b979d7e1a6c34a8c07241e3e542ae8699233245445cb8d7f23263b048dd8bd7227e2d643588cf50bf2361c65e4c078aae18d47ca4be9a3ea332475f869b0b9e1a5434c919921d2483c8998d051a5a3d845f38beb17d2301c6a38ebb21761ac4701862f1d6a376419e912f07a23cf48d38e010a4246d285dccc91a320a447da80b91c6133266008ebf0d36332473590bb19d618bc63dc6b1052231ea85dcc0123ea413478b8ebf0d36173c6db86951992341c7ca8e6b0aca1a9485d8d67141e24d448e88a71c86201c725895f11a62f2c2ab92291a7215845418e310bf233a4101829115de36344f28081011210d490d8ac51c9a19c47328f7f1922323285dcc011b1a3afc34d86b1096a12cc85d85cf0d2a33246db8f951796155c7398c1b1ef644bc79e8c011d7e1a6c2e78695199236dc7ca8bcb0aae39cc85d8d8d0d6212cc25a8c1b1ef644bc2298daf205e2fac75f869b241e2f9c6cd8e03213a304c8f44f7b978a1ac434a8ebf0d36483c16e82d3067a3d747bd8bd517d63ce47014c1b8d621a5434d8c1b2266383c7f38f5d05ba0b4c7318b95224a3cf46c350bb98023c5c8268ebf126a2474453869b1c8648242e788070d2a392c64e889b115e232c8f989291a763324683895f244a234c6db8f951796155c9148c2124663c2c65a89251e5e42ec73089d90d321594352856115063f046a2920b125a34f46868f111e1e423478d8e731a4a3a146828d431fce2bbc6748c2d05ae1a4c61e91551832481481b4d8d9802173c4698cc91cd639cc683895f23ea413478b8ebf0d361a547ca8b7b1e7a36dc2b289e50d4a2f2c2ab92290ac22a0c04080891c96201c48e8e43126a229c21a921b15de2f941488d391ace33a450782031a4a2e347bf8e65191a2b147268c9184ba097c6484b8d8d363e545bd8f3d07a236dc5e58557241e40bc5c68c1b17ce2fac5f48d47180e19fc6c68e00a05f10d42ab920f1ec23d7419e913320f240bc7e8866309e2101c7c24be5a4361a4c21a8db70d323e542b286a51796155c2b08fc122122f948088f5c999347d475f85cf0d2a3a6c0938ecf0d623e546db8fc10ac2155c2b28bcb0d4a442434c843524361a4c8088be51eba0cfc8178cc897cb1ac419e9133205e2f92808c6b11a4a44fc8578c3d2022480c6804b7b96f644ba87fc68b21fd43b68b483e29d7f30048fa86991d7e10f434a918720ce1a4a7e8c5cf07c536d668d8db4a1f343e460c4bd597aa3f4460d5109a2121ac275ac62f1f293eee3178f94a2132e348844cc9a35e393279fcf231dcd426660c85d521321a4c16d8f3f18d22c847ab86951bd234a48bf8cc89e7f1a646698d3701ca3cfa84cc699225642647de8c1c994f329c7dd4db7994e36da7cacca71f293da66538f689ac709ac3564cd584c21ab2791c2630d593ea60da86ac994b08cc3564f0d84621ab271cce3923e943e60dd86aca05740ac352503f887a40fa871cce321c541be83786989fcf3f9c87c4c559a2631526c8cd910d5d2f5e5eb8f5699b3079c66c4e67a09a399a78acf171e2a3c32686cf171a1a3c3264dcf1719363c3264ecc9d19493f0e7e18ca49e233c5c788523f9e2e48fa86acf1721a9489678b922498eb31d434a514387a2450a5bdc33b1f2d48c69188c1ea0b7329c82d4fbd814234da59ac09701b203da6c5c6a703c2362a826cadf194e2b826e4cd2503c2337a64fc681193e372278ccf1920993dce07080531ee537c66f68df101c203da65fc1e1032a085a828c0e120a1) (q (ReplayFast.packedGroup 6 0x360e6c1869b1996403472c8faf19061a946678ead9ac64332667cd191ac13ebe6c1869b1996460c2fc843522e5360e12786a71b06147c7d74d839ac212b412786a71b063ebc6d38c830a2e1a9468c824f0d4e09246b08e391c5a43345b28ceb1cb2333c04a900d17e23ab47378f8f064e0c8c19083cf1a0a3bd48a88cf71a523d941088ebd16553ebe6b084ad1b06344c7d74d8398d23b646c18e391c56332c34986810c5e02647ca901f1ee13ebe7d782e105ae1a94349809920b630042e78fba980317e471c8e2d1801416e7d782d70d2602642fc8fc120b638e4600d18316ca3b9c5f88de922e6396467580d918013ebe2fc8faf20b638e48c1843522e5416e6b084ad049e1a9c2fc85cf0d02416c317855d0aae45cc7038e5b1d4a10c4221860d0c0a17f47ce8cf71f9e2e047568e41214a34145fe8f789f5f3ebc8cb8e391c563eee3408fbaa32f460c8cb91729ac31a7475f86a70df2358434c8e3924b645fc1df8e951bd21a4c02e80df23c62d946a18fa920dd496e34e8ebf0d4e10d46b086991c72496c87686a505ae1a4c5bb91e31c5a2d926b0c6990d3a173c6b086b10d0224744af85f91d7e10d48c3909b1d9a1a9c3498de721da369c127824b20ce1a9463a88d30d3624d40ab8e4b0c5e3ad48a18fc10aba2a0c66c8c6f1a3a201c577915516ce41348948f169ac31a7475f8d670d4d34be6978d8322a140f681e8d609d7f483c75f869b1ab61a942fa84350a3a174490391730d62464c6b68d671a4a38dc66f8c1109a237f434a4d5b8bea356c34c8e39219a247475f869b1c8624d44538fb90d6230ec21a911723063c34652917307c644a4272851f150645ec3498b7723fa30748b8824911a639a44af8aef218e41348378b3b169a412c3f88807246d2dde06f80971bd130ee75f869b1ab61a6471c869522fe37a406f8df9221e0f0438d8fb90d624334675911723063c346529173183a145c61d829522e22ddc8af8c651a223a6c8d084ad197a34947ae8bdb1f693ee66ad86991c7243347dc8f2319ee464c6b690e32326344c34c91991ab635b48ea8e391ca2433466a8f23223631a48878d3719a643f45b080e124762d440ee8c18a327356c34c8e391f7233dc728843d241e464c634910f2125356e34c8d5b087a41c472385cf07d1391e6ad843d20e2391c57788d31d7e1a6c913895f0d2a461c3498de70d4a47f487691db1c96201c48e8e43126a483c4538f3d079643f464f86b11cca331c69c8e3119d2359c6468d25186e43bc56290ff15062ce2877cebf0d3645a46ad843d0d2a461c34990711bce1a948fe92271c8e3cf487e8c9f0d620a446638ce9241e43b48ed8e311ace349461b90ef07a641447ca8f6915de39946468d39126a24744538e432412392c4038c9d113622bc46591f3125234ec4698cab1e22257c5fe8dc90b2e2a0c5629246a1df1ac488d8ceb21de39ec8d9820116da48ea923cc9d113622bc7b48f9517fa18a492391ab0c2e308455e923318d63c2c65a8d45124a418c7304b399672375c91b8c6a986f30dc5ae8c1719e14146358911b0aba0cf419f8f5d20a2416492a8fb524a63bba64fcd5b20e23afc34d8f3d22d210f434a90ed0c5e327c6748d671a4a480434086711f2a0cfc5c64c9f9d7e1a6c34a8d5b20e2391c79e90fd087a489c4af91870d26379c35291fd100e1a6c8b4862f22862a0c1e58f3d15de234c6f390ed1c9624747218935241e229c64f9201209a1a0482d851718123e54314833f1eee2f9445d83ff1979391e6ad843d1d7e1a6c83890ed0d2a483c06185cf1c8e38c4358862f0d023e5489f833d067e3d7a913c43d21da483c6898d190836489c5b98be9227135166a28c9b1e1e482464e889b115e232c8f989291a76489484f89e50d4a48dc704915ca0b7173c340905aa0e3173c2fa90710d4a45fc6ad843d0d2a461c3498e27176e3dcc1e083bb2136356c714843d0d62385c1488ded1b4e3dfc6b08620a28715843418f949c2f431c60c8d5b24361ac487f8e16a0e30f0434a8d5b087a3afc34d920f0aca175c83882e1228637f479e83cf17a2448418e83211a0a376c71b8d6721361ac26edc69509e2376c7508fe6976f356c21e8695230e1a4c75f869b23fa1a942eb9071176e3cf484d86b09ee7356c21e8695230e1a4c7b9805d1d293dce2fa909b0d62331c148911b21fe0f041dd85cf22fe356c21e8695230e1a4c7b98df119a249547bf8d610c42481c6d38efd03a630645a58cc51bd238c406f8b71220d2f9e6468e649ab71a6434a8d5b1d7e1a6c5f38fe705c21a9416b86931a6a02648fe8cc918d244cc6198f7101c2431c60c4cc9a41e3afc34d8cc91ab634d45f38c5d0d2a3f9c17086a505ae1a4c8fe8e4722a231248dd8d311afe34245f18b951cde3a6c5f586810d61317634a86490c6a31748998d0922a12f9e69a8e471ab633249078be71a5a3b3c39a86b117d734d468c82911f6a02e47184be7a41e356c6968e851ec22f9c5f58f9f1a6a34645c886b105223ed405c8e3097231a046644f9f9d36446c7cf501f9e820cd480f4d359ab63afc69a8d131a0e3a6c7678b91228a1a5269ac5cf1a69300660090f2a10f300484391f4970347d46008b80973f30045cf4def980237bc8fa505fa0be47d2728cc011ca146568ca91f4995f32bc8fa4ecf9d9e47d288bd11723e9) (ReplayFast.packedGroup 6 0x321e86786a70df2321c6c18d611a2617e486786a7086a3aac8078e3919e234dc6f48e751d4e092c123903b1c5248646e886a51aca38e4866869302ae01740298feb1c5a2d9465f8c1d243a2ccc8ed8f9a9c53344c69381191ac940ee67b903b1c523d92678d00f1c72368421a8d6122fe37e46758cf1079e12a47c74cf19b06433c3538435201e38e48878ceb078236846b08d130bf232846788bf307f231948de8dc699d733ac8668f6b1dce1a942ea8fc105c245928ded17f1bf210d48de91f10bfe2ebc8b48620a37b46f45e791a1230131966dd8d6499e3360c8078e3922fe37e488783c11b42358468985f9086a328483d8ce119e231947c88f8d1f0646f27c8cceb0c763b9c68d86b098cb0f04678917f1bf210d4689909d1b7e31947c88ceb06460c848668ee70d4a3f047a28ba69b7f46842398dbea01f360c4698d61226e316c8418fc3201e2324741892f1952368449a8d3d1e2a390c44d8e4b100e308469088c5244624ac69d8f111e1e344c2fc90cf0d4e10d4755869319421be450885cf193245fc1e0909b123a375c3588e65124a3cbc86a8d670c46361c6038c1f181e42746e383f90c663e5c7ca83350aba0ce46664c0f9a2610248de8f97181e33a48704f978782338467886331f1a1c847cb4c1f8c12180460f4c078b9e301c21a91b91d4a15747ca86331b8e307c300914c9acf247456286f90d162a0c5778d671a3634e4646916719b231ac7308f3113f2060c1078efd20be014c69b4c999b06358468985f9219e1a9c21a8eab0d261be47538e75084644541f78c99178e401c90c91b9189a36f476991db2056361a5e3cbc71ac2360c68990cf0d4e10d42fc842307f239d467d8ea70b9e3684755869304961be468f8dcd18d23a2c80b907923b60cf41998fa32056025c3118d871f2a113c22a9091204137362fc8d611b06433c35386f9086a344c7538c991cea173c75586931b9a36f47a086a524ae440482f902b07d247242278f949933344c21a842307f20fbc73a8eab0d261a9c67b8fcf239245346c3901720f2476c8154dcd9b06358468990cf0d4e10d42fc842307de39d467d8ea70b9e3aac34986f91b7a1a94880902b1b0e373464c8daea0571a4c35386a502ae1a0434586b11a3606548fe902b1d223bf26e6cd831ac2344c2fc90cf0d4e10d475586930b9e36f4352910102ae108c5e38d1f1a0e0fbc73a8cfb222a3a9c12586f91b9a361c6d38c991da63d2c2558fc12392349c5ba921b16ed347e6dd8d64978f35846c190cf0d4e2f1c7148dbb1ac92f1e6c18d611a26433c35384350bf2108c1f78e750df2401c81d921923722f1c23b847d1b7a347c7fb914d0d4a1ac46c3868b1aca065468d8c409c5338a474d8d1324ae3d040888d269c5338a48f54da19b06358468985f9219e1a9c21a8eab0d26328437c8ccb1b4239d421183f920f62fc48ac86cd08ae334c918900721f64112918d0cf0d4e332c6b08d831a2636842fc84351d561a4c5f886cd19a603ec7b28cf7012e478c21183f9202e1a9475680db194241ec8ac845f08a2419c37c8d1f1e961ac47e08cd924612fc686786a71b06358468985f9086a32846d0842307f241ec755869320ce332c73886f923de2fc46f48d3701b603ec06c805d1eca478c67b8c391ba233fc3528ead1a3e1ac491891bf1e9618a42308f68a4633f042b081951df936866658e711b06358468985f9219e1a9c21a8eab0d26328437c917f0782443c74a8bf11bd2419c029805d01f6036407e8f6523c633dc61c8dd11b42371c60f92310d4a1ac47568fe705a6462c22d84a909563d2c6b98fc10ac217fc91a8efca317462c6b250cf9ac2360c68985f9241e42741fc83f1086a39a483d8eab16e645fc1e0869307a6433c6238a0f0df206340c48dad202a38e482f8c891d162ea410950158bf2360c6b08d13086a3aac734917f219e311c5078b731872478c0c5818d07a6483c7ee8de91e0e2ccc7e08d1b1f361ac480a84ad0c7635f47b250cfa28a483c6898ccb1fba37a407d80fd1eca33dc8678dd12185311e6c18d61086a2dcc1e98d130bf2483c84e83f907e241ec1f783f7188e1ac425691730c763e5c290851706423902623c5f91b06358468984351d561a4c6d68a83241e42741f88e690782375c48e8b7307f241ec4698d391a36311c7838e3915de32245f34f0787a645fc5f88de91e0e3b9c8ca91a117d93c1e6758f071bd60c9c8d08b9a988f2b146238c6a9b5b483c7be8dad21fe38e45964c479d7e257489b90831f8624d4725880718420f044538c469b0735846c18d191c7142866238c6a9b07358468c8d830d62428435290cd19aa396404a8d3f1e463b646f48d371642357c629869b049e1a9c8958c190d2630c416b8d2f1d0a3f7a69fd0cd1e4633dc7be8f65056e38b410a8de91a6e34fc0ee8e1aa143314c34d8d830d62093c35382490ba20b8428e90a11cb202545f88de91a6e2c847ab8cf71efa46847ea8fa1167e3ea47168c1922423d0c61a84cf1c1d3e867b28ee71f423cfc69f82b72132077410a4fd59f820ce47ea4f57849e1a9c6c186b118a61a6c2e8851d2142396404a8ed905c234dc7ab8fc11e7e357c89586931ba23a146974f579db23d5a850c2e116ca33547e090cd21423d0c34984cf01323f0469b91211c1e30d47d4912a98a7360c35880c318a5))) (q (ReplayFast.packedGroup 6 0x33866898435083642741fc8ce10782328434c8fdd1b7e33545f683f91a2637bc62a8bbf201138e668c8fda9a4b349468b4fdb9fb638e434c4e9d99c63a727edd1af1fb633dc80786991b2237ec694843d1efa3bdc8c18fa9183232ec69b869322fe0b5c1f14c1998322c8405e8de89f533ea479f8ee70d622d2468591729def3f6c694900f234a37ec34c86a7087a33dc77b8b731a261a4c8898fcd1d293f6e8078fdb1a4a345a7edc6991a263f6c3498d2b1a361ac480791ef203a345c8d28dfb1b22338c8d886a71ec2393c5cd914508e630cc6f990389a37344c8078d1b16ca3cfc34c90eb1e0e3f6c349912b1a6e3ef404b8c1d051a3d8a783cd251a2d3f368958fcd1f523c1c34d4e75886a46bc73a4cbb813232ea6f9d12b1be630628f7d1ef22fe344c21a8f6f017a109487e86990846478463b86930d9a334c7a08fa7200e3a6c7b28cf7247147be74d8f6519ee344c80791ef2362345a87ed00f21fa37a408c8f62a1fb1a646898f6f086a403c8bf80bd084a31dc34986cd19a604647b14e9ba01e3a6c08a8f629d373a6c6898f6f086a403c87e915322fe02f4211842523c23e928a9ce9b22a543f674d8d13201e454c34c8d131ede403c8bf80bd21fa3e4c8f08fdb23be47043494f6fa01e3dbc6948e9b1a261a646c18d611f263f6c34986cd19a643147a091de9ac31a64689900f0222045466982ad0d9a34947ed86929b07344c7b78e9b201e454a7c9cd251a2d477e8ef8f92a01f1a6421a900f0d36332c49b8d8311a6358489b8c5b1952344c8418fc30bf23aac6508693219e3a6c8d08d071b7e483c3538d87048e092c86f8d0f118a42e491188c91d0624bc4958d3d1a763c547888f0f163643f48bf83c1221e3a546f4906700ba03644ae91e3244a358c7568b651ed61a947e08b6905c2355c7aa8e2f209a370c7494b1b9b06234c6b0913718b6420c7e1900f0d3617e466590cf1b7e483c35382470496343c85c88c91d0624bc65489371a7a3c546898eab1b0e437c4629223125634ec7888f0f158a284474d8f651a0e2c6c3498e7108ea2574912908d1e3641ec63490e91c9e44cc59a891d2016487c45391e322ce358c7568e611ed61a944f1909f16c644644038a091576274c6108efb13d248cc5028f051e4a3a346598f2b1e423c0c90a8eff1d122a2464a8c6b209a17e46738db515063ccc8ad8c4b1ccd41ee2fc8d611b06403c34d8ccb219e36fc6898ca107f241ec20483ef241e1a9c6c391151d36341c8d08b9f0c46186c5d98db5207e1ac406c84af23c635cc7698b7e973f403c49b8d8311a6358489b90830d36332c68985f91d56433c6df920f0d4e091c6c3824b21be23149118fc31a1e42e44648e83125634ec23a895d244a316c4978ca91a7a3c547888f0f209936fe689909d1fba36fa6c3cd831ac2433c74d900f0d36332c2fc91a11a263aac3498d870d021a2c3588b9f1a3645f4843911f0d4a3c7c8fe8e5720d630cc6d54d879b0635842e790cf1d36403c34d8ccb0bf2341c8d08d131d561a4c6508d871c9a186c5d6903f1b4e036c06c9087223e1a948fe903d0d62426c257866d1cea35cc6db8f9505a63ada81ecd1b207a19c46f68efd1ff615847f250cf9b06358468985f91d561a4c650900f0d36332c89b90cf213a106c1fc917f07823a546708de9123a419c638805300ba30e406c895d23c61a9c83d8dd71b5a2a0c8258c891fe636d472b86b103a645cc8128d111b4e1a945a98e2d042d322656288070d36332c49b88d319122bbc3588e65191a46448be8c6b19ee229c793924d246d433e867910b1b06358468985f91d561a4c807869b199624dc469913718b632a48418fc3241e1a9c37c82470496343c85c88c91d0624bc69e8f15123a419c494895d1a7648fc9128f0f215e41343408d650d6236ec1478b9f1a3640ec66c8dbd20d61a92826cccb215e2a0c3499067123a1a9c12582471fe636d4577904d21be459c7308f191cae44ac04b8cd323c6036c87c8b64a1bf3f0c687889b21bd42be34586871b6a1ac2867cd831ac2344c807869b1996433c8578df9227a411492b4df99a4a360c6b08d130bf23aac349900f0d36332c84e841b07f245fc1e08ce11bd237e48338c3901b241148f18b3d0d4e2e6c6198e251ea6395a867cd831ac2344c2fc8eab0d26403c34d8ccb219e427420d8b2d07f20f046708cf7232232bc5ce86b0a19f360c6b085f9201e1a6c665920f0d4e433c6898eab0d262fbc5f98c651fde45fc6fc90672155433e6c1920f0d4e092c1238d611a2617e4650900f0d36332c83d90cf22fe33846f48c392195433e2fc861b0c462ecc6c1920f0d4e35846898eab0d26403c34d8ccb0846419c80e90cf237211ec67d911516f92dfe6658b651f820fa45bf8f54a19f344c8678d26a217358468985f9201e1a6c6658fdd200e442c90790450d4e36ec6b250cf9b763592807c435201e38e48678ceb1ac2360c8078e391a2633c421a85f9084633546d08c871cde0ccc8764cd59e8211dc92b50cf9ac2360c68990cf0d4e10d42fc8cf108460fe48078e391d561a4c37c84ad0d62335469b90cd202e1a92866ce390d2643347918f532255335671c8d130bf2025c80b91e30d4a33548664c87a19e1a9c6c18d611a2617e421a8cf108460fe48078e391d561a4c6438097202e478c3528e2d16c9) (q (ReplayFast.packedGroup 3 0x3f6e34c8fdb1c721a9421a8d132076447a689cd131fb6346421a8e390d4a175c8d78ca105c2403c665912f1bce1a6c68b83c107a6338c6e3503b9fb6346471c86a505c21594807903b1f9e448281dd03b19c646a27e7cfcf1ffe10d48d786a51e8a346468982e10bae159476a8e75213a33845d38f81179a3fa271cce390d263f6c6898d19235e10d47554e399c722b1489b88d30d3224747ed90831f86403c6928e6907820eec6eb880721fe2a0c8d791fd21361ac473290eb2192308469c8e9d19c134e669c8ccb15de46948ea88a70d3624d464686a7141e257485050ffa1fe42b2734d00f086a39a473a8c611b15) (ReplayFast.packedGroup 0 0x1a54357900f1fb61a7475f91a50d4d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1002000000000000011022000000000100110002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1002000000000000011022000000000100110002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1002000000000000011022000000000100110002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 116, 128, 169, 173, 180, 184, 241, 252] 0x1002000000000000011022000000000100110002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
