import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd85a9248)) (leaf 0x1021e43b859)) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x141852)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10a60d418)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x17def42a6)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf15db256)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x157ea8290)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x122e3e272)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xe45c124e)) (leaf 0x13e2444788b)) (.fork (.fork (leaf 0xca15422843) (leaf 0x148689510)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11562326a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xff5f725e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14d8ea)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e84c)) (leaf 0x1a23346588d)) (.fork (leaf 0xda1ac3282d) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 11 4 (by decide))⟩,(up h 60 [59, 64, 44] (by decide))⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 32 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 14 7 (by decide))⟩,(up h 71 [72, 69, 79] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 43 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdedb624c)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14267d4f8)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x110619268)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x18bf102ae)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf95eb25a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14b8e6)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12964b276)) (leaf 0x1aa334628c3)) (.fork (leaf 0xf21a432849) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xe9dcc252)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x101147) (leaf 0x1468dc)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11ae2e26e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x131832)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x150870)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1376674cc)) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 13 3 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 41 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 20 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 34 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 16 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 45 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 30 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xdbdb035e)) (leaf 0x104a07)) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x142854)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d613424)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1857032aa)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xf55e3258)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15d6b3294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x125e44486)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433865) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0xe6dc638a)) (leaf 0x13625c49883)) (.fork (.fork (leaf 0x102145) (leaf 0x14be9028a)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x117e2844e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1b434865) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1025fd260)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xea15429815) (leaf 0x16bed029c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1346614c0)) (leaf 0x1a233464851)) (.fork (leaf 0xe21bc3382f) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 1 (by decide))⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 19 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 33 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 15 5 (by decide))⟩,(up h 73 [75, 77, 65] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 44 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 29 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12789e)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x145683504)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x13583a)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x10218428821) (leaf 0x2bd)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xfc5f13e0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe214427811) (leaf 0x14c868)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x12d653278)) (leaf 0x1a232463889)) (.fork (leaf 0xf61bc35863) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xeddd4254)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xb214424809) (leaf 0x15369f28e)) (leaf 0x1fe3bc738af))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11ee36270)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xee1a433847) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x132834)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1776e72a2)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a66d280)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xf21d432835) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(start h 6 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(inc h 35 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 17 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 31 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 39 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12581a)) (leaf 0xfa1ec3585b)) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13de744e6)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10c611266)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12c8a8)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a6ad292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x124e42274)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe21a433865) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xe5dc4250)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xca15426845) (leaf 0x14968b514)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x116e2626c)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xd219431845) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1005f93f0)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xb215429815) (leaf 0x1696cb29a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13365f4bc)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b43282d) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 40 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 33 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 15 3 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 43 6 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 29 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 37 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xe05b924c)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x144681286)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x11161b268)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x2b5)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xfb5ef25c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x161ebc296)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13c8c8)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a432829) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x12a824)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xd212423809) (leaf 0x150e9a28c)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x138840)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x105e04406)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1386694d0)) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 13 6 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 42 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(start h 2 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 21 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 24 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xdcdb2362)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x14167b4f4)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x10e615428)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1887092ac)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf75e725a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x15e6b5568)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13b846)) (leaf 0x1c631c61883)) (.fork (leaf 0xf21a433829) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe7dc838e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x14ce92522)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x118e2a452)) (leaf 0x1722d44c839)) (.fork (leaf 0xd219422825) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1035ff260)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x14f8ee)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x13666527e)) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 12 6 (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 41 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 44 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 29 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 23 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 38 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xe35bf24e)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x146685508)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11462126a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431823) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12f8ae)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1656c3298)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12fe5827a)) (leaf 0x1d236464889)) (.fork (leaf 0xe21b435865) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12b826)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1488e0)) (leaf 0x1ee3d4798b3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1398c2)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x10960b414)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x104159) (leaf 0x17a6ed2a4)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13b66f280)) (leaf 0x1ea3544a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 14 5 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 28 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 36 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 25 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 39 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd95ab248)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13d673282)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10ae0e41a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x154878)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xf25dd256)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13a844)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x128820)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0xca13424845) (leaf 0x148e8a512)) (leaf 0x3c43a8730e41c630851062))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13683c)) (leaf 0x1ea2d452835)) (.fork (leaf 0xd619c31843) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xffdf825e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x101153) (leaf 0x168eca29a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x132e5e27c)) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b43584d) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 11 6 (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 40 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 18 7 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 43 5 (by decide))⟩,(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 37 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xdf5b736c)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x142e7e4fa)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x110e1a268)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x18ff1862e)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12e8ac)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1616bb296)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12a64d276)) (leaf 0x1aa33462845)) (.fork (leaf 0x1d21e434865) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xeadce252)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xa212423809) (leaf 0x14fe9828c)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x11be3026e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x105603262)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x172ede2a0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x137e684ce)) (leaf 0x1e635469893)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 34 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 16 6 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 30 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 24 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xdc5b1360)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x140e7a284)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x10de14426)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x15687c)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12d82a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15deb4566)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x126e46274)) (leaf 0x2023045c8b1)) (.fork (leaf 0xe21a433829) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe75c738c)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x14c691520)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x118629450)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda1a432825) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x102dfe260)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x16ced229c)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x134e624c2)) (leaf 0x1e234466891)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 12 5 (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 41 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 33 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 15 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 44 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 29 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 23 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 37 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xe2dbe24e)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xc611421803) (leaf 0x145e84506)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x113e2026a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x63e)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xfcdf23e2)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x164ec2298)) (leaf 0x2023f47c881))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x13d84a)) (leaf 0x1b232462889)) (.fork (leaf 0xf61ac3182b) (leaf 0xc6d8623e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xee5d53a8)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xd216424809) (leaf 0x1546a128e)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x11fe38270)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x108e0a264)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x152874)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13ae6e280)) (leaf 0x1ea3646a895)) (.fork (leaf 0xfa1d432835) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 28 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(finish h)⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 21 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 51 5 (by decide))⟩,(up h 128 [126, 124, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 17 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 46 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 31 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 25 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 39 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xdb5af24a)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13ee76282)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x10ce12422)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1558fa)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xf45e1258)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x15b6af292)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x125643484)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c32849) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xe65c5388)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x149e8c516)) (leaf 0x1d239c718a7))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11762744c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xea19431845) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1308b0)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x14e86c)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x133e604be)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc35867) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 12 3 (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 40 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 19 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 33 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 15 4 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 43 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 37 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xe0dba24c)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x144e82502)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x111e1c268)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2b9)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xfbdf025c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1626bd296)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12c651278)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xecdd2254)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0xb212422809) (leaf 0x1478de)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11de34270)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd219c31847) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x106e06262)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x176ee62a2)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1408d0)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xea1cc2a835) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 13 7 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 42 4 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 21 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 50 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 35 4 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(inc h 31 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdd5b3364)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x141e7c4f6)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1348b8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15787e)) (leaf 0xde1ac1782b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf85e925a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15eeb656a)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x128649276)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21a432829) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1298a2)) (leaf 0x3283505a09c13025442014)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x14d693524)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1378be)) (leaf 0x17a2ec5989b)) (.fork (leaf 0xda19422825) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x103e00260)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x16fed829e)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x136e664ca)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 12 7 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 41 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 34 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 74 [76, 78, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 23 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xe3dc024e)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xca12422843) (leaf 0x1448d8)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x114e2226a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431843) (leaf 0x1da3345688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfedf625e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x165ec4298)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x130e5a27a)) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b435865) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xf05d9256)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x156ea6290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121e3c272)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x109e0c416)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x153876)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13be70280)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33837) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 14 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 28 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 18 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 32 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 39 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd8daa248)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1418d2)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10ae0e264)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17e6f52a6)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf1ddc256)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x149862)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x12363f272)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe45c1380)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x148e8a288)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x115623444)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe61ac33863) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xff5f73ec)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1686c929a)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13e8cc)) (leaf 0x1da374668cb)) (.fork (leaf 0x1da1b435865) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 11 5 (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 18 6 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 32 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 43 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 28 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdf5b724c)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x142e7e284)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110619430)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x18c7112ae)) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12e82c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x160eba296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x129e4c276)) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a432829) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xea5cd252)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14f69728c)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11b62f26e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1318b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1508f0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x137e6827e)) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 13 4 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 34 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 16 5 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 30 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xdc5b124a)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1428d4)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x10de14266)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x185703604)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xf5de4258)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x126645274)) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21a433849) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xe75c7250)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x103145) (leaf 0x14c69128a)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x11862926c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xda1a432845) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1025fd3f8)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x16c6d129c)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x134e6227c)) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 12 5 (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 19 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 33 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 15 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 44 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 29 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 23 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 37 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe25bd24e)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xa611421803) (leaf 0x145e84286)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x11361f26a)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x2bf)) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xfcdf225c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x14c8e8)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12de54278)) (leaf 0x1b232463889)) (.fork (leaf 0xf61bc3582b) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xee5d5254)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd214424809) (leaf 0x153ea028e)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f637270)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc34867) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1328b4)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1776e75cc)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a66d4d8)) (leaf 0x1b235462855)) (.fork (leaf 0xf21d42a835) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 14 3 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 28 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(start h 7 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 21 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 46 6 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 39 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12589a)) (leaf 0xfe1ec3585b)) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e675282)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x10ce12266)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x181efc2a8)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf3de0258)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15aeae292)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x125643274)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a433865) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe65c5250)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x149e8c288)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x11762726c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xd219431825) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x130830)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1696cb594)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x133e6027c)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 61 [63, 53, 45] (by decide))⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 40 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 33 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 43 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 29 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 37 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xe05b9370)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x144e82286)) (leaf 0x3b03e0700d91a83204c058))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11161b434)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x2b7)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xfb5ef3dc)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x161ebc576)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12be50278)) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12a8a4)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xa212422809) (leaf 0x14785e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1388c0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x106605262)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x140850)) (leaf 0x1e635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 42 4 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 21 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 50 6 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 24 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdd5b324a)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x141e7c284)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x134838)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x188f0a2ac)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf7de825a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15eeb6294)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13b8c6)) (leaf 0x1c632c61883)) (.fork (leaf 0xe21a432849) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x129822)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x14d69328a)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13783e)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xea1b432845) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1035ff3fc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x16f6d729e)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x136e6627e)) (leaf 0x1ae354698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 12 7 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 20 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 23 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xe35bf37c)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x144858)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x114621440)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe61ac32863) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfe5f525e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1656c3584)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13065927a)) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0xe21b43584d) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12b8a6)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1566a5290)) (leaf 0x1ea3cc718b3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x12163b272)) (leaf 0x17a2d45683d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x109e0c264)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x108159) (leaf 0x17aeee2a4)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x13b66f4dc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x124818))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(prev h 14 5 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 22 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 36 5 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 113, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(inc h 32 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 39 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd9dac248)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13de74282)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1338b6)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1548f8)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12c828)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x159eac292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a8c4)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1288a0)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xca15424845) (leaf 0x14968b288)) (leaf 0x10f1e3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1368bc)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xd619c31823) (leaf 0x17a2d4568a5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xffdf83ee)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xb215429845) (leaf 0x168eca592)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13365f27c)) (leaf 0x19a32c4684d)) (.fork (leaf 0xda1ac2682d) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 11 7 (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 40 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 37 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xdfdb824c)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x143856)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x110e1a432)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x2b3)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xfadee25c)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1616bb574)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13c848)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xeb5cf252)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xb212423809) (leaf 0x15069928c)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x11c63126e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x105e04262)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1736df2a0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x13866927e)) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(start h 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 21 3 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 50 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 16 7 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 30 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 24 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xdcdb224a)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x14167b284)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x10e615266)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1568fc)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12d8aa)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x15e6b5294)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x126e4648a)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433849) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe7dc8250)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14ce9228a)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x118e2a26c)) (leaf 0x1722d454839)) (.fork (leaf 0xea1a432845) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x102dfe3fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x14f86e)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x13f8ce)) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 12 6 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 26 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 33 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 15 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 44 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 29 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 23 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xe2dbe37a)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x146685286)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x113e2043e)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xce19431843) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x12f82e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x164ec2582)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x12f65727a)) (leaf 0x1b234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc758723e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xeedd63aa)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x148860)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x139842)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10960b264)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1528f4)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13ae6e4da)) (leaf 0x1ea3646a855)) (.fork (leaf 0xea1942a835) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 14 4 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 28 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 51 5 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 36 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 17 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 25 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 39 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xdbdb024a)) (leaf 0x102a03)) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x13f677282)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x10d613266)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x184f022aa)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf4de2258)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x14a8e4)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x125e44274)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd219c32829) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xe6dc6250)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1458da)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x117e2826c)) (leaf 0x1722dc5a899)) (.fork (leaf 0xca18c22825) (leaf 0x17a2ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x101dfc260)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14e8ec)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13466127c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 12 4 (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 40 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 19 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 33 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 15 5 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 29 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 37 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12781e)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x145683286)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x111e1c436)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2bb)) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfbdf03de)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1626bd578)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12ce52278)) (leaf 0x1101c7)) (.fork (leaf 0xf61b43582b) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xed5d3254)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xd212422809) (leaf 0x152e9e28e)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11e635270)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x107607262)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x176ee65ca)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x139e6c280)) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d432855) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(start h 5 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 50 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 46 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 31 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 24 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 39 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12689c)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14267d284)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10fe18268)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1578fe)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xf8dea25a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14b866)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x128e4a276)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21c434865) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xe95cb252)) (leaf 0x10f195)) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x14685c)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11a62d26e)) (leaf 0x1762cc5589b)) (.fork (leaf 0xea19422825) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x103e003fe)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1706d929e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13766727e)) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c434851) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 41 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 34 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 30 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 23 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xe3dc037e)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xca13422843) (leaf 0x148689288)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x114e22442)) (leaf 0x17a2d44a835)) (.fork (leaf 0xd619431823) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfedf63ea)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x165ec4586)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13165b27a)) (leaf 0x1da344668cb)) (.fork (leaf 0xda1ac3284d) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xf0dda256)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1576a7290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12263d272)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x10a60d264)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1538f6)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13be704de)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ee1dc33837) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 43 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 28 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 36 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 18 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 32 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 39 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x339603f845b0da9338e36c836306d62e2c1c68c3299c31b2c09383d518a5337e364843d09e6137a608c6051822182a66ec12706f5336e08e81f499b314242878cc699af16a43024cd58c1a1d543054cd38d3e17743024cd1897a3312667c1810d95333632086431861332e15e82b90c0a332634f86de998f184c6634c13982617fc663c6171869331625586430941330e36584ed0e92139a660c0e101c630ca65fc1f50e3607c2609c6d50bf6304c2ff4cbd85760adc6174cbb85420a9c6194cb998720b6c167806a996f2c9459a4be597ca260a65acbe5130132ce5f2897e99632f944be4caf97ca25ea5f1cbe3112532b65f1889099572f8c4474ca997c62232653cbe31115316e62d8884994b316c4414ca398b62202650cc5b10fd327e62d887c98bf317c4334c9d98be219264dcc5f10c5326662f8860992f317c42f4c9598c22012649cc61100532466308800991f31843ff4c8d98da1f8a633cc670fa5322e63387d098d331a43e24c5d98d21f0a638c7b518e231743d34c8998e21e8a643c6c30b593216360825e99071b040284c8186261b5a63fc24b0db131f636583d307b21b6c63dc4a709d531e627784a309b931de06b86c698eb26642d5899a97cb25dc61e897898b321a4252886a98a705f43654c5582b2137a631c6d105022d6c1444c5f90b630ec42e4c5b90f221ec62bcc57096204ac36d4c5782521b2a632c8690e2a21aa5f1c88718862222635c82f019620c2639cc73108220bc4188c6b18e631bc630884117c61fd4402881718e6210c40f882898d72024386880a97c720c441787eb0e121fb2639cc7317c631844038c6f0ff231ac3f48c670fb2319462b8c5b18be318c62a8c5316662cc43b44c5398a61dda62acc550f09318e631878e98bf317c3ce4c5b98b61eb262bcc570f79319663287ca97c731846378c6d18ce31a440d881d1012202c40287f50fee1fac3f687e50fa61f145f18c5d18b21e943d387a10f2a2f943c94be38f6a1ebc3d880d117c531ce40f882c98e331c43c88c370f2531c662c879497c712043634c618ff631043fe4c6f98da31ac3f34c6d98da31bc6308c5d18b21edc3dc87b10f4a1e9c3d0879517c61e4a637cc690f8d31b663387d498d731ac6348c650f9131ae63387d698d31efc61f87c098cf1f3461c87ce98cb315c63087ba98af316c62b87aa98b7317c62d879a98bf318c62f878c98c7318c6328b31165e1d9a632cc530ee9318e62a878298c3315c62e87a898af316c62b879898b7317c62d878a98bf317c6308b2f165a1d92630cc530ee5317e62a878098bb315c62c879698af316c62b878898b7316c62e8b2d16561d8a62ecc530ee1316e62a877e98b3315c3c38c5918b62ca4593875e98b7314c3b64c5998aa1dea62bcc5718b22cac594876098b3314c3b74c578efa3156360877898a71af43b54c5180121cec0054c4f80121ce40054c4d80121cdc0054c4b80121cd40054c4980121cc40054c4780121c9c0054c45800a1bec0034c43800a1be40034c41800a1bdc0034c3f800a1bd40034c3d80021bcc0014c3b80021bc40014c3980021bbc0014c3780021bb40014c358d861afc3734c338d821af43724c318d7e1b0c3714c2f8d7a1b043704c2d80161aec0044c2b80161ae40044c2980161adc0044c2780161ad40044c2580161acc0044c238d56002a610c6770015307e33a800a983b19cc0054c1b8c7a002a60cc63b0015305e2dc8006982b16dc0034c138b6a001a608c5b3000d303e2d88006981b16740014c0b8b36000a604c5990005301e2ca800a980b164c0054c038972001a600c4b7000d2ffe25a800697fb12cc0034bfb893e000a5fcc49d00052fde24d800297eb11c40034bf388de001a5f8c45300052fbe228800297db113c0014beb889a000a5f4c44b000d2f9e21a800297cb10cc0014be38862000a5f0c007085e00125efc007085a00125eec007085600125edc007085200125ecc007084e00125ebc007084a00125eac003084600025e9c003084200025e8c003083e00025e7c003083a00025e6c003083600025e5c0090832002a5e4c009082e002a5e3c41500112f162098008978710140044bc1880600225dfc40100112ef61ef800897770cc40044bb9865e00225dbc32d00112ed6195800897670ca40044bb184ea00125d7c27300092eb61388004975709bc0024ba984da00125d3c26b00092e9613480049747099c0024ba184ca00125cfc26300092e7611c8000973708dc0004b99846a00025cbc23300012e561188000972708b40044b91827e00125c7c13d00092e3609d8004971704e40024b89826e00125c3c13500092e160998004970704c40024b81825e00125bfc12d00092df607f800096f703f40004b79813200125bbc09700092dd604a800496e7024c0024b71812200125b7c08f00092db6046800496d7022c0024b69811200125b3c06900012d96033800096c701940004b6180c600125afc06100092d7602f800496b701740024b5980b600125abc05900092d5602b800496a701540024b51804e00025a7c02500012d360028023000d2d2e0028021000d2d26002801f000d2d1e002801d000d2d16002801b000d2d0e0028019000d2d06000801700052cfe000801500052cf6000801300052cee000801100052ce6000800f00052cde000800d0005) (ReplayFast.packedGroup 6 0x1b3271cc2890da138de14386d09c6b0a0c3684e3389b61b22718c4d50d9138be26e86c89c5b17243684e2b89ae1b22714c5cb0da1313e62786ae9c4f173c3684e25853a1b4a711c2950da5388634086de9c3f1a1436f4c5198a21ac270ec67d0dbd386e2b486ce9c3315243664e178d0e1b7a70ac6830dbd384e33f86de9c2303543634e0f81a61b1a706c4930d8d382e61c84549c1312543634e07891e1b1a702c4910d8d380e2b286ce9c0315843674db987260e5c3744c67807600e4368843f0d91326e64d8c67109e21444238845103e1b14074882f106a208c6dc88091016379605486d698cf319c4178de50d8a207c4118db91012028c4054dff9476351451e4dfd82ba1b226fdc6df0d4214a46ca4df9815a02ac6174df78d9236345ff8df58a2a331a6f9c6cb029a048c6294df1919613dc4664def867e30ba67acb6116aa33d26f6c0d90d8d31ee36584ef18f52ff63658cc317fa13cc61a4deb8c4a18a43754de9876e1b726dbcdb70f65319e63388389a0f341c57d4de79a0e2be26f2cc67107536ae6d587de9b4b36943f74de38b9a1b426f0c6cd03861c5c0e34ddf93d60aa44f64da398720aec6d14ddd9236154448e4ddb9476186451e4dd98dae32f418783089baf1b2c2c2844309d9375628281a5186a374e6228c329ba32574636895a9b9f24a4495891b123a243c39289069b9b1a9434f86db04b20e126e5c5850ac137262b985629b8f0f643694dc58da20a2437f82849b87092436a4dc183e607b41c18b6d1ae536fe0c286ca9b7b1b6434886950daa09241b14dbb8db209241fb836298e3185430886ea98d71b1406286ff0181318634185dd0da931be0fb81f298db1b3c636822b0b121b2a636c58d0d8d31ce19083230d8e11ac2474c938d9a33ac6b14c9585da186436a4c5f85321b4a62dc37f0db52f8e61b843698cb27ac15a89ec9b6b36d46328be318b6327443b8c5f192a324c6398c6d18de318442b884510b2202440f8c6b101221143ed80af0d8931ae3f187f718d6202c4048847108a1fac3f680c908ee1b1a635c8050fe6200c40c882918d620f2649cc931026207c4134c95903e3254414883f18e62162632cda9114136d645a88b31b6a228c63288a49b6b32744398ca5195a31a66d4889e993b32746348c67107e36d464a882a98d321546338839105e20c442988470e1e2112633cdb5103e209a6dccc91101d36d66488c93102932466488db51b72319c6348db718e136e66d587e09b6b36943f84db78da636dc6da86c70f6211243d74db78d961ec402787ae9b6b1ebc6ad87b09b6725a4623896a9b63269c62289a89b5f1b5c6d786c714d60c945364daf94d618e45364d918db22b346b08ace9a0f1b646838af71b222bd2683cd070dbd323658a8c4f162d36b658e8c51163d32566498819192a369463787f49927324c6d68dab191936b66d287f29b571f6c6d587db0d8a01f43ee4dab8d9a1f7467286c49b5322546d488950d9e131444b4da98d92225c0a586dc98eb1b4c4cd899918ea097436d4da79236085448e4da58fd634743f64da380e601aa5c0c6cb02fa2e040c04da1988230ca6cfc4a709d13676318862f0dd5366e558839f156536660d386e897fb1b2c6ae8bfd09cd365e365858f095235726cac6df0cfa1d643424d938d9a2de45b981c09b230fac36c4d8f8b0a123a6c6c4d90d91362e26286ce9b1306a40d58c2e9b0b1b441448c630db20dac1b18baf1b09361e6608035017d36165c58c329b070eec1e286e89b0315cc2bb86c50d9200dc05f4d7f83f2043c0e34d7d806e1b226bdc6cd07e607f40e14d79835601aa6bbc6d907820cf41b14d7586ca35ce1c6838f186535c63698299053a1c0431c86c69adf17442ec8c349adb32ec1414d6b8bf61b526b4c1fb1865359e03d80bc9acb087c2b14d638d9a070438181c49ac30f0c36e4d5f822233e26aec4e30d95356e02686d29ab328442f78a129aaf144c28786ea9aab144428b86ea9aa71b2c3698d1707ae343c14a817d17422e046194d518d9e130429685629a9f1a7c67086da9a9b00ac3624d0795ea2bdc68386930da9352e2aa85530dd53526275873f09d1351e36785830a52159a6a2c6210c3a30d26a1c71903053506680867c9a7f0a5c3694d3d91a2239a69dc91b03fe247269cc69f0bce34de2d48d358c1e1d0c3044d3381b61b1a698c6cf097e15aa697c6030da92fb62348bed19a934b61d286e898fb0f5c63e4d2b866a1b62694cae118962b8a693cab11566199c3348c349a4b1b1c11380dc9a4703743634d21986a168c3014d1f8d8e1c1c06b4d1d810e11b43634d1b941e288a68cca77189229e25fbcb0117ed345e36983d7052d31366268b0a97ef31345844d119a221b52606cc0d17ed345612686d897ff1b2426c8bff09ad344e36983d705313446171872b05c9343e36583d7199d343627884f50dd534266258d089a172ac41c88ab29a130ee41c483cd07c1341e57a83f915ed31365828c4d160d3416297852d1861340e666867c9a0317a42f38c3099ff061c3654cfd89c61d2c2724c85990a33ee2d586da97eb2fd461a4bf797ee30c267cc3670e560da267bc60d0eb6181a67ac12707aa0622609cc130da933ce3698cf10e5a0a5a678c29b0da533be29486de99db31342034ceb82321b62674cc4d05e2101a673c335076d)) (q (ReplayFast.packedGroup 6 0x1b4412483cb1cd93cfe0378eb49e7b0fe436c4f3b8d92086c0838dfc9e7300bc0a78e6a9e6f0c6431986d498ff31fc2d286d09e6b1b3c25f85731c353cce2e882a90da13cc63628e750e0a39c26d9c3bf1c8d32ce6578ef3124e3b2c5f28939196636c477c89131b66273478f8eff1252328c4fb8f231a3624f45058a1d1daa32844e789e313f2283450f8f05146a3c2c5238f0d14ae3c446458f191516313454b8cad155232dc55c8bf71b5e3baa797c0771d353cb65488aa69e572a445514dab950e298c6d54f29947e2942793ca1714613c9650b8a2a9e4727c45034f219db2276a78fc9c713b5328e4e389e09b6736cc6514db19b6636c2765c92112693b4e490893a99633b244854caf91ee242a655c8f71221325e64b88e69b5336a44614ed19152230a771cda911793b9e45488bc9dcb3b947738a409dcb3b847728a2c9dc33b847718a189dc33b7c7708a089dbf3b7476f89f29dbb3b6476e89dc9db33b647688cab195e263276cced913913b467688cb11da62532768cecf1da224da767cecd1d9e248a766cec91d9a2432764cec91d9623e2764cc971d9223a264bcc9f192e234a64fcda9193e22fa6d4cca71b5222aa6e4c6cf028a05446e486c89b0f2d1c5a286c50142361a6eac4fd0342375278ec6cf0992161423a85609e371ab43164d078d5a16ba646c3dd00a5364620882f89b4b103c1284ca5994a20d46d28d911099329e6528ca7191a20da694cd291a0d3ba67748d069ddb34a47764f199dd23bb278bcaaf157d3c565568abe9e272abc55e4f11955a2af2787ca8d15393c365468a9a9e17296c62e4f0994722932783ca3714993c1651c8a4a9e0728dc5254f01941e289277fc9e713f93bf64f489fc9df727a44ff4ef99932274a76dcedb13a52f964a08be49def250c5f24ed792863b5a77ac91912593bce48b892c993b24644974c9b91de240a6dacdb511bd32466da88dc994b32946488810994b20344124cb7961a32da656cb0d16213bc677888c698d33bc44624db59de236d44644ca9995222b2778cef118d232b46528c9b193a21d2778cca911613bbe65488ae996f2c3c65b4c4d96063132683caf31a0d3bb65788d069bcf2bbc6f34eeb95da379a694cacb1a513ba65648d289b6f2b1c6db4daf958a36da644cac3191131765348c5c9917299c6454d1994ca34646d78a709a33346453e4ee794523b9650a8ee3940a3b864f78edf93b23b7676c89c49933265464c4edb932e3262650c9931941328e4c88ca298eb263c6514db1931632aa76cccaf1db236c44c48c75133936c66d889aa9db326d44db4be592ae2f9276bc95917c932d64aa8cb49dab254c65a4cb392a232ca6e8c94f196536ce4a58cb0995f3b4c6578db3129237444af4db39b6625b2769c9331da3247c767c9091d9b23d4765c8e51d93233c64bc8bb193f36a44534ca7909636926d4cd911b52329c64f886d1092325a6d4cda9113136464198c8d901a2082647c7a1191d36b63cf8c8e996f32dc6d68c8d163536b66d68b22996f32dc6c88c8d163136466d68b209a5334a456f8d9115a934a66948ae89b6f36dc56e8d9115a536de6948ae69913322456d8d9115a132266948ae498bb31746d78a7498bb34645404c8b991636bc5394c8b9a3229fa6d5cdab1b5e29ba6d5cd1914f5326664c8dab18ea26926d5cdb1136532664da89be9943328464c8c75134532666d889b0994326d44de4ca39946328463a89a0994336c44d74ca3936a26ea655ccab194631d44cf4ca39b6226b2655c9b513712f965f28cab1ba2259a655cdb312e932d665a8cab1ba22592655cdb312e532ce6598cab1ba2258a655cdb312e132c66588cab1ba22582655cdb312dd32a66548cab193621c46514ca99b5222726d2cda51952328464c886e9b4b36a444d4c8f991e36946d58c8b18ba32246db4ec799d61b32762cc670d893b0e1a086d89d832b5c6e38ad8990329846408a5e9d7f18e436383270da531861f483fb07ee31826bccc39010a35e275ecc3b029a048c0804ebb9872115c22a4d9f8d9613bc6cf4eb9987201bc0354dc38db21a543488dc306d53ade61c809d010a01aa6bfcd7f0d993ad661c8d789abf1b641c78d5e99bb1a7c36d86a519b931e663c86c8998b30ec6624cd198763342699c4fd0342211c42284971baa03c43624d1f9a3e34ca67cccf90db13ace2b286ce9d63310404d4eaf89da1b2a756c37b0db5311e62385969d5713ac3654ea989be1b22753c2e10da93a9661e859e9d47197436d4ea18cc21b6a74fc65f0db53a7632d86da9d3703043624e9986121b5a74bc5670d9d3a562b186ce9d27180436a4e918bfa1b52747cc3d04753a362ff86d49d17312431f4e8983821b32743c3630db13a1661d81009d0706fc3664e8185be1b5273fc2e30da939f662483329cf7310c25d4e79987201aa73bc0bb0d8939d606286c49ce702f43624e71817e1b12737c0c30d8939b614086d09cd730dc0144e69988a09da733c36b0db139961b086d89cc70d9c36c4e6186ca1b6272fc3690db139761be86da9cb70e1436d4e5987061b6a72bc3810db5395662181409897312c1f04e5382fe1b2a728c1650d91393e0af86c89c9b056c3644e4b82c21b22724c1630d91391e1db86dc9c8b30ec2504e43988e08ba720c1bd0d9938fe0e386cc9c7b07143664e3b8386) (ReplayFast.packedGroup 6 0x2dae63b8b6b1c1d40f608b86d8a077103436b50399ce62dbc7385037919623340d081a51865393e6fe8b871c9d2e267418b891c7540d607280e70dd140ce5d88c329ef716147bd5031809e1b4a817c6d9077e36ea6d5cb7516de3902681c6df0d42340a785c25d0da5329e6528ca71c0e20ba774cab91b5e3baa654cfa311721b2c36488a51f8e32a446088d49d833b047744c8199023c2a675cceb190236aa644cec1191134666408d189ddf3e8c7774db19f3e36c276ccfa31f3e36b476c89e098eb3e7c63a4ecf9f4636b4767893a99433e7c6504ef99f3e3be2634cfa318d140b67d18ca89b5336b47d18da89de33e8c7784ee19b5a3e7c7d18ee114553b767d18f9f1b5a3b72790cdad1f463e7c7904cb19f4636b46584ecd9f4636b47664edf9b5a3e8c7cf8edf140d3b8e6d68fa31dc540ae6d68fa31d9e24d264bcfa31b5a325a64fcfa31b5a327a653cfa31b5a329a652cfa31b5a3292659cceb1f3e3b046408cb29d933e8c6d68ec91221326e6488c9a9e333b0478c4d299d8234a2776cec11dd936de7608db69b5f3b046d74f0f99d63c3a786cceb1e19322e6408c8a98bb320452e8c5ca05333ac5444d1599d62a2a63fcc7f1a2a1b52813c1251d09409636c8c331ae6091c7304b599bfa2d647244dcb9b961b3a811c6c506222d5a810c9291b9e34ec47888faa03f15642ab8c349d1b39bc37e8e9a9d233a443a98e8c9fff178c2f28c3099ff1b1c0508dec97532ea46194e539ca61c7467f4edb8da200bc7b04ed79236084c48e4e378da20a9c01a8e36996b3e7c6408ceb1d82241c69d8caf124a3b4c49f8cb51dae328476d89cf1dfe278c68d89f91e0628347858a1f1e1a28cc7888a471e32295c6268c8b1ffe2a2c5fb8a971dd62aa455c8dae99cb339403e86cca03b1b5403d83f71d01406e36f85290d46387280cc6d5061e344280bc6cf0a521b3c6a385830e9a158280acdad1f46327c69e8c971be222e2809ce3520230a8c15286e89ad701ec03e8d6aa01f1b1473887031cdd403636e83c7028a391a71fc6cd00ea07ec71f500b8d8a00dc18b8d66a013049c6df4faf8d9a0fdc7d750078d9e380c70d84751a0940164eb86d313f227ec801cddf13be27044e5500199d6320454786d913ae1b4c4e689df13f6283450f8a33148e295c6458a8b152e36d45498a891a32294c5218a2f1436282c4fa89f71bbe270478f4db59d822aac7eb8f171dda36bc7fecc4d1dd62fdc7ff4f378ae61b1403d86cc99233e8c6488f37116e31647fe8db49e6f31a46da4c599f8e228a675c6dd15063b0c5424fa38db221a44358fa319d631643664fa3822e1b22760cec10db936b66d686c49f3f3e7c7d186d499031b146408f370da13ffe5898cb69ffb32a47784e939d261b527fdcdf111493fe61e98eac9fef1b2401683c11feb04546fe4ff3807e35347354ff193ae277a703c84701d22112607c04717d1305660a8c0f0c1d2fa60168e6a99e717646794e0d9c1a2fa47034fef9a9a00f47354d619ac21b627f6c2411fd709647474fe9806239aa7f3cbb105e630ca67eccfd0d953f965c78c329fc71a7c7e24fe1855630ca7efc6c909de128c63c873d1d513e4e0408f929fbb0ee43744fdb89de30d27ecc6a308d618127ebcab91576342c54f8aa49f5f1b3403d8fae9fab2a9455a4fd39196067c4664fd19be222e47734fcf87de33b2652c81f19493f366338e72991f066c0798e429b5b36b46338c8e9f97272c4ef4fc9919614344664b579d362d5c7394fc79196064c4664fc5998e34d466a85a708c630d2675c86b19d621a262dc6db18b61cb472c4fc38d92128c2868e2e9f83185c231860a9f7f2a4c5524fbd80ea35ca7ddc6d518fe1af41274fb98d9a01d41048de09f6f232c28288cc9f6b18dc7d9c6350dd53ec647988fa9f5f04547414fad81e630ca7d5c1151cbd3ea66978bf31ad53e9e0418eb09f4b232c27e88cc9f47261468a89869f431a7c1ff86da9e6f297c79b8a609f3f261463f89869f130e2c7c44f9d9236155c48e4f9b908e211407880f718653e667228c309f2f06746254f959466291a7c9c06d1cf13d2e0248f4a9f23096c7474f8f8e8e36327c6c46b0d8d3e2e64a8c329f130e243744d218a9e30d2702ce050db5389e47d890e9c6314547184de39bc61d4c7134bf58d8e11ac3058c1117ea3832702c38907a239625f1c43917c5382670487431c09304e36a8c13198e11646904e93998e30d42d18e929f0f11a47054f8587f61b6279ec6971e7a1b527c1c5731a613e0605280a7185d3dfe36883c7006e39b27bec1ef0e3207c27bdc573097e15b27a9c3e71ea539463648e4f0e2639427bcc52f1ed63da46824f7781f603e43744f75899638027b9ce010e9a3a5a7b8c6c9078e04547b881491bf93dc636483c7022a08fc7b68dfc9edf13242638c309edb051c6174f6b898613046184f6988762f8a7b3c339066e30ba7b2c02d1acd3d8e36280a51e913d8671a87291c6d3d7e79e83e71c293d765ac8b5d1cdd3d6e6178d891d793aee2308eba9eb30cd436c4f578d963d3c6704f5598da3a5a6a1c6cb1a86333a7a9cf3d1c253d460538f389bdf0cf46f74d678d8a086c6b34f4f844608a43744f4d8afe15c47594f4b805a029c0a18e6a9e931b1410d806f1ce53d1e2bf856f1d2d3d160c5818f18653d0e03d8ea69e83))) (q (q (ReplayFast.packedGroup 6 0xd4145513b9236080c48e5137968635a410288f1123a44da89cc6cd11e634ec89bc8fb20e138fe36681150d9a086c71f51359c7e30ca899c6db0b4e3a8460b8d34a2631b5c19080a11d3144be89386c71062381c64f512d881a1b72895c10b1d7944a636983d71c45329e653912790123794405512591fa243c88150c7a18e1b3a891d02913c53eae36c83c11f554486366811521a1447e65d8209202144760898e889f1b3afc1908f8d19ed2d4e364803316a6393288dc6d91866091c67151199ba2249449c5115a22a387288bc1091d0d37467788dd09b633bc46d84ed59de23b5277bcef11ded2f967788be49dbb3bc476e4f219de23c8276fcef11dbd32ce7788cb2a22b1d4470b4f678db23d9c6b98cf8a227339403d8e0b0a461b32888c0ad008a39aa798c6c500663cc2887c6dd066a44361e08e469c431b7c34885dd1c41442e4f29004a2131b64089838f1cbd3ec64948dcf1bba3ec2883c6cd07ee3a0a761cec30db94416465851511993e767ce8d3b0d99440e49289271a7623c46575101953e0dbc55050ff8b1e12bc2a54ec7956e2a3c79550d795622acc33490d69fc327ac4f68c651fc138be754873d1c5d40f681e8ec6a1fb2f6c5ef8e92a1f715c42bc86eaa1f3311461a50f78db63fe41e990f5970a396a879c0b5017239b2878c1f91c7943be5c58e66a1971b3c29490ca9f4f01d47d34ff99ff21b6a5bacb7503e1344e3698cbb1a2543b636d812720bd43ae0fe81f70dd143a60418d22a1cf07e4090904aa1cb15bc2be8e1a9fab2a4c7ea4d6f93d635bc4f650e38da60f6c0258e22a1c31b140708c6aa1bf12b472250dd8dbe17ac70e50db8d8e0c840238e6b016a31da778c947215a2512787cf0f1de243644604ef19de2236286cc8cb119a22e439088b6a1af2ac48288ab2a1ab125c24c8c3497273a0c5c98e88a1a706a41a39026a1a31b3403d821b219f3a0c866c7231c81432e367858109963802864c51f081a1b7a607c149181d431e0d785210d99431623984751861430e369804b0642388a860c191031a1ba285fc6050eae181a5b4cc331ad201e45b7cb6f16e62da475850bd943e2ae45198aa9148e427c83250bb914a3b4436488d511ae3f1c45b8ee6a173179c66b50b7a11a356e6ed8a429a5734ac36d5031a062356c36350b59e16388a859ccc7186a169c30750b1888e388a64ec5831c013bd677a8c9d123624744898725120d31d66f28e949a2b27ac4f68ddf0bae1b42809c6d11b06404a6e0cdc10db532066408d1498bb317468a4f0d98ba3c326e8cdd118e931a663488d89e1f3bc446d4d159a2a3c3a64ccd151531346668c8a3f14a932866508f9f19322752857cca113a140a665089ce9a3334648144c8b94b2322a62acec518a942b685682210d8942b6364857b0d9a087c3624d539a1e354a5b8c35106aa2dc27f6c2b71fd9418683086dc9e871b541fb8f42981f027c6074f839f061b3a7a3cf470d9d3d367a686ce9b6736cc36e5093808a424a828c3a920a13a4674886d49ca7394c3654de39bc61b427b9cf730d9d3d867b086d0a157339435f845c9da33bbc7684f2f9e5e1b126f6c6c7010637b2854c69f1c2d429e3488e14a14b1a8c70a50a3868e30ba850c51f1c253fae1a28feaa13f295c645509d8bbe11a466a509b8d8a00bc73750998bba1a8c30550978bba1b7a6f2cde50d8942566408f0ca127027c0a18be8a123420483f86e896db327c64b8d3d1f8e22da844d0891bb61b52818d03108921b2a691c6c71bda1c046914b6996d22db471d4c6b8d8a01d46354d71a02235c2847ca43211b40a45298d189aab232c6aa88cc96e72dcc5bc8e3a96df2dbc5ba8e3a9fb713cc7ed4df5919623347e48df4a117149c2928c309f4f2d2c5a48b431ad23e9a844ca3b05e628f2843cb4b16923e6c3624f8596de3e12842c5830d8d420e6858d270db541fe4f5907f13d942064f689eb055e1b4a83fc2b30da53ca67948ceaa0fb1b3c25f85811c3541de36e83c720ed41ee4f68ddf0b821b4283cc9c30b8e270283bce47201a132c3654f8596ea3a2279ecf3d1f0a1b3283ac6db071e048462d4e8d9d1a1b12839cf8901de03d46b94b719ae63a0c5b88e3c9fcf28ec7f38a3ca0e3243c492506f87ee01ec0e44ca78d8a207c6534ee995523ba2836c1150d993e9e6608fa69ad307e46b4506b9d5a2e9472c4f658d8a0c3c36280a71ec941a60178e6c9cef03940738db919813f761de8fdc99f7041c0b34d2d95622acc6cd8d2ca03f246c80f891c9e173c2c67d4ced8c3233b26b6c6d1077e35b25adcb5b16be39da81ed03d094a1b22833c09d013e30ba828c391074e1b6c619866720a1419668a8a96a0c71b240a38dfca0c30f5c6d9505f8db60f54756505d8db60f5472c4e119c1e1c2c708505b89ee330a82acba7055a30ca5e6cbd1179a415436750598096345a750c6db1d421d2474f50478d96411c687c6d30d96010c1eb8d3f16c2343a82bc0411a3d339667286c49bfb1b241e38dfca0ab15cc7b58e949bfb00dc6fe4d6d9ada1b42829c6cd020607e46b14e19821a042408586c90d9a15cc28f86911c31414661f8c34a09f1b4436c82491b0941362d48ea4a09707cc38381eea093086c74150478096354a822cd8b1c8d410e366821f1d05410601a8c32a07f40fc3674c53844e314a81fc5811e69) (ReplayFast.packedGroup 6 0x13ec3755229a3aa469a913cca51dcd48964fc9172a447289c7925221806e0c447394f77908e3ddc422521fa28228448004f01a282400285bcf27216d475647988fb0d9a32ac8ea4ca1946a291a7f8cff12389459646581a31199440e651917513ae3c7a5fbc8f31d9a1b3469d9140a23f447c1039010a3bf241c8ef8bf72205369e48d891d1b4e45928e3d1c7119542f685e8dae9b5b232c6d688cca1b7029c86d4ef79dee32825f2cbe519413be677b8ef8995b2f9477c4c4d989a32b28b7d16f1e0148768b78a20a2e745bc50f4c6998d245ca787cf0f22e53b5649f8ed4a2e3235c8b84cb3993632ca5b4cb690d99327664e86cea43742b40605199a3321b3a834d0690da1486620686d6a42f0c8436b4db19d861912880d101153d44de5a5913698ab40f462a4fed866e3fb2643cf0b190d45865bc9160996332c46d8521587420e8c6605213a11a3c9c5215211a12a40028cfc6c7206a467c374520f8c3239f282bc6c701c6415a748c5410a7e3a42906c085185d3ade0378eb6a3d7211c42291eb1f35482e51991a296db2db45595209948e289c519520784aa3a3a902ccc118ed480e0428e0e9af301cc6bc502ba05636c28d0d1a1156148063318ab2a3ff11fc2c5847d18e233528d1d095148e468a8fec931234d47ee4928ed2a3eb47d489250fd944e28ba6e8cd1d19a942f68b790bc9d9f3b3c6e84c13982643f2628c59118a13b2e69e8caa996332c48158ecb23f334ec47851ab943a46aa8fbc4451ab9379e6d78de69c97392437e8e4a995332a48b850bba17645c28bac9f722e936066c08e1aa3eb47b449251f386220a2a5fbcd3d188a44dc81b4d339a7a34cc46651c1908e21148e08f9a9bcf34a46448c4d1bce32b45fb8cb6a3e31b6473387131cc132768628c9ca3df1a4436f51ed9bba241a699c8a51a661b228f1d1e31b6136865588ab31a4e0ea41d38da0a3d7311486a5179923624741019178a3d3089c70751df920e249488191df203d479e48d891d203e08141018dd2a3cb326455451e3a3723b2a8f0c9c30da21b4c4eb8ddf2325477e7db8d3ca3bb19a482851db914a1b2436588b91f8e46fa8ecc9df2389421642380fb108946ae8d58db4a3af475c0509084a3af379470051d59a7624928e9cde51c0147464668d3ca39f03cc83951cd988630ca699cd3d22ae34cc4654c6f844631ba8e5c93d1da94406550910106ee45528e4c8d522e1471e6ea88cca38b27d48ba51c380ea39028e0cc4321a946fe7738d3c9c87088c7214ee9946631345238cad213e32dc8328ee917ed46868d08ab2a37b3a243888e3aa37734f447e51b99a7a32ba68ac9eb13da34542e986eaa36f379c5fb51b5939a277a8d9ca2f236327d48ba8a1aa35f27ac15589eca35b232c4669037188236b28d5ca93235328bc84751a7927237428d2cd3d11fa243a8d1d09f1e2241945548ab91b5e3ff2641d031190546861d383a918653ef680786c500663ef47464f39808a027c79c4fad81da3eb275dc4731d75467e1128c76a33b00bc735519b85262fa28ccc5851b961d3c7014f219e423b7c79191979bbe2702609c7411825465684891939e3e3c8a8c8c5a12099463e30b8e909cdb1b441888e6ca0db41b436c4e119c221b1a850c6df0d2242828c6ccc11a3d462e48d820512393a8e36d85a71d454626367852920f9355e6ab850b1869461e34c8e169d0b042c74251858a5639162548e44a2ab455436c51839a3a42fa8c0cc7b0d9630d42218bfca2ff0c348274ea38cce3a8a8bec5a71a6932d645b86cb1dc632d28bdcdb71ff945e61028c32a2ef2ddc6194cb59a7a3fec8ab4c518c6e3142772c1f703e93e8e7c88d349b5b13f42828c34a1a7041c86951599236456448e4f9f92362492675c1071d093bc60908e54a0db1a44836912696db198c33286ea9fab290c7ea4ec7953e2a947634eeb9dd62fda893cf3d1d0d455e8ab912716d945768ae912722ae3bc46758f9f1b5a3e8c7728a50a2bf45748af8cb49b6b457c6da5001a2be45748005015a2ae449c80a4f23a2ba3c8a76cd157224e3bc476c4ecfa24e455c7674f01a2ba3c0268dd15d1a3536a68938da89dc3457489391571de23b8276ed12722ae3b72790d12722ae3c82658d12722ae32c2766d12722ae3b32771d1271dc540ae89391572055325e8939157192d327e8938c9e994b449c6524cb3a2be45746594d3da2ae34f2764d157224e3b2264dd157193532468ab8c9111de2412626d15f18992fde8af8bf6a2eb45745055173a2ae23b28b8d15711d545be8ae8a0ca2db3cf41f48e129a431534690516b82363a125e0ce871782398a8b4c6d106223dfa76fd15722ba449c4eb8ede9ffb457c7768ffca2cf455c8938ee31a7a316464b516584161ba25f1c44117c53b4e7698dd0a2c71b340859106a2c32ec45c88c32a2bf457c36d8afd0d522bfa8afcafd07fe2bfa8aec6d71402457450085e11405457636a82bd1405456e48a8dcea0b341643694f5387ce1b7c79e8f530eba38528acc213041e30ca8abc8e1218e238a810c90712264082799c9eb1e6627b28aace670e2e398a8a9cd691bc145465ae8c32a29f1b5c1889130a29b07ec8a5c0751bc145262c29006a28f41945545069862e41a28a2c3172279450e0a48f6ca2833b2c6d8513f8da230cc01a8d6c9fab36dc8468fd4a27b)) (q (ReplayFast.packedGroup 6 0x472c8148ac10d122a8464d8ef5195a15c42bc8a4f0da21774716929f254218d431b85d521f54a8e70a8d6b1f42316c1ac8357208548069008ab8a3a31b346ed8a27243a28cc523909f20ca2aa46da8f1715263c648468c4d14863bac5178daf14362ae45088ab11b360b6c1ac90eb1c8130864e08eef1e1e23fc4898929239640a44e589e5218a2b043688ddb144e195c60a8d35114617b42fa85f718e23b9c7c38a11186210ec8008e2d228230848e88caea3870c6c36683d72252389402190551ad2470a60dc38b07120e3c3668f8921d63d3c7208075191f323c6195043a19a410a643c931138223cc64d8ca71dde3c3c47f8ef5195a1b3469d89131252472c8148efd0db6342c5508a4f1bb6289c6d492792272469c4e5910b22de3c0c84a8f111a0e47144eb89de9a0f1b6c6858aa1149e376c513921d1466291c84f906515522ae47fe8ac11b5d36c609386cd0816102418d83051f1243ac6378e410356362403a9251239b3fcc6194cf58142089c86190591e162e5469a8619198e3e9c6218cc11866037c67a808524a133ce190804b0da20f5c71690c320b233cc78582b51a6a18646638fa7239930560a2910ea07332cc9418d950dbe1a2479e86d90db6342c1eb929715421b442ee86d7248615cc4798c9b103e329c7778f0f11fe3bd436685710af242b45478a4f1262102c20489c11bb6289c5758c7f1d7e0c6c17e83051f82492c81c91091c5238b47cd89d7181630546d48ac1253e391c93c8bcf08ea3c740a288fb193a36c47b988b9114624546e789070c8e162c64b890f1a0e34548af8c87142217dc69a4cb3a5061b7c34486d1248615cc36683d70db22a3c63f8cb3183630dc23a843b1b123dcc7168b950b164a8c7124c1b8db21b4494186df0bba1b5c92185730d9a06a41eb8a8f19663a4c5088d950d121b6c6859297154224c44e088f31936207c6538eef1e1e23fc77a8cad0ae215e45278aeb1582306c21e84d311463f4447d89151b9e472c81492a098374a0c36f86890ae61b3440f86d115d631fc1eb8e2d253e306c31b90fb0bae345c9498e24a547174c2eb90faa17b313488590bca543376c51389d713c63bec9058ca71fa227e48028f331a2a469c31b91d51f82405461a8c431f35482e68d920a9d270b3c16b824119cb3e0474c4cb3a506365436f86890db6342c1eb929715421b442ee86d7248615cc479881f194e3bbc78788ff0d9a34ec2b88579215a293c498840b081227046ed8aeb18fe3afc18d82fd060a3f0481c8e2913ae302c560929f179e30dc23a8f1d193a36247b988b9120e2e54120858b11824a3c5088d1524f20e3c47d8f9b121e459c65950398db6049c21e8ec51f9a40e48078ce500f63a4c6218c3316ba03cc5af8d0920e64a64374529f958217747e08aa1138223cc64d8ca71dde3c3c47f8ef5195a1b3469d8a4f0da2376c5138e291c5a275c6058c150b7616f46838c871a6a3f642fb89071422244c49491cb2052278c77d8d1b1e0642547888f19189a3bac6d78ab91552419484f8a47146645cc4fc90051ade469c62191391f364a766d49278a5272e54949529b87fa480c8cf819703114a661fe905ca52f2eac5cf928e989f1a346274d2b8d3e34aa8a9d1530d994a5689c91a69c771b3437490eb043238ea949c0491b114a465c58e40a51f1b6c0938e56976b1b6c5ca8b97053e395c74c8bb51f114a367858d34a5172e5471152899a162ad2943cc3319764a16021829ea507103436b510d828a4432940c3571cb549460a79250a4ff3584723527d84f609fc807527b8422083461952799fa231648e450bda17a3baa93bc0e71cf949d65608daea4e7047c82e527180ea39d2937cda504c149b66368e02a117422c64e4ff1851a27ac7f84ba7973e2e9c62f4b6f80ea2dba935d265228149a68568e72a4cf3c2c62f5265a02a32ba838c8fb20e2469a7e8ced123923f448b85263973e2e9c7125261999a4132902c6c724b2481292fc6d90226358c5c88e5ea4bb1b1c92c918ca4b73c2c3025259973e2e9c14f50e98d8e038487452578db6047c1c78c5aa49f07e49275253824e07cc9298ce0a40348045585255973e35a2929c0431ad1480e363814f029a30bc6fc9202a4a30534617524f8226358a7a8c0491ea1493684e84731e9a31c2925c3bd07720d748758d62a493147c2b99242a48f38543ae8e129bdb1b1c0708deca48b45cc5198a47213e41946da8aa915263c5c8468f19148631345178eeb143636bc8e28ab913be2ac455989cd074e0ea47cd902aa4873a543a28e1aa483249476a520b9e0645cc9054ed7995e44948d390af13c627e48b98a33148e427c8328db515522a4c78b908d1e32290c6268a2f1dd6286c6d791c51572277c8d089cd1dae450291fc037062239c291ed10b22e548ee0b78c769b8f371c36e52398d8a207c897523793f245ba91ad1411bba2fda6fec6c9043637f2919cfe1188235ba918cfe11f7242428ecc6d313ae377c8ec4ecf998e140c6384ff584363fd265bc5751c3534ce363882f1a6531366268cb6a3e70f1c8f951ed9da647b476751f3806e47ca8c7c459231d48be5218c8aa3ef1b2c2c291f6a45b42bc4f14f999ede3e62675c14719d546f68de86cca1a7051c8694f9f93ae1b4c4e6910313be27046ef91c4a3bf477c7cf50d5908e4354422522b89f2) (ReplayFast.packedGroup 6 0x40144ef916f1e0642547dd869f0bba3f044518ac11bb6289c32b864b153e2acc7888f19189a3bac6d78ab91552419484f8a47146645cc90e8a11238a0b646b7924f19662ffa7ddd0bf1f76347411e8eb9185d3eee5478ddb144e2704451902d1e1e23fc4898929239640a464d8ef3195a275c4f18efb200a45bc78190951a6a42fc3098d1d1d7230bc1208a112002207c8a08fbb195d42067498a111a363c0c65390951fa244e48d389cb200a277c8b98a33148e427c8328db5152642345218a2f143647144f589ed210241fc63285d921d636847898f19189a3bac6d78ab915522a7c32b8d35198e310c5ff8fe1215a452a7ddd1c1202949be9378fbaa49f493c36651cd8d9a42147cd924b2211321e40f8ddb144e1b3469d88f3194a3bbc78788ff122624a48e590291fa244e48d389cb2216326c7798cad13ca3bec8b78f03212a3e6c6839015043232bc69691411e22440c774cf19243a3ba2659cddb144e1b3469d88f3194a3bbc78788ff122624a48e590291fa244e48d389cb2216326c7798cad13ca3bec8b78f03212a42b48e88d07235e47144eb89de9b4b347475a4b9f8d9a42b46838bab173e08f41c38c2f00de3ad40ea8de09a0f207c6ed8a270d9a34ec4798ca51dde3c3c47f89131252472c8148fd12272469c4e5910b19363bcc65689e51df645bc78190951f3640546579141220648745198a47213e41946da8a93211a290c5178a1b14220b6c6c8cb5716d136c636c92a3218e4a0c36f851f0d9a44ac29486d7081610241eb86db252e049c6d88cdd1f422e5492b8c5b18de0d641c5835720e63e246b1831b061607ec74990551f7639f412986191b220bd26d8c3d70db24a8c86392830dbe147c366912b0a52241c5478a4f0bba1b5c49889c11bb6289c5758db1194e341c94186df0dae4a8c28f86cd07ae329c36c90c7225614a44838a8f149e24c44e08ddb144e2bac6d28e93220d341e70b91c314223a4c36c824105b20f5c36d8c15252e4a0c36f851f0d9a431c368840b0bba3afc18d830524964424723925119723474040860b217e30cc6048c3f1a0a331c21d8bfea20f28448e14da59e7a431c94186df0a3e1b348958529120e2a3c2ee86d71262102c4e08ddb144e2bac1eb8ebf06420c6c182882f249632948e18e471422053c12085f7185e182c935cd1d197136c61eb86d92546431c94186df0a3e1b348958529120e2a3c52786d7126227046ed8a2715d642b440f8ca71b62329c1eb929715421b6c94186df0a52241c28f90c70db22a3c36b8931081610244e08ddb144e2bac190831b105e2b0460a91c31146284416c86cd1a7623cc6538eef1e1e23fc4898929239640a464d8ef3195a2a3c6ed8a27249644247cd8da924f244e48d389cb2216279477d916f1e0642548e8926b220536c67498a1123871b3469d88f31dde3c3c47f89131252472c81486db1a162a8464d8ef3195a2b0460a88a31fa244e48d391a39396442c4f291731df628cc8b78f0923454806947835918354a8e1eb92830da21b645478a4f0dbe177436b8931081610244e08ddb144e2bac63f92430ae615e42b886cd11e6329c69d8c9b1dde3c3c47f8ef5195a4a8c34f92471b2a31843448ac10c86190464e90c5120e372c7b989131172162c49488c11a2a472c93c902922723bf48d389cb221645bc781909518422a7c90091c513ae277a900c573215a376c513921d23a228cc6248a4721f6427c8328aa91e2e3c646268eeb240236ba951c6d125061b7c36b92430ae61b3440f85710af242b41eb86d9151e102c20486db252e049c951863323861a8c66e8fa10d361a744838b9524ae316c7028f9b06b20d5c60d8db1179641cc6d282db220e06a47494da5926227044798c9b194e3bbc78788ff1dea32b43688d150d9a34ec4898929239640a477e86db1a162a8452786df0bba376c5138aeb07ae28447dd8d1b1b4a3c0c16290951e22341c417804b044e028489880df010a0b0a683c9310d9a34ec4798ca71dde3c3c47f89131252472c81486db1b5249e489c91a71396442c6839103228232bc80a8c151145470e1eb92970db64a0c36f85dd0dae490c2b986cd215a102c20486d91c2a31842f68d351e164a3c1ac838f2386306a951c6db024e4a0c36f85dd248615cc36690ad0db231fc95186db024e0f5c94b86d125061b7c36b92430ae61b3440f85710af242b436c8a8f15d63cf43448cb30d4633747d0869d120e2e5492b8c5b1c0a34547cd83591b62321c417804b044e028466080df010a020c92891cd1eb532ce1eb92970db61b4494186df0bba1b5c92185730d9a31fc659882f00960c84679843d19e932ce94186df0d121b6436d8d0b07ae4a5c55086d10bba1b5c49889c1248615cc4798c9b103e329c7778f0f11fe3bd465686cd1a7615c42bc8a8f149e376c5138aeb196644ac81c8e93142238b45e78bd108ea3c7464e8f7311722b0460a89d7120e162c46088a31226345493c8ee7125223ec8e5890f2052457c95091051a7938b636c86d125061b7c2ee86d7248615cc3668cb3225640e47498a111b2a1a2436d8d0b07ae4a5c5508931138223cc64d881f194e3bbc78788ff1dea32b42b88579151e293c5758c7f158230544518fd111f624546e791cb205238b421e92a09c5b27042b988f3103e329c7778f0f11fe3f4447d89151b9e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c19a86d8a5471b144e092830dbe177436c92a3176a1a7c8539258976b4a8c5da86d8a4b320c465286c7044e012c1eb86d70812102c0508321126243a470892591a3e415c902811d01ce03943668d6902263c241f88357253640d2784ceef1e1e324447988ff1dea32b43668d3b1a3a468452786d7151e1b7c34f85dd1bb6289c575924f218e06a40f181e11b2a3a4c4838ac1221a284448988a312523f448e591392052469c4e5910b13ca45cc77d8a331a363c245239095213e41947898f19189a3bac6d78ab915522a7c6b991090cae3f746768608a14f1b7c28f90a6a537065c72a528b8db6049c363822700960f5c204840b01420c8468f92052516039c94d9256976b1b6c09386c7044e012c1eb86d70812102c05083211a3e481407280e724ae2ed494d52a38da24a0c36f85dd0dae102c20486d91382376c5138aeb18fe0f5c52792a31ac249fc336866b0e7a053c0a2814d1582228c6d890c70a3e14b429785290d9a241c900869f1a5e1a7c4518a4f1262177436b8ddb144e3cf492791ff1d2628449314d2f9c2e190466690c51e9a34bc49886cd1a7640b478788f311fe244c49491cb205232447798cad13ae278c77d869f151e1b5c6ed8a271d7e0c8418d82fd060a20bc6528fd12272469c802916f1e06425465c8247174e28440bd816d200222e446591411dce46e265cccb9023a044c0fc925f07e20d5c8e84cb9903e2a3c6ed8a270d9a34ec8168f0f11e623fc4898929239640a46488ef3195a275c4f18efb194a3f4489c91a7200a45bc78190951f36405465791412002284416c8241190e30bc54f8cb90cae460a697ce93142234bc30b8c7124c6162c31b8c4303f2401c85990ad17c637842e18d6a9a5f14b48628d2f1a6a170c78590b0a4034a0c36f8db10a52241c28f92a3151e0f5c93f814d149e1b5c49886d91382376c5138aeb24020f5c94b8aa125061b7c6d88529120e147c86392a324fe05144518ac1151e293c36b89310816102436c89c11bb6289c575832106360bf4182882f194a470c50882d9249e321a900ce931422329c8e14ff1a4a2391a858d0b11ef1474672a924d832e3a2e0ca86e8a4c7498c54789310d9a34ec8168f0f11e623fc4898929239640a46488ef3195a275c4f18efb1a363c0c84a8f9b241a20bc6528fd12272469c8009141195e207c80a526ba11a46cc521520d8096089c05090c319822e5490680dea3ff3cf492786cd1a76228c8168f0f11e623fc4898929239640a46488ef3195a275c4f18efb151e376c5138ebf06420c6c1828fc1105e32947e89139234e272c80289df22de3c0c84a91ff048217dc617926b19a947fe5089173200228cc8a08a47195e427c8328db5152642345218a2f1436471483f8f331fc248cc87580751f9237846498d3d215a3aa47738fdb117136c61eb86d1254649fc0a288a3029a053c335866d1ac24a0c36f85dd0dae24c420584090db227045759243215a15cc2b8881f1b621a7c9238d950d12190c32090c51ee6162c8ff8c7121f6367431a8e8b19aa49342df84891ed233326d8c6cd0db6049c6d88c6106ae3e8482e4db18db6049c1eb9297194e1b345608a8f149e17746ed8a2722123e6c6d8929715421b6c8168f0f11e623fc6538fd111f624546e791cb2052324477a8cad1bb6289c190831b105e40548ea91a71396442c4f28efb22de3c0c84a91d11fe248026d8ce931422470c48386a31b6207946c48b9521d936c66d881d903ee07ec0fe90ed18b6381483986e91e160c2c82a920f1a6936c63668de11c7a01bc1ac8c2f172a4a3a951ca4f0da24a0c36f85dd0dae24c420584090db227046ed8a2715d60f5c54792a3218e147c29785290d9a23cc4838d3b2256326c7798cad1b621a7c4eb908125061b7c9518db10db2431c28f86cd225614a452786d707ae49bc94186d10dbe177436b8ac11e7a1a7c36c90c70a3e1b348958529120e0f5c5478931081610244e08aeb1d7e0c8418d830105fa0c14417924b24be391c0a78145114632cc45190c70a3e1b3492f882f0a52241c547893113821b440938b9f1a0e1a7c28f86cd04321c0c7c48e5f207a38ac21d8d05187a42e46d28c2e9a0f341c5d5823d1cbe30bc81e806f1f9a38aa683c8a3105e241c49889c11a0d32ce54f8cb3190e2eac11e8e5f185e40f40378eb51c56347421d8cd71a0949be749926311e6241c3668d3b25061b5c4988ac114220f5c36c8a8f1bb6289c4e0910d114640b478788ff122624a48e5902919363bcc65689d713c63bec68d8f03212a2bac40f8ca71fa244e48d39001228232bc79e924f1f3649bc56086d907ae30544e092830dbe1b5c49886cd1a76241c47988a3205a3c3c47f89131252472c81486d91e7a493c64d8ef3195a0f5c547840b1bb6289c5758ca7239a3f4489c91a71396442c4f291731df628cc8b78f09148e425484f90651b6a2a4c8468a43145e286c8819141195e321402580a1044e1a7c2ee8cc101be020c6198c3f19e93216451882f103e4052937d015105e430c5ca926f1909420670b8ccd1582443461b843b114640b478788ff122624a48e5902913c63bec84089c10d9a34ec47988a3205a3c3c47f89131252472c8148c9b1de632b44eb89e31df62b0434f8a8f0da2177436b8ddb144e3afc190831b06020bf4182882f194a3f4489c91a71396) (ReplayFast.packedGroup 6 0x3c6485f8c4d09163bac4178daf194a2ae47738aa91a7a4194657909f2282291c4e6923d1465336e363804b044e3ce48338c2f010a34940718cc11ad2493c66d852918c13a7e1eb86cd218e358c6b480431d3e01bc741821d0dae431c92786cd03f632ec0fe8d3f06360c7c71d4e9f985e3d4436b4f019e0632bc84a8f009fe306ac7f84f8583f23e128dec907153e24c41248a110d9a34ec4798ddb144e37848de8d63215a228c1ac8e03205a2ac4636858b0b0a07d445c8c5711823a7c8e492951fa942ce7e4910521653a7e69a8e9f1d3a30746384fd5a05a3c3c47f89131252326c77991cb1dee42bc77e8d1b1e0642547888f0b13ae430c4f1882f13f232948b98ee7146634f45238caf213e450483289cd1552476455c8a1b1ffa28bc7ea4c6f9a3a02046698cbb1866010c933504d953e1b7c2ee869f214e1b340378c390db2092450888f3193634ec3948245151e377c6ed8a2715d631fc23a881f199a329c6fd8e171b2a3bbc4838f3d0aba34147878ef324be41342d48d3911fe3e6c489892923963bdc637831103f635a489f8c3f006a17142e38f63198d31be8de88a31fa244e48d390af1dfa346c781909518de121c4eb882f13c64054657914115824002637d0bf18de23cc6538eef1e1e23fc4898929239642bc6ed8a27237a358c4518359202a2b045588caf1e22450478c89cd217931be241882e9ef34a0c36f85dd25161a7c95190a70d9a3d4436c823f1b1244ac617806f18723e04188824507ae049c2058f790816049c94186df0bba4a2c34f92a3214e1b347a886d9047e36248958c2f00de3e04188824507ae3cf463792830dbe1774945869f2546429c36686d9047e3d446c4840b048a4734394925f225630bc61c8f81062209245088c7f07ae11d46668dfb1b2a1574682904d1efa1b342058a4f00de0f5c1fe837906e63eac8518ebf1c4a0a9415184091c75428e5478ddb144e1b3469d890711e6207c6538eef1e1e23fc489892919363bcc49891cb1dee377c4518fd12272469c8578efd1a363c0c84a86df0d3e2bac85c8483105e40546579141139a279456090009efb3df475f8e9908122d948514f7d86221a7c2ee90b91a3a3df40fd8d69227e30fc01a85c50b8e3d8c7e24c6fa02e408c33d8c6f1d7e3a642048b651dca35c48514c6fa5464a0c94586df0bba1a7c85386d9048a1b3411f8f511b1244ac7c08c2f00de408c80b872924be102c093831118de497490281fb1ad2317c89f8c3f006a0dd42e285c71f8a49a47d58bfea4bb4a0c36f92a32516405c36c82450bba1a7c85386cd18fe4134682925d03f635a462f913f006a3c2c7b49269176a42fa7bcd2471c2e14b42948641199a195c88690c51a6a10247bc8529024e1b341eb927d1d7e3a646b88b651dc949f629690c50a52049c366806f0d3e31bc85f81f91a3a34227bcd25d03f207ec0fe8d69223e44fc61f8043006a10ec6638d1724d22ffc75f90070b8a42fc2448f789ae30ff41bc8d70a40b1a7c7be925d1a3a42e292ecde124ba07ca637d017024e1b34037869f07ae0ff41bc8c5f1bc231bc85690b91c06347463681f498df1b340378de11a12086410e8081202231bc6194c5f87ae07ec6b48cbb0086317a637c04318bd34266f081f524bb42b46369006a0471b346b28de1204635a2851cf7d173307f46b4911f008634fa7b1cf6317fd4a2e94586d6a52f324c715528ba5464a2c36d9297066a1b62945c6d90db63d44363822700960c84708808525162e648515297a5061b7c92492830dbe4a8c36c8249142208fc1eb92971ea20c4492e86db024e17746ed8a2715d61b346c48d090d9a08fc7a88d89225630bc03783d7252e1b6c2058311024e177479e924f227e02040fd8de11ac642b410c821d06b2490c947905d0cf23c2c1fe8d35202218646378f609a132a3c684905d07fe385429489071262270c1eb8a4f194e470a684c6cd06b20e3c1ab8d631f0b07ec89f4c6f816a3ac275ac1fb1ac53b961118ee4a4bb4a8c13c925d0db63ad419a86d89d6b4a0c36f86d724921b34205840925463d4413f827b04f209f436d812707ae4a5c36c823f1b1244ac6178f8100de49a492185291d6a3a645b28c6f07fa41847c283711a120d7c9024d098d9a493c72f900f1ce608640da8cbf02d634227c2c6db251e0e3c1ab8f8498df1b6c62d8c6f20e649f292ec6c71e721b5c363822700961b6c09383d701420c84708925d053e02145ca9251185e06241a38b8f170e41740f08ebc989f18c46275205a01e39cc10c81b7197e05ac72a8d099a121ba482fc0ef01ea30ca75ac6cd00de102c20486db024e0f5c75f831b06023ad468e8c8707fe417c85f83571e164a3a643c6db18b631bc7c44f85a52e1b34947928706b207ec7c28d931d61417e366806f0db6049c75f83011d6a347485f8f0b251e417c1ac81d51ac52ed62449006a5471b1494186df0bba4a8c7618bb50d3e385c79e86d91b2a431c850924f0d9a0d3c6b181fb1fc20d245588335153e0cfc547901b120e2b045cc89c115d61b5c204840b1f02275c4988e9391e6326c3668d3b1de632b477f8a4f249e376c5138ca71dde3c3c47f89131252472c81489e313f245bc78190951e223c646268eeb1b5e2ae45549065213e291c519917314220b3c16b824722423a4c89888a3063620bc6434bb5a546)) (q (ReplayFast.packedGroup 6 0x4a0c36c8de51b16490c85691cd08ea11cc69583011d7945368a6814d029e32f450886db0816473436686c51bb6289c4988ca7149e379457586d907ae36245cd928f151e0e341c791c3138210247849286a29b0ebc17f8a8f22aa470c4e0914d227b0e3c65d913d1ae53c2663580ed20e53af636d81270816053c36286cd07ae3fac9288d8900de3ae46f081cd03aa37045ab830b062a321a695c6df199a34aa93ed01524522ed26d3c6c5029a053c6ec8a11151e1b6c6858aa111e6329c0a288a31fa223ec4878eef1e1e23fc48a8dcf19363bd449891cb1dee293c3668e99075e1024205831106162b048aa89c1071240a46d38925234e2ed65138ddb23453da63668cbb223e447262fc6c718ee342466052058216358a92ec10b185d35c61cd83a12069428e5c28e61170e2dfc0c450efa1de3a1a667c0e501ce33047e1c1131d0e39841d18fdca0b342cc6b14d099a1241625c2cb8f170a062286fcccd21bd31e663c8fc3199d3df6089820f1c81473620686d69aaf347475f8d569a7f34fc684cba11c45334e84e8cd29aaf3f043058c110c2a18446ab8c709ec70f5c7b18b3b0092342285ec6c5043648827b1c6df218e362470a825919b9307668d8f029d3b0c6c68b529587760a946e24bf58cde43ea88fc2a1054e447a706ce0d17e948f608e8c32a41b0ff481a4d098dbe431c6c48e151ee6053c63685851a9d42ce6b482ad21d546f60a28f4503112e666078c2e989f15e4627528d8c3234d2828c61919a9447e93d911e9f3f47147cf91af18ca45648a04df3844e37ca73dc50d1cf53a0e3668ab115660d2c1d386691d062e4c744821d03f635a4696905100860c7c30b928d2251497e6538fd0a0871b348569042a0474274246848b19a53f567e491051aaa18d47e24c1b871a0d441aa8c1a9c6713cc71952998db6049c4238845210e3ddc07b8d732531457e1fe8e58a13b3c2c861517d998e45f461a525584ae30ca6c1d0111b0638e27cbc6df0a3e1a449234b6f9ad22dbc6194e9f86ba0d6c6b14e93986e34126a9cfc91a7934ae34f8d94a4b301d48ee512b835244aa826cc2f1b1244aa951c6df1bf6190c32090c5202d4a0e94186df0bba4a8c6c584bf209a1b1c0258bc524b23b0c8538d951c2e1b648638f3d069e089c3668d2b242e354a92cc6c5209a1b1c02592a3097e362c1138ce10db60f5c82292830db21ca44e086df0bba2f1485392589aa707ec6a94bc5844e353a852c6df0a524292826d2a309864a0c36f904d1a0a30f45e28e930db20914394833f069a0d241a786c50a3e1b3486383d71d3e358c1528f971ad141566b480f521d53a4e5e292a31b16418436c4bc5a5061b7c8268529120e147c36692a30986341461e8931218e2b0457589c10dae2f1436c8335067e0d341a4834f0812102c54f8d2b15622a3c0fc81fb13ae3f843628f811d252f1694186df0dae4a8c826851f0d9a431c1eb9045178a102c36c83b906ba0d6c69581f903f643ac82a831b1a7e389402192549a57358c362504da546362c94186df209a34ac83086d8a09b4a0c36f8d2b25061b7c36889c1254612fc45c84c10986362c3a683d7208a49fc62786d9151e0d4c1ae835b07ae4434451902d1e1e324455886df12622b042ee8ddb144e2bac6538fd11dce240477a904d0d3e491c8538d950d121b344798641199a23ec86289151b9e3dcc6a38f870afe162c48385f50bf23454487909d1a6a284431a8a4f0cae35544eb8a9f1a7a457a826cca70d8a1b7c2ee8ddb144e2bac36d8127251e417478583ff1a6a429c70a85f714223ecc4838a4f238534ae7618d2b1b293de636d812720b93ece0f281d91ac54a8e95186c4a1072ac455990830cc63ecc7e04cdb9e1642fa7f8d251185e0124670528b833230ca951d2a325061b7c2ee83d725161a7c85386d90d9a0914394823f1fe23b0c19f834d06920d3c6ca90c7249e358c0fd8d6919763e5c74f4ff1a5464a0c94586d9047e1ca412286df0bba1a7c85386cd07ae3fc48958cdb0dae4a0c36f85dd25161a7c95190a70d9a3d4436c823f1b1244ac617806f1f0224c41888729048a23cc5478ddb144e2bac1eb8a4f1ef22a7c8269017120e3f54951928325161b7c2ee869f214e1b6412286cd047e3d446c4912b1f0230bc0378931149e3de48269023202e3d341888a8f1bbe2bac1eb8f3d0d1a1a2433d925f1d7e18d431b8e990812102c5b28d55173246f292fd28325164a8c36c87290dbe177434f90a70d9a08fc7a88d891e7a497c122912b1f0230bc0378931149e3de482690230cf61a3480b8f4d151e377c57583d71f8231bc75c90b3237a07ec6b48cbb00860c0468b4fd59c2e1904560910d1bd2228c204840b1faa3afc74c8b651a1209245088ddf1a7640b478788ff122624a464d8ef31262472c77b89d71dfe346c78190951ea209141eb811d02ea05a40b9920d1172232c68b882f11820a9c65291c9237e3b5a684cb991a113f56205840925061b7c2ee928b0d3e4a8c85386cd202e241c36c8245047e3d446c4806f151e377c57583d71f8242cc7ea81f903fa35a488f8c6f00863ae41808d169fab40b4498824914221b3469d88f31bc242b47018585117223048e49139234e3f54558835906ae358a7eacddb144e40b478788ff122624a464d8ef323963bdc8578efd1a363c0c84a8f111faa) (ReplayFast.packedGroup 6 0x3cf49278a8f153e1b345758ac1176a270c4e090790b8a344c0fd8e3f252d45366f286cd0db24a0c8a68bbd0d8a0f5c8e6914d0d8e1b7c6f2804b0bba1b3494c869f0642089c7078d1d213a182436c83bf218627044798c9b106232947778f0f11fe3bd41e088a31fa223ec48a8dcf1df20ef41dc8a4f151e376c5b58a271a3e44ac57592831c0e415c49891a1239640a46678a9f158248a4294852f120e44e48d391a3142217dc6ec915f1c2d48a64e088f3194a3bbc78788ff11463f4447d89151b9e472c8148c9b1dea3be45758e150bee207c50890152452468a5dec6c522aa1b1c02583211a3e2ef45d28cc102260e741d18e8707ea102c81a4bbd8642012c1eb829f177a2ebc66083a30812102c81a515f986e3332667c40b04ae40d41f88ccea5331b1c190804b044e2dac68f86d907ae1b6c205812725320964901915f1bd14a6636d928f053e2d7c6b9515f87720ef436286db0d8e415c81a8d7322bd38a66058e289f6747342ee86dea29b23cc64d86cd239a1b7c36c928307ae11d423986c5149e329c7778f0f11fe3bd48a68fb3218e14a4296855f0aba34144838fff126234ec489892923963bdc94c8ccd21e649fc4eb8ac1221a418445189c11fa240a489c89e3234e3bec80289cb22de277c80288a315d61b7c5138d391bb61a7c8c886170c2637d47818a8f1c2e42542fb8a1122e640045199141148e32bc84f8d3d20ca3b9c6da88b915263f6c8468d8d148641ec8d950f38d9a44ac61e86df0da20efc1888f511b8a30bc69c82a10812102c037869f0c323e146f08e1721e63cf475c8f68a533473436f8fb3126214a4483855d0abe431c8a6881f0d8a379457586d91bb6289c3668d3b11e6329c7778f0f11fe244c49491cb20c2270481483d7221a228c7e89139234e272c8858c9b1dea3bdc4f28efb22de3c0c72383b90db6102c20492991582049c6858aa12256293c54791c3212a2844788830f07ee3c649278c4d1dd636bc55c8aa920ca427c5238a33243a440c8a08caf202a20bc02583212262089c6ec82cb19c206247f98e6b1f4e13dc62a90249f6711cc23a91cd1a561b1436689311a7645344798c9b103e329c7778f0f11fe3bd45278de5239a2bac36c928307ae1b6c5508d0b0816049c5138ddb151e3ecc48389131252472c77b8ac1221a391c83088a308120ee44e08fd12532470c81491391422469c18783f700f6272c88589e51df645bc78190951e223c646268eeb1b5e2ae45549065213e291c519921d220645046579015105e012c8988227214606241658f5d1f4e35cc94d8c329f67473436f85dd0db6102c36c8d0b15421b14498914d11e6326c40f8ca71dde3c3c47f8ef5149e2bac1eb90a50d463cf4560910d1c8e41844518409077227047e89299195a23ec48a8dcf239640a47d98f0b1fb234d424385f7105e284493e4fb3a51e43b41aa8fb2a29b1b1423984750d9a473436f86d92506453436883bf0622371463182a11b06431c294852d1a0a3ffc61e8d6924a201bc6f08219043a43cc8088ccd0d3e34e470b86191e7a3ae46c24d83a29a1b4494186c50db20efc6e282a30622362c23984751bca1b348e69243215a34ac36d840b22aa0e2c89e8c6b01da10246c14eb981023ac2808c2a30db6102c093901107fa321a8a6c8f3194e3bbc78788ff028a228c7e888fb122a373c64d8ef51262472c77b8d8b029a053c52786c508e611d46f286cd239a2bac36f86d9229a431c294852d0aba34144838fff187a168469d913924a2289c8d38ddb215e3ae465e8b6514222de4666869f1a7249845478ac11c2e275c30b86131bea3cf44f1924f1df6401468d91731e0628cc84a8a472002427c8a09065195e36d469e8a931dce423445c8a4302ea05e47ed8a2f03ea286c0fd8fe1238a277c4e589c120f217146c64b79829a053c65e8a11239a1b7c6828c3d24a22d9494186cd0d8a14a46ed806f144e241c8638931194e293c57586d907ae1b6c20581271dca0c04943821d075e0bfc547915523863e2483989c1054639f489e8b79197e07bc0bb8371053d3ae649888f3103e329c7778f0f11fe05144518fd111f624546e791cb239a1b7c8a68529120e44e48d390af25061b343628ddb144e11d46828c3d24a234ec2968fff218e326c77a8ef7149e11cc6f28aeb0db23adc75c882f1a3a369c666869f19ae34e45478ac11c2e275c23d85f713c6211c5088efb202a346c7804da78d9a1b1448383d71d7a102c10c821d1b4e1b6c0938ebf0636321c7c483ff19b6395a943c6db024e0f5c17f86db0d9a37845ab81fb1ad235cc94dc2571cad45364988d8b029a053c6538a4f0d8a11cc23a8de50d9a473457586d925060f5c92190ad144e376c8a691cd0dbe4a0c36686c50bba362c92190ad029a053c5278de515d61b641eb92a3214a1b6c79e812725361b6c3668ebf1fb23c2c87681e503b23784037925106023faa94dcdd914224a6c9438d8903ca2e6c7565287a50e20bc02584871fb23c2c89452878d8a493c56086db0816342c5478aa10d9a23cc40f8ca71dde3c3c47f814511463f4447d89151b9e326c77a893123963bdc1eb83af08120bfc8aa8389071a4a645b7901516862d5c8ea806f234e49448578b9b176a4a1c4e0529b829e1b347f592511b1201bc75c81d71bc145364838d2b0db63af465e8a11229a))) (q (q (ReplayFast.packedGroup 6 0x23cc8168f0f11fe244c49491cb0db20efc4e09029239a1b7c6b08c4f19363bcc77b92531b2a2a3c2c288b90cae1904321858b0afe2bac1eb8a272046376c2ee882f248e34d465286890bee17c47e88d15142244e477e91a71a36293c7819095184142fe630904522aa44246b28375071a0e2c5b78c8f00860ab485f4f6392621b348e69253254634ec4798c9b120e3bcc36c912b229a2bac36f928307ae431c0d58f7318da15fc2c2858b11723fc47f58b9b1fda289c81185eb19ba28446ed8f63105e2a3c3468689194a2b048868fd51a2a228c6348fd11dce23fc81091391a7a472c8d38caf1dee42bc8a08a4f1dfa273468d89e51e064842929d2530d8942fe18d829ea4a71b6436d833507ae494c72386cd0db6049c20586d9229a473436f9017066a102485f90c717963e84643830b22560f5c66e82591f0234249298e99208a49440378b65250e07b4936d0ad24d9494e36c86db066a1b3489583d7239a1b7c5e58cdd04b23e04093840b229a405c20490bf218e3e84643830b1c0a41748358d09120e24c46ed8a2715d60efc92989c1151e293c74c82cb194e441a5e5c6d90db60cd41eb8bcb1c8e2f2c8e686df217e431c68486d90d9a102469d88f31936453480b89071de624c436d83350bba102c8958d0b15422bac94183d71ac20efc1e083b91382228c656902d149e3c3c47f89131252472c8148a8f250a0ee486386db066a1b341eb8feb17364a3c1c6835106aa416471252859f024a147858d3524be44e48d38ac1176a28446ac85f70be6376470b8c37009239ac6828ec51c514a1636d86cd251e0e341a883551ac635a485992849bc70abc6f152538d9a0e2c1a88355191e358c18590b320aa39f25e5d1cd0dbe42fc8638d090db21b34204914d202e241c49886db066a17746ed8127081644ac575928307ae053c1d78a8f22aa0e2c6478bcb061641cc92986db07ae3fac5cd90e31c4a20bc1518ca51382470a929cf81185e3a640378b6524a60e341c490b3176e0ab47588d72a4a739f430c9253008605dc8b081f4a4a734d4785829ea17f45348e686df0d9a405c36c86db066a049c895928307ae3dcc6368585217e3e8466e906b04b23e047f881ab03da494c5b28d8b1aca3af285fd14d0d9a3dcc2c28c6d0db210248e686df202e241c49886db066a376c2058aeb25060f5c54790bf239a1b7c36c86db066a177470a8a8f0d121a343668c611a76453480b890711e60f5c88688a3205a3c3c47f89131252326c779893123963bdc5608f730b0a22e42c5857f18da10246ed8a27024e102c8958d0b15422bac1df83b90da2270468a90291dfa0ebc6708043009601244178ca51fa23b9c89c91a71396442c8b78f0323863fc46c4806f1b820ff471d8c491aaa34f46579141220648745198a471e1a3c4478c8c4d1dd636bc55c8aa920ca293c84f50bfa08a45547238d65217e329c7f591c305fe0c1c4e08f092279470e36d8a2707ae3fb45088a4f238542fe0a786db066a1b348958f811fe2362475e806f250d342636c86cd081245348e686df202e1b6c19a812708160f5c75f831b1a12431c64383ff07fa323c9478f0b051a095c85f8d1d1dca1ba47ee8c4b033a35a465f816b1c8d342618d86d90d9a102436d833508164a0c1eb8d0900860124148928f1f1235cc10c8fb91b120c047f54d09a5061b6c36c83350d9a44ac68483031fd63e02684d14d1ee631b42c28ce10d9a45348e686df202e362c6b286d90db60cd494183011d79323e3668389071a0e3c7c490eb1e9e08647dc8c8ea29b1b348e686df0db24a0c1eb8de5229a3b0c19e83350e661b6c684914d239a1b6419a86db0dbe0f5c689882f090e120c6694d138d9a453476191cd0db20cd436d8dfb1a76241c479881f194e3bbc78788ff122624a464d8ef30d8a24c48e58ef7149e11cc23a8a9f067a2bac36f8d13008601246f78d8900de289c6ed85dd0d3e34ac5478e170abe15746828f3d1a7216a430b86130be217dc7528eb514222b0482488a31fa244e48d390af176a270c4e090791bbe17144eb8efd17fe346c86a8f03202a425476b4d098d8e012c190822716d6383c90185dd0d3e021470b8def1e7a3fcc6848c3302262e1473250498d9a04548244d1782263902689cd130d9a453476191cd0db20cd436d8dfb1a76241c479881f194e3bbc78788ff122624a464d8ef30d8a24c48e58ef7149e11cc23a8a9f1bca2bac36f83d70bba1a7c6958a8f1c2e431c2af855d1a0a3cf469c85a90c2e184c2f885f71d4a28448948eb51582345c7a88def076a01bc85e88a31fa244e48d390af176a270c83c85c51bee36347ed8d429a2f34e430986cd1a7623cc6538eef1e1e23fc489892919363bcc8e58ef7138240a468b8bb51742469c8e0929d22713ad63668ab115660d2c75a91dc9a271b348a68ec3239a1b6419a86db1bf634ec48388f3103e329c7778f0f11fe244c4948c9b1de61b1449891cb1dee293c2398475153e2bac36f92831d7e0c6c5138ddb0bba1a7c6958fc1151e385c863855f0aba341479e90b91a7211dc2fb8847142236a493c9139234e42bc68983350db61b345588ab324b23a0a689cd13051a27ac4eb8efd13c6346c5608f03176a42544e0900123e6450445192649a273b0c8e686df0bba1b6419a86db0d3e385c69c85f7142216a42f88ea5218e) (ReplayFast.packedGroup 6 0x4a8c49883d70db245346278d65221a228c8168f0f0dbe497c48090212396241c89c91a7215e34ec4798c9b1de63bdc2058e47029e2b042978a4f0bba431c9419155208a3d3489e8a9f22562bac8d7855b0b0a162c81188b9105e3294773906d14220c3c1fb807b197a3a1c173903d0c3234e469a8d051f2210ec7c092511c563aa46ec8da30cda355a8d7c9d71396277c8e69253151e376c51389e31df640148b78f03212a44f454f86cd0db210248a68aeb1d6646bc8568ab31b360e9c1d483a52462471490e8a33148e427c8328db5152642345218a2f1436284418783f700f62da471d804316b63a72836ca8f1bb6289c4eb89e31df640148b78f03212a2ed48009141195e34f47e991051b4135968e686df0bba376c513914d0d9a494c95183d7189e41147a6913d153e24c469d88f31936241c77986d9225610249418f732486372c6b292470b16408c2bc88b90d1241b47238fd51a2a20bc40f88a3029e102c634925f194a440c47f902122723b9c4e091cb234e34f477b90af195e3bf48a089cd221627948b78f030d9a34ec47986df0bba491c83688a3194a3b9c69e8caf228227341888ac118c245545478ddb144e2bac4eb91d9243a28cc5238f0d1f46376c5138f870bf2284452790009f473e8c5279245142201ec65e8de105ce447c8a29160989f473492986df0d3e473436f8c4f0a5e3d8c36c83bf13821b3492992a3126234ec48388f30782228c8168f0f11fe244c49491cb2052326c7798cad227a2a7c8a68aeb07ae289c6ed85dd151e293c4eb89e31df62b047cf86cd15622acc1a88355074e19a46b18d69187e010c66390b51f893e7e92f9139234e272c8028bb5235e277c8b78a110b0a408c78183f7117220bc84a924f194a3c447738f19189a3bac6d78ab91552419484f8a47146648747cf91c5195e354c91951af93ae278c77d8a8f0dbe17746ed8a270d9a2bac4e59005176a277c8b78a111e060fdc84a924f1e223c646268eeb1b5e2ae45549065213e291c519921d238a46bc6328b6f215a3acc2618f6b199a34e42fb8e16a16b34d475f90b4989f1b641df89c1239a494c9518931120e0f0445186df1ac2313c8a683d71ee6440e36f8ac1151e161445c858b0afe1b3469d88f3205a3c3c47f89131252472c8148c9b1de632b451390231bb617744179247194a1a247e88ee71faa345489c8d3d1dfa469c65789cb2282442c881916f243a3c0c5198a471e1a376c5758a4f13ae427c78f90651e4646aa7b1d1cd24a61b7c34f8f62991f40f48214f63a29a473492990c71ee61b641df89c112620f0445186df1ac2313c89e8a9f25060f5c36f90c715822a3c2c288b90b1615fc36692a31a76241c479902d1e1e23fc4898929239640a464d8ef3195a2bac51390231bb617744179247194a1a247e88ee71faa345489c8d3d1dfa469c65789cb2282442c4f2910322de48747818a33148e3c347d18f87103e17e44eb8a11149e49127d1d0c70dbe17749238ddb144e2b045758d2b186e293c6c4900114220adc2fb8fa2a27b1b3436c840925060f5c205913d239a494c36f869f239a494c94186d90d9a4a8c7b18127081610241eb8c8f0db20efc4e086cd239a494c95189311a76241c47983c1114640b478788ff122624a48e5902919363bcc65683b90dbe42fc2978f63081644ac204914d07ae289c6ed85dd151e293c4eb89e31df60ebc5b88f33098612fc7b58ccd19c234e470b804b0bee20bc92f8a11194a44e468d91a71e0642546fa4f3387ae1b648e6914d24a61b34204912b08163d8c36f90bf0a5e0efc1dc83c111462dc41d78ac1149e473492986df0bba376c51386d90782228c1df89c107724a8c20586cd126244ac204914d15d64a0c1eb881f1e66284418783f71fda01ec7c090510b0a380c8568e9b1bc235ec12b90549af71b3403d83f7061e35ec74d8de1183638ec5dd8bb91cd24152828cf8100f60c3c6708ff10092368c15d8dd91a3a0b9c75f9050991f45541ba8389071a0dcc1c58c8f0636388c7128e4702ee42cc0f9513d8da20efc1888f51208a37141519155071644f47c48c8f00ea03b48638d8924863fac183921a96e3270449886cd254634ec48388f3205a3c3c47f89131252472c8148c9b1de632b44eb89e31df6293c5478ddb144e089c4178ca51fa244e48d3900522de3c0c84a8df5103e2a3c36f8a4f1bb6289c4e089310d9a4a8c69d890711e640b478788ff122624a48e5902919363bcc65689d713c63bec113882f194a3f4489c91a7200a45bc781909518da17745758e03215a2b045b88ca51fa244e48d386cd1a7623cc1fe81cf1eee378480a807b243d2dc65b88f0b04b2095c69a8f810c26470480a8caf228236448004b71824e306c1c34df58dbe17746ed8a2715d6130c25f8f6b199a2b0445c8d391c2e3b9c6fa85f71a7a487a6c8ca11061e0fdc03d924f1b21487e657921e9837306c5b8831b0086388a799ca8f0d9a34ec48388f3205a3c3c47f89131252472c8148c9b1de632b44eb89e31df6346c7819095024e329c7e89139234e272c802900113be45cc8a08a33195e291c84f90651b6a2a4c8468a43145e286c8e289eb235e3ccc85991c103e640541bc90c3105d30869278b6ea17f1b348e6925325463d8c20589310db2241c204914d0dbe4a0c1eb8f73221a228c85f86cd1a76)) (q (ReplayFast.packedGroup 6 0x9647114bc59bb6284a82ec6db20ba30ca662c52d19894a26367851f1e693cb68fa91a69d8f46dc7638f2d25123222939c6db186635cc9394d4f84860a2a774c22721d144965bf8b871ca538165b08cf0981701dc746527f8db20f0488bd1170db13f460a28f750d95379e1eb910c9c7b1b3410b8e3c9a4b0f5c692500d87aa40327ccc4ab1f312dbe10d8d6916de043c6b14d778db204546bb4ec7953e2a545528ec71576379a6f9c6cb07ae012c6f94e458a36391293cceef0d9622e446092789f6323ec81089151f613ece27b81990d9534968e6910d0d9131de36483c1022a3d140a28e4aa26f09241734dc19ae63bc66198d691de147d66538eef1182472447e8ec923ea4752670c347068a3e027fecdaf1ff937262068d94a3db3b348f64f7b920e40aa5b6cb6d156147a6363808523d1392e72586c8a47705c491d4fa180de4122888d111185d485e36388311c0e3b8a8a8c6d9066a35cc7d5528b88e63dca826cdef2099308661086cc9fa70ac462550379196233481b86c91be21b2c7e9928a9c9f14a470e4e519ca2393c8a84ff59fea1b227fbc6c904363fda929c2b921b93b4e40f86c50d8e20c47038bf6a3ab329c77788c123923b9c69e91d511e61b347668d3b1da547368e686df24a6485c76185dd2141485e8e686df24a6485c2ee8f96a42f1b6c8e686df24a61b641eb86c5242e494c7d091cd0dbe3dec2b98d469ef71b6436d91cd24a61b7c7d085dd214e0ffc92b851f1ef622e46e48d0b154215cc57583d7120e3d5409390ed19c2289c83582590086012c024828f13ae376c6e08c33105e27ac6c48ca5126223c47778ac120c2326c78788c1149e270454788ff24f23bd481088fb195a472c4878eff2052278c4fc916f1e0642547888f19189a3bac6d78ab91552419484f8a47146648748e289df1396469c49291371235485e363804b044e485c2ee90a707fe495c63b80a10dad31de36386db16d631dc0718cc120bb35cc12b8e5a99bb3dac9244fa18d8a379436d92530ae6473436f86d907ae049c2ee90a71f42337492b906b20ba3c2c12c8d250db63ecc09383d7239a1b7c92985dd214e3e8483586d924ae3e6c66e90a11bb6289c4838de51a162a8428f8aeb08e61d1436b8a4f103e2b048868a8f194e24c49248f3511463bbc6c58f6b1fa23c3c93f8db30812302c48090211922270477a8ef9239640a4702804b051e275c41789eb1dfe278c80a89f9224a45bc8d38f03139642544ef8f11238a3ba2702c3d71b66270440f8ca7221a228c7e886db0816293c0938fa120ba0e2c83592571f3638146858aa11a9e2f147ab8223105e0c2c18d9073202a3a6489291fd14220b541658e6f1cfa3b146f14d258d8e012c1138cc121d2347c6928d73237a3afc68e8085187e33dc9288cc724fe2f1425f8c789f67473436f92530d223ecc85252538dae1b1492991cd0dbe1b1c11383210096384436692990d3e17741eb80a118ee039c36c928318be2f041eb92530d8e089c190804b0d9a1b641dc8733014231dc07380e508124a0c62f840b233e0fc47e14bc1822602140fc8bc11d860cf46f78d951c2e480c86d90c71e7a38f25e0c1130d8e0284204915517820e74205919ea5331b6436380a10db60cd494c51fd958247f45da52538d8a494c8e686df0d3e473436f92a31d86365429790c70d9a494c6fd89311a7623cc64d89071de61b6419a8a9f229a2bac5138ddb0bba385c5478a4f1e7a1a3434489d7158244e43668f4b189e412289cc8a3205a497c7878901204244e48e591a7200a177486385f71a723a4c19f833d1f0237bc6ec8da31d7e3742802ca11200a177475a8fc10c2e3d3469c8f6a9f833ad45eb8fc10c6e420a802cef7215e278c77d90052415313e0378deea547494c8e686df0d3e1b348e69253254634ec4798c9b120e3bcc4988c4f138632b43688ddf250645a4451902d1e1e23fc4898929239640a477e83110db20efc6e282a318c64a547a8913d153e44ac2048aeb144e497c6ed9139151e469c4e5910b22de3c0c81190c71582102c7dc86d106221b341fb807b209e32f417382ef1c753ee65088fb922e628cc5238f0d1e223c646268eeb1b5e2ae455490651916290c51791d91435408e6ed8a270d9a473492992a31a7623cc64d89071de624c462789c3195a1b446ef928322d2228c8168f0f11fe244c49491cb20523bf41eb86df24be44e48d389cb221645bc7818a8f0bba1b641df9045062245345758f732486372c63092470b16408c2bc88b91b0a2b04344882f103e3f548438edd1dbe3b648ba8a1d243a28d45178a4714863c3464590651b6a2a4c68c89d71dc13ee636691a11a5a08647dc4c4fa39a494c36f869f07ae313c822913d153e1b348e69253254624c469d88f31936241c77986d92256453457586df2506289c6ed85dd151e45546b290c713ae293c560910d1c8e228c0a7902d24be3c3c48090212272472c8d38ef7215e278c77d900522de3c0c84a91af13820c448008a1107ee01ec65e924f05ce2ec430c8d351f223e049288dd91b463afc6375001a00a293c5478ddb144e24c447986cd22e640045199141148e32bc84f906515523c5c78c8c4d1dd636bc55c8ab3074e0ea47cd906d0b0a408c45c882f103e459a836c3111d6642b440f9015105e02846c390e1234146be36691cd24a6) (ReplayFast.packedGroup 6 0x6ec0678fe920c63a648288c2f172e3a1a699c6c90436207c65388a51a663b9c45b8dfd0372488436b4bcb91e223fc77a8be523963ec465390baa423229436388311c0e207c80a4b5b9dea2d6a6c8cbe51fd6472a90fcbb91836486a806cec3199a403290dd1cb17c92d6e5ad8be49fd724048104ef3920e34ec77950b3994a3bba734c6d5197a4a0a5dcc90111fa456a6e9c931195a374c6488c1b23f23bd447f88f3194e42ec3678519207e49e26e9cf0f194e3bba68cc9071a7634628c5d18b229a44146e94bbb88d61a9c87f4dc5848a37128fcc90719223bd477991f911fd306e64889011de94156680901a9af71b1c4188e071b5141466f786d89beb33040634f338db60cd49184b719ed6443436450bf9e7a0fa489c4fe5a39a3f925aacb55186546ae8569242a46b131c6e54ecd9d9a48d26bcc2bb1af138be71786c8a3d31b1c19091e89d8f1ccc7638dee9e4739f436e4f7b9756397a6cdcd9b0da530b62be8c2ca46b48d47bd4ec78da2092483451e98d8e012c8f44fa19f421b32694cb911ac53f5e36c8a8f15263f5c6d78d291d8e313266fc53719bd2d666328b589ab73c9c6ad4c6597563a1a6a9ce7d1f2d3f166368f729d030bcc7404d378bb634da85ac40b0dad311e6f28eb2a1f71b247ed84bf0ae63f7c61a843d19be407e6c6903d1ac23a1a84dc6c520ce330403b909a9f3b0f040a28de8a0df044c6b4906ea05745048158f9d203d488e5098f2724453a3e36384450b0a3822940d2811d1d30967e386ca98c70f546314b5f899637a25aacb5516be347a78fc5eb0dbd45d68ba89d71e3d4a0e36a83172505314e365804b07b6314a614cd4d185d30ae6a28f8ca17b1b1403790bc985b30b46158c29184a13c487d8c469aff1b3410d8d7e9f3f333436f4ce38db209241df833521de338c65d91449ec7379470051618dbe1774853511f93ae1b4c77d8eff232e40a2922c0e30082037a7d1cde70db1440e0718033018d3a7636588b71be231ba5adcfb1239532d665a8cae96d32ed461951bfa37e3e2a918c6db04ae0e347e150f1a1e21b3277dcefb13ae278a707c1dd03c6383a6cdc04b07ae388a6abcca71dcd38ae02583211c2141b636e83c71c8d314e365812718a53c5e7c086c4a3bf477c8d34c6f91824722705c5310a8e382a6f1cde30dad400636683f7249d46be25f84cb221e1b226b2c149221d3b861e986d29a631b3c2c28d309a33244c4944db59196233428085070dd534f67738d3c9dbb14a470f4da39b461b7a690cc351a423f56232854a9b0b1b4c4eb8fe11dfd382670486c6a1e3044c878501fa27647aa6e9d13b1ba6407a8eccf3d07d2491a827c5731e6e458a7dcc19b0dd1408e2f48f86a2173cf41f38e12a27b3d4c36d4f418da20c5c01b8f40a52b1b541f782ef1d01481e11e9206a06b2f7c5ed8be10d4e45f28b5c10522d5409e08590269cef39dc1ca83992069375646688cb123624748c585591ba935f636290ad0ae635f4739500da01a1b6a8edcca723b5337666e86ce98c70cd46f44ce7877e339a77ec8b918d249e4480915b204223f480b91da9e63103436b4e518d8a1b245a18b47006639447984fe982923fa28b4d2430d8d482e365844309e6330a823d0470da5485690a9034a10737fc61f8f8a9bfb1b240a28dfc9e9b0c3c6054fc19e7a0f9c8524eb59e7a0f8c70f4c95848e32547404dd18d8a0334050900ea2af431c8ab4da38d3e42a43a88e1c9d274234911d2231489455e1f28e1c9f5f431c28f8fae9abf1b641e08d5e98171b146608c0b1865402636583d520113ebe366821b1f5d3fbe7f78c2e996b329c65a4dbf87ee36fa80ad01522ae1b228fac3ff0d521b6a86acbdf17ba381c86a86c698c30fa463086de98d331a44658f0f205a2294451871f1199475636a861905ed33de67b86c49a87350c36551eda3da47527cccbcf1f313fc67f886ca992f325c8fa50df979e437a888d25122213cb664b8f2c9a4b349436e50059bc61b5a627c6cf0afe4a2a806d00d0db93ba677486c69bcf379c36e510da21a1b72924d2490d9d48fe91f86c4a4434884362518fa31e1b5265bccb70d9d384e36f8e1f0eb6384a8ded1bd0d9d44e634386de998b131c662512b867e44aa921d2430d9d3ade0d58eb69f173e2c51d4e539ca649e2854d0a90dbd35065e88bd50dbe1a7c6a0514d968e2d0c81b52a3969a2d2481b4e49a15a2d5a5acce5f16b23922872d0e50d9d2ed67128b551c45322e6458a43148a376c5098f249c9f393c36f51bf988637fa65accb5237d491e92386dea29345243674e178d8a2d5c610517b956a2bac8bd4fc38db6396c38d8e56a1830bbc860519f83f2062c72a4f8b947a42247c54bc188161b5a69ec81f0d8a20bc3638d3d202a232c4668fc91f6647aa6c7c6c7088a11d46c74fe5828a1b225accb591fc94a0e36a82491e85473e81e8e40a187430c3695073a0e6473c0768d72a1870f5c86152998d8e0c840258b6a98f31b6419a8f8919f133de36a830f00e248f47468e7f16ee2ea2797c0e11e5d48f636a830f00e23a9a6dfc0791d11350e6a18dbf008648f28dece030e9e38026f1c30f226149e693c90ba9d8b3cf41f68e1e9ca747246f890ba9d5b132c36751bf916e1b2c36488a31be246fa87ad0f51d5944968928e41171a2e0c7294e7d881a1b5a8fec6d307a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36bc7754f2b9e562ada64ccc991e2541e664c8aaaa0cb41947894ea5a0ca2aaa8e4ca3514913c1e5198f069deb28cc5244cab99563bd2648cc911de9326e64d8ef49e332bac78c4eed95d63bb2775caeb1dd5426e59d909a9ab3157c6ac4b758b0a2dd2837cb4520dd32fe65f86ce9dcf3b9c36f5055a0aa1b7a915c61124554a0e94186de9a27344c3675105a20a1b728d3d1a70d993e665e98f989d933b447644e59881a1b7a77ecefd0db13fe67fc86daa07f40fc36750159da24052813c339204d437e5e990dea20f441c3694ed1994e3b4292dd25b1cb13f267e48f2c9b5336a48e44cd38c3a47026a1cd1b1e093d3e7a78d429a27162c74b525ba3ea496c7e14d4f8542353a7bbcf77072a3e6a718c6c9087a38c28dfcbd9237d41a6368824920d13ff673e8aeb15823ff27bbcf9b07323dda779cc911dea3bcc4788c68997f3dbc6e54ee58bba354a87cc81f242d44161df8c629f933f2488290f89e9b2d2c5a48b430d8a02847a64e6d806e0f2c11f8e6c9d7b243c7688ebd23753c265a68b4b1fc12f665eb8bd91add31265a18b451fc13e7636e83d5066a3e7287cd0f9206d3af695191eaa50b4a144874e218dbe1a7c71051c3881a4a3c74b50e39d963742714d17514352f364608bcc9ab335047b550598cd63632947c51f0dbd3fa64838fe8a50b3b4462c91baa08f1b441539046a4f346ec93c4df98d8e37e48f48c2e9dab284c91251b9a38a487294cd2990da549e6483890f24f246e476a5107a45a45ca943ca3b05e228f28c5d119231637428d3c907234d321e4e58c869f7328ec51e91bf05e20bac7dc4fe9a3763fa2684d1bb1d952ee647d8bb8990f34f48fc51a791e2389c8d34dfd8dbe3ffc7cb4ee7999a37ea8dcc8f12371469e8d3918b2231322636e833b1bcd46de8db8ac1191141463648c2f22863fda5aac6cb1fca314a89bc3f7226d455636c8d7322a945c645b86cb1df63b8c8b84dd78d9613cc6eb4b6b96d62d528f1c9071a76478a8b9d225200645ca838cd3b20e1418e3378eaa9fd3243c6e8d1a7244334ec88c508da07a38ba6bdc6cd11e635ea6adcd5b21193c5e8fa90749e671b6c1e98f32a4e31b1407092709e77442488d4f75a41645f2911c2bd0dad348e2b990429953272c6544ecfa0623b3a5bacc6d0b022dd469151dba3b61b52651c9cd19453e0e367851f1f05356e6ad9222a37b47347a586c8a5232e449484caf995e46e484391c69d5b054475686ca9adf35bc3688ddf0da53f867f086d2a4231b7c2f3901a99771b446198cbb208d42ee6538e9d1149411e18890469a6737c491391b8a23b44743664d918d9a28ec7c582c9223b07e488e4e53a17e3e8277dc8b71df547e68b989d713bd4366363832120ad371636882a11b893f3e10083a31f9d46063658585097e46028b8d1bb1ff63b426b3c6c5061e359a8aac6d9066a45527d1cec31f4549de8d080eb1a592ec65d89276994f329c8e4917121b2355a8d3c8f10d9a44648d38ddd120e46e281fc519207d411e01a8f60a5331b1c19086c70da61b2c94c90469af73b2c69d9118a3b70c3c7a14bcda392316465252839a02368a5f8d1b918b232ba672cce50dad487e36683f721a13fe61a282591ff144b636d83d31f8540367b986c89d9f012c6ae522b8c2a48ac76751f78d9613248fb51678d9e1b2c25f8e03099e3aaa7f5d1cb223d37ae6f58fda9e6347b481052779b722ebc93b4c1b9aae46e277ece5f0e52398293cc9071a762ee64879240994b32948e4917121b2489a77dd0b3118245c474e88a5244d309676891bb114a37c461288a296b7326c5ad521b995647b477a9021243536a68598da8a2e727ec8b9521d93f648728b7c9fb22dd42be8578efa9a7b42bc4f25029a0523bea654d02913c93b564938ed4a34f249c8d34c6998d223fa5e5cc69120132466348c909e1f3c3c47f51ed9e1e2402655cf0f1921405680a8caa995f40546574ed1a02a23f2653cca71da13bbe6538eee994b32947684c95992a1b5264bcc9723d93e665ea8f98a46b48d43674f9d9f3a1b72631cc630db938ae71586c69acb359436e504fa15a413a813c1a9204d3cbe79786c49b7f36fc36650df8a56437a6bcc0ab1af1445688a86dea2af3b0c8ab4d519aa224c436786d7179622e463486cb195234f45e58931117231a43658e0717722f2c6548d5112621b3c28f86dd117231a436592491b16130c65392791dfa306c2398be51e62472c7f586d91a060efc63186da977320c4652927918362f948e58bb9103e459a69ec6c7105e492465284c324f23bf460d89011bca11cc69e8be51146472c8068fb111e2402c36a912d214134f645c8c69105e329469e9279243d35465e586cf0bd624c428f88b918d232a42b98d5117e217742f38cdd1062329493c8c1b12022f948e58fb111e24a0c36c4d51995235445e68d009dfb22e46349279183624c477e921a9a7b329c69e4ca9917231a46548c1b12622f948e591db17712f2e367851f179612fc6538eef1e1e24c440f9249207e35ec8fc8e531b212f2e49888a5205a3c3c6488bcb1a66329c85d4d338dba22948168f0f1262306c5f291cb1fd62ee469986cf1bca48442c086c9078e00dc28f91bd1eea3a5c79d853f0dae379428f8f17187a408c7b74d33a4221b2410d83c7006e34cc36b8311244248fc85e8dd10372) (ReplayFast.packedGroup 6 0x48dc781516fa2de3c0a782d16f1e093b46768915aa37746ec8ad5175a2ea4872910d175143947168e28a1c9d2b42b474a4f219e421b4a6fec4c91bf9343668686c8984b30949104c3f987e1b62690c5191a413bc677886de995f32bc60d4e399c723e126bdcc251af52eae5d586d6a0df2d34837513f9c7244fa627cc4f0dbd3c4e78986dea30f461c36f4bf197e232d2736ce6d0da130966d48c249d9736a445c8ee3184a1b2c7658c59202941b68a1906ca2cb232c46691651b31472636f86910a3a46f28b8d1711dc647226f5c4f109ea37aa6d4cda92175306e36588b918353f1e45b8ede9af735ec7e3906098373f1c60d4dfd898e46bc6fe86daa35f0f4c8d7519f823a467a8e1cfed1aca30ba689c6cb044e35e46f98ff098933c246244e939da2243a5e2d08f178a3a4a848cdd522812f665ec8dfe9a431a9c25785811a41472648791de9d273c9c74950fda1fa47228cfc10f233d352e3378d4aa4f7327c8f14cd999b231c2624cc4924f64242627c52f0bd238725d5c30d197a3a62743c6d907923a1c72f8bab073a30ca778cd051a55421e84390149fa706747e94fb3969a3ecc77851138db20efc8aa506191e6228c80a86cd1a7644628dfcc49237d38f636681f71c7944de65e91369e2717748545059a0b21b728bfd17f0da138e636883bf048a0a8471c50939b8e37a25fed03117f936fe6df86cca0b30f4c8874b5d96ba39325e9cbd30a56340a80fd01f1c5d343668690590dd5461e3449186a2b323cc36691931e1231247f09159212545ce91291731e1231248ac91189d9f31b476750e3916e438c3655093a10e3b7a911cd3b2481438e36488a31be2306a6dfc1fb1b7d45ee55c917aa0f32a5483c5221a442438c7fd9014a1773bbc85d51bd8dbe1a8c2ee8e14a2f741948bd51e98dbe1a8c6809114a28b0a9c8a24d758d8e20c47039014987f37fc61f8a3b21120b1c6ba504184b2395a635d00f18d64102644c485105d3a2e7458ca699a70bb46694e598dbe1a6c8b050d98d8e028486c508da3e242347304dc3877e370a745cc5918dd3ee67dc8c3f1d1536a66528c591b51432636e90c91cb232242ee8d5299131b7436b840d0dbd396686486dd0dae1b6436a830f1cb2147c34f86d319121b6436b86d312621b741eb90c90daa396434f851f061e284c8f48ac1149e2a3c2b991bd0572488c15b82bb144e494420584090602424c9248f131ebe491c76186410c863e8c25f8f6b208a241c347868b20c2431445189d7117211a47c39113189e0ee436889c11a26470c7aa8ef31c16207c29c8cad1a2a343c4788d57194e247477f8c691f62469c68d91cb190e272c78389df212a471450d8a2f1dea427c60c864b0cae2acc6294c199a6a181460c8c95091a11fc6aa8b6d1e9e20bc423915d20ca423c7eb51bd8dba1b5c72c91e9219246f43208d310bd23372698c6d90dae43248f486dd0daa396428f8573237a275c51386d31f46228c6f1882f0c82190c8628d311172489c6528d131d8642cc49883d70d3e0c3c5098ac1149e2a3c2068ee91e263d7c9238cdd1eaa3d1c6f490611e62486c347868b08d23e1c8898d610da227048e58d151c16150c29c8d111d4e447c89191a706a6346c91289cb1562277c8e28a1b1b5e2a7c32c864f2012195c7188d351cf63512644c6c91f4632240a283c11e96379c204840b067e0cf46f790dd22163394038923d06363444123834f1c9643047a24fd79d4a3f5a8dec6dd0dae43248f48e590a3e424e34f86dd081a350484985e919b9424e36e840d1c3947a636e86d70db21b1c05086d323d2424c69291bd1bdd424e36386d701421b4c190804b1a3e039407382271c56347486486dd07ae427436c86d5061e486472c8de3216a147c34f840924460adc84990dd1ea6182490185731d863e8c6f48d611fba0bc494c8c5f097e4a248518fcf09c20b340f08d8d1f9a45ac86d8df8a21b0b3c169927f19793c4e36f901724923c4c23986411ab1424e36e86d70d8e1b2484986d9078205140508dd9067e04248868e4b19f20f3c90a923a98a72a7c6d7511785a20b3488b52319e2a41946858a9e9d4b2a4c75250c98dba1b6436d8f9d0d92432436a91cd0da53ba66c59242a1931b5c36c86db1f3a228c81686c90ae6342c36e83d5066a2a845278a8f21921b4c8e68a1312623ba42058409248613046c590450772103426184bf20c2396491888b918a627045138d01105e329491391ed195632b47ab918b1bba351c82a8f13214a207c604868f0d16275c7ec86370c6a11ec6aa884723763cb4764915b1396490469e91f913be40a47ca916f213e3c0c8a3909515723c547fe518b8dba1b6c36986d70db20cd420584091f3a1b2477490c90ae6490c6c583d5208a0ee425f92311eae24c483089c1114640b4629882f194a47b46558cad144e47345098d0b1542293c5478f31239640a468d8f03212a3c447fe8ab9228e427c7ca8c87120e22e49138ca51fd2462c951890f1f36207c7684f5787aa28ec51e8f4f05e20bac0218f569e9f28ec51e90891d160bc41758f4e9dd31b5c36d86d90da63fb436e83d5066a1b1c05083210096378c85a82bb0812494463183b921b248c47748d1f241a49ca745ca3b147a3e2c17882eb1d153c4e2b98d4708e633726d7cf07145e425477a8f11213e3c648a38c4d1572)) (q (ReplayFast.packedGroup 6 0x381c6f1807b24a6289c7618f390db22a3c4e091a1022631dc65691cd14263e8c451881f1da235d48309223215e321c68d909520fa328c7148bd9145e427c8328f19189a3bac8ad91471d4a2a7c61f908ea0fb24c476988b9208641f279cc6d7064243240508f39200a1b345d5925302063b0c81750f5a1ea1b12806c3f70db143d687a85830a52403486486cd00f643d42c185290d463b1464790c90d9a01ec87a85830a521a8c76292111e4611cc8cf821b171a1b2423a8473199a35628cfcd592522467c3644c8f9e46490c7008d41218a323c86f500d8c82190c7d190c52019484686486cd00f62e347b99291233e1b2287ac5830a524a8c36d8aa10d8a432436688f3149e43d4856821d0436086436488a31262497c36e91cd205a284c7878b5b1f62472c5c692431dd24624239881f1172486485a8f6b1aae289c2f39211181237444eb911f1fb21b64883848708f6441468d882f108e27047669286a1eb1b1486486cd21ea0fdc36c50f58d8a4324366807b21ea07945c44b8da15a3a5a5c3cb87171943d687a86dd19c2495c36c4ce18dae1b1418786a31e161b6c86486cd00f6047c1ed85291d860db467083431d8a494c85a8e991b2a39fc18d828d05223e3420483b5075a0bc49268c4b0312088c37450f58d8a432436d811f07b643d472e8b9117163b0c366807b0a521a8c76292911d1242b410d915724861b2426184c11a0136de65286cb116e37c46db4cbba0fa1b225dccca517713d0636a824123b52e365c68e409db323cc8598f0f1df63ec445b86cb0d9a1b244518df1244e3b625e3d0611ba24a8c7cd51a5994e389c8d288f3178e355a93ad1cd116d2d76364821b00662d748074dad8c4618946d6511380ea038474d50e1a1c2444a7fac6c907823fd25d9c0a1061e3a6a897c6c71c0e44bc4188c251e5a2f1e86488b69e9300dc7a48f70a10f229484386c89a532e2c69450c9a1921b3a5dfcbbf178e2eca7b8c6c9043600dc7b84c7ba2b631ec93a51b7a36a465a5edd057156636848d0864917b534364eb9106a32f46e48cb91749f1f1b2451d8a3d1bfe186c30f8f8f087a19b468650039e06400c8b74d33916e34cc365503ba07646dc36f85eb0d9e147c36e86d121921b2c3698f410db20efc6e28d53214e42846fe86db23ea3b0c1e990750dae0c441838cbb22ba1b24736906d16ca2d9c5b18b751afa386a8aec6cf21921b2c944924922b93d0636886dd0da640ec8db86df0bd61b3c28f90c90d961b5418b86d9077e3d0412490690d9238dc25f857318ea4a249248c6d21d244fc36b82bb197a3b1c082917f1ece44f28dbd1b720752f6e5ed8bd70d8e03848748d1f18da2ff28dbc72f0dad304e01b8c129d8347947604ef59e323bd2760d15b1f7e3b0455a91b7189940ee36e903b1fae453c36f8ee50d9d453e20686d69faf1b6c36b86d106221b3c86486cb1fae1b7c369914f0d8e16145b686c9006e0f1c71a91990dae0c4436f86cf21921b2c8a786c70b0a2db436486db07a62f0428f8de51d3210241468f59225a41dc36c90731b0146663679199235e1b6277acef518993f5e20686d69d7b1b3c86488b7114a20bc9138efb0d921b2c4988ebca2bb31b48745195a12a46527a7d0d31d6e414281dd03b0db93af64838ebca07740ec36790c90d961b4c36a8de30d8e16145b686c91e821b6281dd03b0dbd2db636790c925121b2a6aad1b518a738a48cb91b098271b647398e7105ba0b6c83991f0a0b7059c818905a9ff71b547fd8c1298330454726502b98ae352292dc12124b53fee3178db49eeb1b2c25f85851ee92f667ca8bd924392ece5d986e89f533e9460952558db6316c896812124a931fe63f8fa89a671b244518d32a10f44648438ffb223142464838caf116e1b2c848902a9ff737447fd90149f1f1b2421e84f31f1e38ca6dbd2271ba12d6636c83c1022a2d647d5505da0ea4172719ce330d912da66b88cc09d2742ec45b86cb1dc63a4a75ecebd23bd2ebe5d78b689ff743548e34e939d263fec8d24caf916e489c65a90d5195d3af675e8fa5234938ce21e8e3298273edc6098daca32b427c8d34ca19bb63282673cce70db93af64178ca51d7a1b1a743ce8724294a1e71490fd145e427c62e91a7211e2f1494391949ddb09645cc51119bde450c8b54c2998524442783cf071e2a3bb46db8c4ca34f479478a8f19234e313277ad15b1dd5469e7758f2ba4ea2a3c7df4db79dd636dc5478f2a9a1f427c705d14722b5324662c8c909eab31a46484d999796324262cce8b17953e165e68bca9f67044c5a48b451ae63eca6e8cd091ba1322e5138c8aa43b3e5487e8ddb2439322e8e290fd145e322a6a4cd490d9538a66518e289e0b376c7824c1b9b6a18a46d64dd593ae3f2a63dcd0b153e3efa6cfcd9f0e7e31ea915ccc709fe48aa810ceef1b5247b48108907193e3a4c93c8dd52481487650991b0a50b36a49424bd397e2450276ccd0924453f267778da923da32ac7688ef9239640a460e8d1b147628f48448c870c423f22612c8f31849325e64b8ecd139a3b627d9cb4516923eca84dcb491672426a5e7c6df179e2f4a745ceef1d1642ea5e6cefb21662f32776cabb1dd949d655d92749b6f2aec6db515b957249d2783ca95154934f64e68d3c9e332b0478c4ec195823b0291bd2371e0d346e68d8f069e07) (ReplayFast.packedGroup 6 0x38a46508dd3215e328c6548f05120e0c4411f8e390bba34ec84282a31db63d846c48c67249e324c6b1881f246a3aa41ac8a271882422427984ef151e2ac47934d6d9ada2f2415290131db6319c6c48c931ac63aa41ac8c4a9adb1b4412486d514221b747bf86cb1be23ab481d88f3081a1b7c366821b1146406c4e18931116e31a485691891a32472c6438d5723c638a46508dd3215e328c6548f05120e0864188823f1c72177420584091a761ba46968d6d18ce00bc05a8d89103e21149278c93246a3aa45138c41211213cc2778a8f1e4d35b636e840d0da208fc81d86cd062238e49028f81077e37147b08d6d215a0ed411f8ead218e36240d892431c362d443638c6d06422dac1d18efc9adb493c6b69089151e293c786909f20ca3c646268eeb22b63a948478a27145d44fe61090c71b1230dc0178edb16a20a9489f81b31ce544fe7208075227e48546e58473221234ac36d5215847e3e0436383211a3e485477e4f27945e293c786922f211e3c9c8328ec11dbe2a84418869f22f93dfe82386d1077e3714188903b0d9a1b2410d8f7f1ee201bc0d591529e4f3c9c85b8ca1245e469c7528a9f2462342c77a4c5193ae35527f1c46319a9334636584bf2292372c66890c49a0b177436584bf0b0a34142228cc309ea45242b8857923ee367c9058c0d1fc61a7c6288cc70c6a34d43758655230d334666884ab099a35228b5c1a922d52d165a38b450d8e02848c24c0d981a1b728f0c6d10da6377c4eb89c30d9a34ec88c8fcb236223cc8f191e11bb6484a8d4ca271bb646a2833d0671be9426e3668b4b213649746c94c6b862231aa606c40d0dad33c65d68ba319e135366608c331a9a39ba730c6d907723cea73fc6c9028e2d625c4cb891cfd2d6636286c904362d626b0c6c50db202d405880e721ef43ac6f0501ba4be22dc4988d571ba138363658df3044e3fc25d4cba91a3d39f634f867118a148d63688311227d2f4e4838bd2a1533a9477a4ccd8dbe33348544c319a0a1b7a902c6cd03524812638c38d20e631aa831c6cb0c2637ac8318c7096df2dbc3664e8f9d1e30c287ac1491fe538162948467197d2dfe36681150436440c6b48b7e96a71b340fd807516fd39367268b531c09434640f8ee2a4331b3479e81151fee410c6f792189b6b3d946c4906e98371b3408a921e97d305240538be897eb1b2c5fa9180a2a31b646309150a13b431c0d6924698ff31fc84e4fab9ff23622632c6d9078204546328faa9b531b1c4188e071b5136b66d68c1b0c4e36d275ac46b198e426263fc3d70da5398e67c8e5f1cc63cf463f4b7f9bc2390479e90c71c29306e6d68c1a975334fc6604b739be21b2a73fce7f16ae2dcc5d44cd58c2218d466a4d298db21b3469481131df92ec66dc831d1761393e36f86a31c9d3b7676e86dea43301d45ac51859982010468f4bb98d9a34ec48388f321663c3c68c8bb89dbb1a8c76e4c4b89ee312a5c3c6c50dba391436685290d462e1c08791850d8e48645bf8eb521a1486690c8e4521ea1a8c2948b87230a1b1c3658f1d246a340290cd2191bca1a8c2948e45170e461436390f50d96160473e85290d46405c7e88e4f1d862e3a90cc6a30a5239145c391850d8e1b5c18790f50d961604621921908d6383435185291c8a2e1c8c286c70dae0aec15b91430a521a8c9298ec316fe405c5c74e0d9d323afc7068b7f20354616366821b00f61b5c6f19253201a3b0c9488faa970f1b5c72286cd00f643d436585290d462e1c87a86cb0d9212fc36b8e450d9a01ec2c085290d4646146f185eb1c02494c78e8cbb201a11cc24384831d86333494886051e1643da8c2d0f50d961b2425f85810a52380441790f50d961b2472284bf0d9a01ec29486a308ea48648c28de508ea11cc87a86cb0d9212fc72286cd00f61b5c1878c431d86333436d86d9071e044c1fb8cf91dfa358436890f71e1639842f585dd181a3a6473f8e33185539862948de51d8611cc23a8ccd0db61b641c790f71e1624c472288f321ea22dc63486cb21763ec48e592a31146355c6e886cd07ee044c77e89c11952398436b8409154211ac513830f216a486440f8b5b215e01ec5278c430d4618144eb8ebf08f63a644238c3f059e3b348018a13197646dc6c59286a30b461470e4b878d8e378c85a92531976403476186d917662e1c5c19291022603940738e5f1caa08347ee51858d9a1a8c6808eb5230a32ec0fc91ce9b17081c72050f78db60f4c72b90f69c8b43d43658e451b161b7470f8b7f0d8e362c6f290f50d96387c36e86d71d86303c1908dd9207e2e02722d03f0d912dfe761847308ea33345bf4d8ba1ea1b2c2c08e1f0dba1b5c7618f830d92362c87a86cb0a52391478e92351a01391687a86cb0b023e0c3648e1f08d643d436586dd1cfa3b0c29486a31c89362e3638c0f064202846ec8b81828e2e3e36486d9078204447258b8f19f12dfe6af86da9c8b160474b8e151abe14d487f86da9c3f387c73e86dc9c3f1b5c87a86cb0a521a8c9298e1f1e3a378c3634e1fa1ea1b2c70f84c723d1395e0f48e569c3f1a8c2948e1f0b02386c29d8e4523d132ee856821b19752e0e5c18b7f1c81432686486c4a24b44945c08d8b1d2943d636290c90d4614a487a86c70dba1b5c20686cd201a20c485988f31e1e32ac4988a4f25462d345a48b451886))) (q (q (ReplayFast.packedGroup 6 0x12fc5f486cb0b0a12fc61e9007099e13446618cc5088a43146188f7297d3450c6178be90d9533ee5a08b3d0d96086c1e38037228633ec67584f7205544ce6648c4f19b13d8684b8cc922723d846b691331cfa161425f920b1a6e16a466386170c2237ac75084a717ea330c60190631d6611e46164cd99de234162c284bf200e15c42bc8e7d212e332478e84451a0a330c33784ef19b23dd469a8fe30ca2461c375505b905e3c8280bccef1bf6405c78e84731f3d384636380471c212fa65f4802d20b53fd684b8cc9214e1b3436c86c50dba3ab425f8f6f1fee3fd43648c391ba637bc37e81151e7a39045ac4e399c724812752ca8f0db23a949188c7b1dd52dce5b9901aa413376c904504993ae400a781ca271e0543363668115043643348244e418d9a01d47204e93a0ae2acc8d0864d1d9f03848748ecf1a3d3ea6366807b049245148a94e71843604540e44d439bb6350a8d8ca1123613e763648f9d0db1417e185905f1ce14466364814516b146966f889071262469488c4d51926232b46a889c0a37b1b548f786cf251e24c484b91611cb246f48c7913f1ff63fa2705c6cf21921b2c2c39288a2e324c486488b722e21b2a7fdd0c90d963e947fd4c81a13e32047054ffb8daa4324365903b1ff618c47d44ed5a19222dc6ab5237945e2f12843d1b92439377641790c9116e22946ab89310d961b1475e8ddd210d3c0e78192371bb63b52705ca8f0db21b6c5508d0b1c152ee65098a271a35438e4518d56a0e3241c8384f8f9c4e3e3a78cd0c9207e1b2a935c6d5056e3d02841d233210649aa5c4d0ad171145a6874905ca207392488191689f1f24c488c4e17a15a385a734cd8917113d467a88e689c8307ec7204e43a1921b340fb8e429d4f42546874e0b9e22382a687cf111a1d382e7058eea9a1f343c7754b8997123a9a848c6c5219242427efd03b1fbe3e3a7d4cfa90da93536362809f1a99303686490ba9dd73bac6068f18a1f743ec81d4d619ac21b325d4cba90d8d31ae63586c496bb2d74362506da0da1b725b6c6c516da1b7a657ccaf21c540868108bb899c7338c3624d299a521b125c7cb8f0d892ece5d986c4a007400c3694d9f9b3e1b2a6bdcd7b18493af675e86c4a50b4a147494d419d523502944d2890dbd492692486dea31f463c81d4e919d2240ea7efcfdf2075314e62986d2a36f46dc3694d559aaa1b4a6a8c6c51aa21b7a89bc31100f644da5cdce4f179e405c75490c4989b1b746268b9b172e430c3654b978dba24c415b86d5057e47244798b970d9a1b3c6bb88a30d92329c8168f0f1f62472c5ad8a8f0db20c1c18086c519de293c17f8c4d1bb628445138b9b1be232ec40f91131b360afc36e86cf19de2e5c15b86d523921b3477e8d770d9212fc2c08e011c9e313461e8c9d090a2fe45ce4d9ba25e42bc60e90950da6275c6cd8b45220e22dc8d08f951da6427c6aa9065235242a26bbc6d9202635dc3678cef18c13fae7d88b5b1fd5313636786c50d8e0afc5cd8c3d189a431436e8d9723c22fec5fc86db1dc22e7481883011c45365e15f86dd056e1b5467790131b912e765ce82b70daa0afc36c86d31a4a160c36e846b202633bc2a58c3d218a2e5c6cb8eaf1802301c60f90cb1e7a35b47b091ef0d9a35dc3648dd71f6a3ad2865c2bf1dfa4292626c6dd0d8e31345ce82b70daa3bf415f86d30db234943658b3f0b0633bc8098e971aa638548569017219648643644c4d8d8e160c15f82b70daa2e6c5ce86db0da60f4c626903118e638247128bb51cae472472d80f10d9a3fe45a580751d622edc15b86d516962e6c5ce8b3b225a2f0c8ea82fb191a320c8e690ed0d92079471f86d89d6335a47584e5b9ae61b6272bce571cb53fe60f381eb1ff1313636d830123f936de4518db6984b1b3445b86cb1dc63092775ceeb18993bf61608f1e96d733bc0ff8bba96a323c436690c9116e3d52625c8f10d9a432445b8c68a07740ec3624eeb981a3baa75dc6df0a5e3aea668ccd10dbd341668286de9d6b3ad436f4b87970e1b7a73ece7d0dbd391672286dea0271a8c36f4bc98bba1b7a7c1cf830dbd3ebe7d786dea047408c36f5157a2ae1b7a8a4d1490dbd331666286de9e4f177436f5189a3121b7a865d0cb0dbd42e685c86dea133426436f4e199c321b7a7ffcfff0dbd405e80b86dea00f401c36f4dcd9b9a1b7a6decdbd0dbd34e669c86de9a8f351c36f4d019a021b7a754c6410dbd48d634586de9ec31a2436f4edb8bba1b7a842c5e90dbd328634786de9adb1a3436f513f8d3a1b7a6e2c52f0dbd46562f186dea3c3190c36f52238a5a1b7a8d8d1b12351374e36f852f0bca491a823c6dd208e2a3c81d86cd07d21b7c79e88f30d9e3dfc36882490daa473445b8c690d9637c450889311386374c61b81490bba228c527901b24be355c7d88d09244640a464391e120761b341f486df1e7a1b3c8ec852f199947865508a271bb6429468d8f9523c24652823c6cf0dba3dfc36882490daa4734368823f20761b3436e83111c7248147c082490daa1b2c3678ead208e0efc6e28409081a102c1d983b5227e1b7420586d1047e1b2c7568f7f20761b341888e3908120efc856821b043235b436882490daa284436e8f7f0d9637c481d88f3081a1b7c366821b1146406c4e18931116e31a485691891a32472c6438d5723c6) (ReplayFast.packedGroup 6 0x493c5d44cd5a12e11ac66a86cb19de2eec73e903520263dd46a59180a40f1b1436b86c7064243646179207189a308489881dd03c602cc67f4de18d8a1b5c36681ff240a1b1c1908de11efa07740f18cff1c22481c6604b3f8dae1b1494890d9212e1b2c3678cef1872340c26486c518722cfc59b92910d9e33bc8098f971a06385470086cd17ce3cf46c48cc31f422d7c3644bcf8d9e33bc6fd8f1d179e3aa48454ead8dba12fc26384c91d5a3ffc6a986cc96bf1b1436786cd25221b2c6778cbb1fb631146108f2723b13ab636286c907823ab45af8ff71bdd4a4636e92910da52f1e36288f3178d4a4636791cd2521481e6178c4d240d41e65138a111e56307464051759bb6289c651917522de41e28c9c9d72325481e6f79207185d464e8c98f24a5231b3c3648cef20263e8c6ca4c198d8a1b2410d83c118312d7636286c90d9a1b6408a83c104360c3c03d83f719f22d74746929118ca36ac6194d878d8a1b64364821b0622361c7a490e0a1cf404c8535087a3523a92817d02f0db1380e8568e029e07289c78190871d4d3eae36d81211f56439a783cc5d1e0d2ce63628b3716722cec607905117d21b1a6b2c3d31ac938fe36286cd022a086c71f8e41218e45b2820c3d3066a1b346bf8121071e410278dcc69205a31bc7d891cb1a7a241c5ad90af192e3c6c782920919013cbe36286cd07ee01ec7978b571a2e30ca83cd20919013ca67f68d79185d32663648df111e61b3449890e323c53c966298d5b1e4a326479490791dd53c6e8cb86d299173c846454ecb94261b547ca90fd211238a436990ab99c62702891c4bf0b0a431c7004ff1a1921b3486381ab1ee63f147f84d179ad2345a5f9cbf311e642cc78788b9179a3ec48e5912314261b5440f90ab1d96117c68d8f1b1566435c60b82f30c55346e3668d7b22e6346c7e59095243a343a888cf9519022ee48e686d29ea31b1486486cd239a3d42721c6c521921b3410c819b01e6390a7f8c5851fe13d263628f490d9140be085833f205d35fe3628d891afe01bc8888c2e9917284c6aa91b521fa356c64592749e0f3c947948f06a32b46e47824e818daa01e47404be99cde1b2c5f48c39232a3362866ce6f219936ce73786d31b66473476183351ec244ca6d9cdb3151e376c49886d3239a22dc85d8bcb097e49244798feb1dde405c79891cb13ae1b34838922d1bbe3c0c5138df1077e2cf45a0833f021641b46dd90e31422478c9128d551f2a28bc786922f1d4a293c8d44db38da6473425f8db3198e30f46828ef1186211cc6e54cc7897e492436686c51f02331c85e9142998f1b147c08a8f1bb624c436991cd116e42ec5e584bf249223cc7f58eef202e3cc48e589d70d9a41c49168ddf1e06289c69d89071be20efc18888a321c6478c8db8f951e1a331c4eb91b5103e1b4c6ef83bf005e403c527909f1d4a46a462991c514220fdc1248d4f21de33047cd905a998f30bc6c48cc70d9a0fdc65e8249226e40047338f93228a40ca663ca111aaa28bc9178ea5149e46a269bce6f19b13fd67378ff49d7739bc75d4b9b9cde2e6a664ce6f19913c9e7378f269c1739bc7054d519cde35425b5ce6f16d5478673791e0a37b39bc8de4cd19cde33425a9ce6f16a52e1e7378b869dbb39bc76e4e059cde1b3c70286de9cfb39bc73e4b7f9cde2dfa722ce6f1c89404e737901296db39bc5b64f079cde3c1a943ce6f250d472673791c89bfb39bc6fe4c4f9cde313a789ce6f1e252f3e7378bce979339bc5e4517b9cde45ea8f4ce6f23d1370e7378dc30dbd39667378e589c4339bc7104ee79cde3b9a7c1ce6f1f053ebe7378faea22b39bc88a51619cde4582811ce6f2045455e73791569c9f39bc7274d419cde35028a4ce6f2291384e7378e12a27339bc89c4cc59cde3312944ce6f2511429e73790a69a5739bc695502b9cde4922852ce6f21493e5e7378f96a48f39bc92350a19cde42828c4ce6f2311437673790dca17339bc85c50999cde4262681ce6f1a053c7e7378f1e9fff39bc7ff50079cde401a6fdce6f1bf537367378dcc9b7b39bc6de4d959cde365269cce6f1a71351e7378d469a0339bc6804ccd9cde30c2754ce6f1d513e7e7378f9ea46b39bc91a51ef9cde47ba76dce6f1db542167379084994339bc6504d6d9cde35b289fce6f227d33be7378cee9b8b39bc6e250979cde425a70ace6f1c29488e7379222a51f4a3c737ce6f0dad2f468c992369e571b545088c87241146c68d886d4a37f289c90e4e399c721b32782cf05177149d662e8f14a44323cc36689071a763e3a87cd0f90d893f1e84f8c5d23523c52919c9c124663f1c91052178d8e381c4188c9f242e49d4452521da43a46fc7ca5237a44248da78ad1e51e2a3cac7754d1ba2e6346a83cd07922b53df67be86cca46727047148a13239a1b4a649cd0d17713126366821b0d921b3c25f8219043a42b46248d631926044c71784ef2465415e82b8d689cdf103436e5171920e45c25d7cbaf1c493dee91f89c0a48b02841909244a31b1b1c190918ca4ff1b641e0927f02123dea6dbcdb70d9136e65a58b47081602841909255808e495473b8d1e97632ec41858db898cf319c73750cd99921b1471090bf219946563658be9232a2f4461c8b3f166e12fc36292491b123e8479e8ccc97d31b5c08a86dd07821b1410d86cb0b0a)) (q (ReplayFast.packedGroup 6 0x307436488a5215a3454686923f192e48244e091b1213e3b7c8f28f069e2f2f248538f971e2d367e36b86c5061e432436586c7014230cc605cc0b1bda1b246369288a19b433471086cc9d4f34347534b37a13e421a5f2ca9f1d4d3bce36d8f33208230ca753ca4f1a8648247534edd94223b7445b88f318d2346449891cb1de62f9485d9071215e2cdc6438d430d9637c436e8d9f23c6326459e83c116722fa46f781472125367e5278a111c5243f484f8c5d210d424e84986cb116e438c25f8d9f103e1b742c286c5067e051c0d4916b19d647ac62b8ee31aba32248b35087949e421a59bca111dba22dc4798c691a3224c48e58ef317ca42ec83890af0d961b744e08b371b661b5c36286cb097e1b745f490bd16820cfc0d4906d1b8e33ea6d9cc991a1a350c6d98a11153e31448d44b37942223cc76e8931217641c43658df1116e43e459b91e313ae355259bca4f1dba22dc4798c691a3224c48e58ef317ca42ec83890af1a1a350c87e909f18ba2cda6d9c3d30dae1b2c6d986dca353293c87e909f18ba46a478a4b37949e46a47524b3d967a1b2c6f8893111e622dc8f18c9917d243e27edc6c50dae1b2c03d8fdb166e2cf40d58d79057639e46ec86c7105e347475f86cf1b1e34046214fdb8dae1b1460d86c90d961b7418790b507ee01ec20486cf097e3f6c3628c1b0d921b2c36e86cf097e3b7445b8ef311e631a468c8d3b120e228c8168df118de389c9208ef7186e340486b86c7105e34cc8fd90af1eea482c50989311932207c6868bb91a4e2f842778cc318fa275c818908d24ce4702846ca4f1aaa1b246f888a3192e3c848df8d5b213e31747524fdb9b1230bc6f78e39209e48147598d6f0d8e43646b48c45048e3f6c846901f1ae2319a6b7c6c50dae11d48628d010b52310c4178de3090e120c6654d278dae1b145278d2714263324513830f1ade37fc61a8f950b4e427c69a8c5d0c3a407412489c11946464a621c6d70d8a293c69d8edd116e23cc6348d19120e306c451902d0d961b246f88c6f1c4e49047798ef71a6647ec8578f75142632646868bb9103e24c425f920b1a4e3324513830f2002310c5f085a71bfe47ac69a8f95192e187484f901d18ba09244e08edf1e49310e52786c5200234ec76e88b711e631a468c89071836228c81686cb0d9237c46378e2724823bcc77b8d3323f642bc36e8f75142634345dc881f097e482c5138fdb186a275c6618c7d236a355481891bf145e427c62e92671f363c845e28ea4a4cf1b5c3628cc907ee01ec1878247192a407469a8bad24cd3dd636b8a4f1bb633243658c1b0d9237c451388a30dba22dc76e8907097e3dd44988c99151e310c277881f1a7a31f44eb8db3236a46dc80189c1237e42548ac909f246e3a9286bc6c50dae293c76e88b71de623cc6348d191a76241c60d88a3205a1b2c3648df118de389c9208ef70dba1b3c1908047097e32648d28d3d215e39145a58f09048e435c4eb8d3f151e46d41d591011e05391636b86c5008e0c3c3678c37199201ec79790ad1c36431c66690010b5246346a68d3505e63e9a76ec6c50dae1b3c67786dd167e1b5418786d91dba3b0c75491e11c8a3c64366807b07ee31347b98de5218a1b1c6bc86d3216a0c8467886d70d8e0c84366840907ae012c82692511c8e39ac7078d1f07723582678c6cb231232ec8218f2f0216091c617901d008e33c2626c6c50dae31347a04e458d8a1b5c76e91e11d523b0c36c8b3f14261b5436786dd19de24c480986c9183643243698e450d9640142578f1f056e0aec1838fc1248e2eec36b86c5149e1b2460d8c0d114a40b48f686dd056e0aec8a18e7111e23ec48e5881f219222dc6cc8d51078237a46e386d320b22a7c204830f216a289c3658109222e49fc7258dbd19f23a347cd8f5d13823f9c7518fad198240a48d6882f1bba30744eb8ecd220e4a1a5ddcb990d8e43145dd85351d2d401636b86c50d9e1b7436c86c907823b748f08ea91d862cfc36a830f19de404c8028fa30d8e1b2c8628d471fa232fc7028de9187243fc90f86c50dae1b5480286c71e821b342999022a43f487c0848c2f19ca3e048cd521f8d8a1b2490f8533204539c636286c900f63fdc5ac8d8903f639c260dcc1b0d893b763678edd0dae1b1459f86d922421b2479e86d5061e1b3c677901321ba3c647b98c4f0d9a37947a18e6f1ab13d0e03d8f431c36344412390ad20863a6c5ab811322ed44863628f3d0daa1b3c67790132242432436986cb24a61b1c5dd85371f32432436586cf19de3c748f452538d8a1b5c9299004967f1b6436986c50dae425c59f8dc725221b2c25786cf0dba33bc8098d5307660ec470a8d411d5a35b47fa8cd519fa3aac8e986c721b240c45af83211c1d43de87b86cc9d5b1b1436486cd043604548ec8b5316b12cfe369909725221b2c3678cef167e3ab461c8f1d1a053ab684b86cb0d9e3ab45e74b3f8dae1b1436792910d961b7459f8ead116e20c47c28efb0d8e0c840508e07212e2a3c2578cef1262404c6fd8f971c2a386c70086cd11e63cf440f90ad16b63ec461291cb215e3b9c52786c51e7a1b346ed8a270d9612bc61b8be71aba275c3248653245a2acc54f9003212a3c44775915b228e427c9048d0d142201ec2fc8dd9208639bc70c4ee79dce2fbc2a581ff240a378490380471c1e) (ReplayFast.packedGroup 6 0x1b7495186d920761b545e49179202633bc89686c519de1b1c95186db0dba40ec36a8b55197645e2896d0a70d8a1b5c36d83d3225a1b5c36286c7014243640f281dd22d144b68098f3321b23184610503ba54645e436e903b0dae1b1436380a1064244b482b86db1bc60adc689830f08161b645ae83f71e5e481485682191e5246240238d791a3e46341fe80e71fba4422896c6d70d8a102403d86db0816095c8968e77176208645d94d798dae1b143638321014210246f182b71af21b6c1e98db90dae1b1436386db08160c8405090d9169249547d54db99b7230bc6c4812520d6415c8254db98d8a1b5c36d86c70142011c6dc918ca0771b1436b928f20761b1c8bc86dd25461b6c6f182b71a263c7c19090d90db20fdc79991af209a367c36490751f6615cc8fa8e2f0a8a3852951c6d70d8a45e436e88312166207c6d491ed19561b1c19080a11c0e436449892a30daa284c6f182b71e3e289c66490db21924a3c6a891150d9622dc923900d0db243e42a0904d0d92228c705903f251212fc6f88ed1120e3fa4636857d17b6472c85790e9149e2a3c86488b70d96228c7ef8cb1183a42546868f95213e41947528eeb211e456c51791471c5242ac54f50db8dba1b1c95186d522f2436c89784bf1be21b1452786dd1262207c6d48831216647b44798fb123962d6c9518a130daa45e43638e070db22a3c60d9061215e38ac45b8ed319264252769c6c50dae293c40f86c71c0e24c441892a30daa1b6460d9061114645e41fb8da9216647b44798fb12396289c6f18a131a7643647698d0d170e427c76790c719de36444838c9718a628bc8478ea49d9f1b5c52786c522f234ec36e893125461b5447986d91836228c40f8da9106242cc8f68fb123961b1c703906114263b4c6868b87213e02846648de3064243747678ab30c923a4a767c6c5149e1b5c3638e07126220c436c8c1b20c2228c1fb8a8f11e60c840508409144e42d469d90d91d4a4194775915b228e2a7c32986591d9e398479d8ce3075e27048138ca3246e3ca476f80471cd6241c68f8e0f1ac144be3658e2b0db1436e36b86c501422d72826c6c50dae1b6410d8db518ca367a715c6c50dae1b541fb86c7014233246f18f1f056e01ec6bc830f044e38ac63f904d24a2436c68e8f2f192a18225c3c6d70d8a1b1c513881f1c0e436441891bf1f2a325c7c58b87120d4a8e36b86c5149e1b744988831103e1b1c70390b31b5247b495188a31da2472c6558ef70d92473436591791be244bc85788b71a763b6c5088de31af201ec16582d31e4e289c51d8fa71f2e23cc7698a8f1a7a48cc36286d919921b746778cbb0b0212bc59f8de11fa948ce4838c97246645bc84a52338dae1b1452790d90dba1b1c36c91a1126220c440f8e07216636a48f68ed1239634f45478de305a632ac77b90af239a1b2c6f888b7192e465c8df909f210e48cc6ef8ce322193b6e3628a4f0dba24c4418881f0d8e381c8598da923da4a8c4518ed1239632ac77b86c9239a1b2c8bc8df1225e42bc45b8a8f1db63b4c6868d43212a482484f908713ae3552886ca9f1e053b6e76d8f96a5471b1440f86dd242e24c46d486c71c0e20c495186d70d8a1b1c36e8c0f221a378a951ca11254635ec8b890c90d96160459f8bdd17ae2f7c69052a38db21b1436b90d92546332484b91790436045436e8931103e36a441890b323da23cc7d891cb16b642bc5478b532342306c90b86c70142381c79589c1217a45441e083d322aa08fc8365151953e3a9a795ca4f151e376c5138c1d212a332469d8f2b1d4e427c54f908722a238a46778bd2a54747bc9478f27248d45e636c86d70d8a1b3494786dd0d8e028486c91790db62a7c951830f1bc642d478f82b7057610247a9923507823d345cc911702123a347438cf8a46b1b5c3628a4f0d9a1b1c9518de31e3e2a3c9479247246a32840508da3103e36a441890b323da23c47d889312396432445b86cb1956354481d83211c0e436436488a31b6e12fc70585731be23c645ed8ecd215e439468a89071a7a3c0c64b891d19be479a6d1ce6f1b454a8e36686d51e4e3e5a8bcc6c5149e342c36e86cd21921b2c8d7881f1b5220c485991ed11e23ec449891cb116e43e46558d51251e1b1c70390e522f22d24951913b1ba2289c8578f170daa284c6f18b871e3e241c65a91411a1a2ee47af8f53151e357c7658ce3212a1b24451909f1382382c2b98c971dbe3f7c7924f5f949e44ec49890c9196a450478f8a130daa289c1c792a31a1622dc550907523ea38547af8a8f1abe3b2c6e190951146427c4e091471c523b7c8bd8d5b1f7d45e636286d7149e1b3486486cb0dba46bc94790e507a6207c6d48831216647b44788fb11262472c45b8cab1aa240ec36383210142381c86c91790dae1b145278d0b0dba0f4c40f8da9106242cc8f688f11f621b3449891cb219222dc365928f0d8e0c8470390d91bc63c7c5138f8b16961b5c36286c70dba378c78f832101420c3c86486cb21b2429c6a991f51e66302c82e4b4b9426367c5a58c451e660e341238f5323e22a3c87d8ce30d92228c6db8bd7138237c478c8fc9190e479c7668907212a3e5476f8ca3213e3c928bcc6d514222f248538f9723ea404c5508f3320ba241c5138cc122f231048448ded1f1e396489f8ffb18da42bc9448e1b196e)))) (q (q (q (ReplayFast.packedGroup 6 0x1b748648de30daa1b647d18e3f0d8a1b5c3678de30daa47347d18f4b1f3a1b6c36c90c90d9a425c66490bf1ca6446271fd0971c7d378e8648c1b0db14a2e7e990ea9b8b37149455049944e41226a9c9d71aa9439e36286d70dba0c840508da90db2439c6a98de305760adc5cc8f1f18361b2492f8cc91bb21b1492f8cc91aa61b6436e8b9918361b24873807b1b5237cc0d48585097e413c8b18e032292121c24190b89bb337648ab8c37008e2e6c1d591cd18fe30a49338d351ad23a0486392531a8247847cf90c520462fac7b9848d19953a0636b86c507ee01ec18790011d3e3a028abc6d70d8a497c6648d530db21b745cc8c1b0d92378c78f90e707ee01ec15b82bb01420c3c1908da91bb2011c5cd83d7239a31fc9288c2924ce34d47238d6922ae3a24800834f1d033a046a64b9b8dae1b1452780a10dba354c49890e7173223cc36c8c1b114640b47878da90d92378c78f925f173634648e58cab1dee469436b86c50db22e6460d86c91bc63c7c1878321014236a41df902f1ea23764365802f0b0a12fc6a78e44a34b270481491a50dae1b1436e86d9066a354c6f182b707a6497c5cc90e707ee0c8405090530dae1b146d486dd1aa6378c15d82b71c1a161436c91af07a602841908b991e3e497c87380471a7e3912829cdd91b12409c5bd9053075e33e46df8375175d469654f8d3b151e1b2c45b8585097e469464c90d71c8a32a46518c41168e3c248d08f02a4bf1b1452786d70dba354c5cc88f30db2306c451902d1e1e1b2405089311bc60c3c85a90e707ee0adc15d8d3b151e36a436d8aa11e6638348d78d0b0b0a497c7978fb116b642b48e58e1b2312431c8d29001215e33048078fcb0d8a1b5c36c83f71bc60adc15d830f19c640bc017909b226d3f2e36889c1189232a478189d71f95354e6a988f30dba1b547f286db22f222dc63490e70db22d4c60788a3205a3a747d88d0b15422844547893116e62d6c8e590af1d4d303e36b86c51aa61b747f286db0db20f4c79990e706420284607821b022a443c820815702aa33049388e751b8201bc02091fd22852d4e36286d70dba1b6436d833507a63ccc36a909701421b24607821b022a41046608b5323ea404c7798b431c8235fc12c8dcd25020bfc7de4ef3949e1b5c36288f31eaa31a468c86dd0d9224c48e58ef7114a40b436d90d3181e1b64820821b07a63ccc36a8ddb06423bcc81b8041006631bc60c907116c242bc83c829f13820964776831100de419a5a9c6d70d8a1b6c36490d3022a086c60783d31e660c840508b531de601040198c1916c20a7c12c8eed1e9e01bc17f8b7e9fcb1b146a986d5212e439c36c86dd19923f9436286d71aa61b5484b90e70db21b740508da90b0a3dfc8e68edd1d76185c69c8d369eff1b5c3628a4f1b5239f42c28cc91aa623cc36a8ddb212e28448738a8f0db21b7451386c9114a3dfc60783c104360454816893116a63c3c7298de7116e365475491e11fea43145e791491b96329c68c8ccd16b641c48e58445215e275c6618c1d220e301484a9209213e421c6aa8d5723c6232c7d291c72456284436a8a8f0db245347db8da11ae62f92915c5072456398c6138d9c9b2b1b5c36286d9212e33243648c0f1ca6086c08a8b5307820c846ca8f13217e431c8938c651cfe2e545b780331c993f9636591cd1fca34943648ff71ca71b1476191571ca637ba828c6c5067e0cf476190970d92414403790cca45739f42c28cc9212e1114661922b1a6a194432a91f69aa71b5484b86dd1aa61b1436b8a4f219222dc36a9097181a36646a88da90d9616145e591ef231e24c49478ddb21ce1b7405086db1e6a47248538e59114a361c68c913f1ff63b544e091cb1fd240a483c50e79b521b3486486cb0b0a4a2452786c50dae1b3449888f118961b745cc86d5212e30347d891cb16a2354436488a51daa36a487390c90d96241c71391df215e376c94786d90142354c8508dfd1e6641e476191ab1e2e33047bd4e219f3e38825ccc6d70d8a36a486486cb0b0a4a3c36c80a1061e378c15d82b7216a3cd420486c9181e0f048a18b991bde2e3c88b81091d1a2da467c4e7f8d8a1b643648e7f1f422e628bcd1cd1f3936a636c8da9251e1b748bc83350db63b0c3638cc91c42494c36a4da98dae1b1436e9179066a1b6c4988a9f1d8620c4859881f1b5247b436383210142381c86c86cd11e634ec2048fb116b6472c20583b51d6e228c8309239215e37e4023919d1cd6347c4e080e501ce02dc93b80b1016a32a474c8f1f1c9e241c5f891411946293c664915721ee41fc5478f029bf31b5c3628a4f0dba45e419a86db1262207c6d48831216647b44798fb123962d6c3638e071d6e418485788a30d921b3469d833f067a3b0c19080a11bb237e436a8a110d9622dc5138dfb1be2376c60e890719322a3c64b8d3d212a465c8df8c53166d3ade36286cd0dba45e419a86db067e0cf476186c7181e2e646c48eb71f423c7c66490be9aff1b143668c0f022a35fc6c49134a2f31b1436e88312166207c6d491ed19561b1c70391791a764a8c36d8aa120761b5450892170db22a3c685912d120e3cc494292411dee2d5491090af1d4d2d5636b86c50dba4a8c36c86db0d8e40ec36a8b55235e3ccc5e491790642028486c928f1e2e30cc6f68fa718da18647488e1aa25b) (ReplayFast.packedGroup 6 0x1b340d4904ea18b36a423a8473218a3ffc7cf8d390bee332489c520b8dae1b14527830f1b5243243658585097e482c6f886dd116e284c7f98931103e39a485d8c9118b230ec0a38b7d16f6228c871904f23763acc8e590271bc635bc77b8a2721ce0fdc4798e39240a40046df8bdd21aa20bc6db8b6b1b0a37fc5fb89d721fa30748da909f210631747524e698d8a1b5c6d490c90d963fcc18784bf0b0a3e04813807b07ee378c73486c51b524324365902707ee01ec2c284bf16e62f54662903d1a46401a5b9c6d7149e1b145098ff31f02378c4798c1b1146432436584bf16e624c46d4881f116e1b74873882f179a37c49138d091db2409c1fb807b144e0c3c85a8585241643147ed8d3917ba43543108dff17ee406480e8d3d197a09244eb9173208e2d3c6aa8d411f2a39cc51790c7213e423c6248a8f149e42cc7878c9b13823bec7d88ef91dfe307484a8ea49cd33acc8569269169e32f473450279bc61b327f9cff30dae1b1486486cb204e3e048e6830f097e36a42c2807b07ee308436283f700f6409c8e68da921921b2c6f18c4122d64314691903d198945ae6d490c90d96409c8e684bf0b0a31048034c219d661b147c184bf215a2d5c61090c71c013fce6f186cc98831b5c362807b21921b2c7c08da90b0a2f5469c8fdb0c42310480c8cbd1fe6350461990c72001409e36286d7149e473486486cb1be21b7445b833f204e36a486486cb0b0a2db2813c6cd11e6306c69d83f7204e06a4085916b18d2228c9028a9f1d0a36fc7cd8d5716e624c485d8d6903a2074c0e58fe1237649e45ad881f248a241c64c90af105e325c69e91952372275c64551cda1921b2c25f8da90b0a47346e386d70d8a30ec187807b07ee06a464a904f1a7243147594dc7a0561b328e6c6c50dae091c18790c90d9612fc6d491cd1b8e378c366807b07ee476c64a8cbd1a7230dc6668cd0a39b473436286d7048e0c3c8ed901d17462eb41808e24a39b40ac3664de3a1921b2c25f902b1b51432636286d721921b346f186c90dba0f5c3678da9239a1b5436c912b081249ac7c090b51a223c7c15d8cbd24a23fbc0248ce507723a7c36b8a4f0d8a432436686dd1bc61b2436791cd0db249ac36a8d11225632f40248c371e3e2a3c49888f3114640b478790e7105e32947d891cb16b63d444e0902907ee01ec6d483d7144e431c7bc8cc924ce0c0484e8d4121ba47847cf90c51f0e11a44eb91291f8a3fc48918f0b224a2a7c45c8ccb1a6a3e6c913863518462fca7bcc6c50dae293c36e86d919ca1ccc1dc90c90d9a44ac6f186c90d9e473436a8d11197a012493582bb24a23e047f790b5126223cc451902d1e1e439c4178ca51f62472c5ad8f51138240a42048a1307ae289c36d8f33024e207c7bc86d70d8a293c36d8931219223cc451902d1e1e32947d891cb16b640a420486cf0d920e3c7bb8fe720c2321c8884f799ef207940ed90710312321c7dc91109d3f3a7c9338f329d3f1b5c36286d520021b341fb807b061e35a46198e9f203a4a541748e3a99cb1b5c86486cd0dba1b646f186c90d9e473436a8d1124d60aec92883d719ca431c6f48ec3066a1b6c66490dc99cb1b5c3628a4f21921b3436e8de30d921b3c8e686d924d61b5468882bb24a244ac7c08cbd00923fbc78f8a8f126223cc451902d1e1e439c4178ca51f62472c5ad8f51138240a41fb807b142636a41eb8a272002339419a86db153e499c6b48f9b1d120d2c40f8ab120c2327c80a8ca913ae346a672c6d721921b3436e8de30d921b3c8e686d924d61b5468882bb24a20f5c6f44d118dae1b145278a8f0dba378c36486cf239a1b5418790c90d9a1b64895926b1f0242d449888f3114640b478790e7105e32947d891cb16b63d444e0902907ee102403d8da907ae476c6888ce5048e0c6c7748ce90dae1b1477490c90d9a1b7436c912b1bc61b2436791cd0daa0c3c9358ce50636476c85a83f7081201ec6d483d7066a3afc1dc835d21d6348c74f90c71fe23504921847316e13afe36b86c50dba1b6419a81271bc61b2436790c90d9a44ac8e686d524d63e047748cc9061e339418d8ebf00f634448ed90b507ee10246d483d72212318c822814f24a236247c98f3f17262e2488d8d1d06b233bc9118e431fa642e45df90eb21ee431493681f299d32a7c6748e47200234b436b86c51bc61b2436e83d70d9e36a486486cd239a1b5403d86d907ee49ac8ed912b1dd20c3c85a8d1119ca0c6c6748e47048e10241a783491ac64a2c6b44d2d9bd249445c48f9319de30cc7f090711c8632a46968dd51e05391e3628cc90d9e432436690c7035635049288e471d860d3c6278d231ed6490a674c6d70d8a3afc86486cd07ee102403d86cf07720d4c1ae873321d6433c6918e9f0432431c6c48bbf0dd235049218c3719d213045b88d01218a2fb47c34ee98dae1b1486486cd0dba1b648958de30d921b3c8e686d5061e49ac672831b00f634448ed8f81216a0fdc20483d70db60cd477486d70d8a1b6c19a90c90d9a10241dc835306ba49ec7bc4ee9a212318c0a792511b123e4c5c9911b06b2390c7e98bbf1ef12e2636b86c521921b3436a807b061e2e247744b938d8a1b3403d8b9318f149ee8678219177d49ae362926b0dad43f68168f0f194a3ec48e591071f2a43f451d8a3d1aaa49ec66986c49bc7)) (q (ReplayFast.packedGroup 5 0x4704809846b08f6304264cc6c5103e1b2c3648df1114624c445b8bf71932211c8e0846b08f6184c84c50598d8a432445b86cf21ce20bc7c28bcd24161b6c4989097066a342c550905920de41d450891f522c223cc8788fb116b63cf48e590a520e242bc5478ea6a0b31b1436b90c9116e1b3c873882f179a366490586db0d9646bc6d485851262425c7998d0b1f3641645a1928f196e354494491c922c2474c921881f0d92229475e8907227e4084857900b1962232c6d681531ace3a42805ca4f151e2a8469e91751d4e27048058a1096871b5c3628931219222dc36790e7105e2f34479920b1e663e6c8688b43206e37447f09059075e102c36d86cb235e3b343628a4f0d9e432449888b721ce20bc5e68f8511e63ec48e58b5b215e376c9058f33154234f48248ca313823ea45088d0d2412354c7e34ca3949e376c8248a271542328c8dc91bf213e317478a89d717a13b3636286d7103e2d0c619903711e63e6c49886cf08120cd476691e31146404c67791d7022a00cc630905f1cbe38f47c450598d8a293c9058f331f36432445b86cf21ce20bc5e68d990db61b2c8d78da912620f4c82c8ce70d92228c4e08df1205632b440f8ed920c22fdc8148ca922e92d0e3628b4300ea454a905c6cf0dba482c3648d410d9a306c36a8f1d18d2414278ecf1d18d3482c3648d411836284436a88f30d9a229486490e70d8a293c5478a271bb624c445b8c6919de34648e58f551dee20bc5e69071215e307484a89071a76275c883881f241232bc84f91411aaa421a78ecf1d2416350436486cd18361b5484b91d89e3b1b1486486cb1b52482c6a08f1d0d921b3408a821b0b0a1b747208fd11a82482c3648c1b0daa36a42398d2a9fa33f445ac4d41a51e36a486486cb0b0a35047008f6f210a11cc7c392470a7a3a5a700d28f1b52432436585851c0211d42398f9f2486384c737853b198939be7379282a41736a486486cb0b0a482c36a8d3921921b2c6d4920b0daa16146e2928f1f0611d42398e209a731b349478f8308ea11cc7104dc59b8a482c36a90c90d9612fc6d485851a7239f430b86150c26184476e8bf5188d371690586d521921b2c6d485851b8a34da905c6d70d8a36a486486cb0b0a1b74187920b067a0adc1208b6d1f223324366807b07ee49ac17390972519482e36b8da90dba482c6648c3b08ea11cc8628f9f2446372261dc6d70d8a4324365920b18763e04873882f212e22dc85d8bcb126236a418784bf0b0a3e0c75986cd11e6306c76c90ad1e6e0fdc5ad8db7219e3a6c857903d1eea331430b8ebb092e34e47474c3ba1921b2c25f8da90b0a30ec8628f831d66) (ReplayFast.packedGroup 4 0x355c74586cb0d9237c48dd91cb1a1a439c4178a2724162a846778907192e46fc629909f145e317478a8bc513ae3c8270bd2431ec6385a82cc6d70d8a293c82c81a90356431c86488b70d9e439c4178bcd1b323e1490586db0d9646bc6d485851262376c84b840907a60cd479992431ec6372c856881f24b643442058f2d1aca470c61782591f860e2c1c7907318d63ef44e0830b195a45948dd91cb205241e48de8d7a9e5b293c36b86c512621b3c6d4920b0db6432436591af21ce20bc82c90c71b96161440f88b71e660cd41e9909724b643442059243215a3d8c7c28bcd081234ec36488a31be240ac79688f31db22fdc5ad8d3d1e3642bc8ba81e503be270483a8c5b062231c282cc6c5219222dc36790e7105e482c36d86cb235e36a42c28931212e3ccc82c90ad04363acc36488a321c637c440f8f2d0d8a432436790e7105e1b2c82c821b0d9236a42c2920b0db646bc8568eb31e66342c9448c989a17293c3628931219222dc36790e7105e3e14365905904361b246f88bcd21c646ec8e58d991dee42bc6d4920b0db646bc856881f1146376c19a8f331a76342c5508d3d20922a3c8ba8c811d4e27049048a111bbe46e41fb9189205634a448388f31f36325a92dc6c50db6211c7cd847b08ee0e3c92d4f2d8d8a2f347968fe9108e))) (q (q (ReplayFast.packedGroup 3 0x42bc60e8c811a1a3e5282cc6dd0d9e36a436286d720b21b541fb807b061e49ac90586db21921b2c36791af1e66086c8698faf1eca36d47c09103185e32f467b4f33a4163ccc36790e7105e43243658585126222dc40f8e8b0d92228c6ab9289178e1b5c36286c920b21b541fb807b061e49ac90586db07a60cd47998d3b21921b2c3678585235e4a2462c90c71b12490c7b190ad24d2410c5ab8e9b169e044c6198b771bd20d7480e4c598dae1b1486486cb0d921b3c2c2928911e6439c41788b7103e31644518d571d1637c48dd91cb19223bdc85786d5061e284c88e8f9b17ee34345dc8e17149e432445b8c591146) (ReplayFast.packedGroup 2 0x2844187893111e2312c45b90e7105e2f347d891cb0dba482c36d91af103e0cd4947858516a235448158f632486472436488a51bba42d48569091215e34f48ba84091826270260eca4f144e4164366893111e2312c86488b70d9e439c4178bcd1f62472c5a88d511b521b2c36e920b0db646bc40f902b1bba)) (q (ReplayFast.packedGroup 1 0xcd48d78c1d1bb61b541878fed20563d8c92186c9215a0f046af8f8b1c9243d472880711ed9307660e8a4f0dae1b1482c86cd0d9e36a486486cb1426) (ReplayFast.packedGroup 0 0x36986d90dae1b1490586db21921b2c82c86cd0d9e36a42c2928f0dba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400041004804000000000001000000008000000004004000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400041004804000000000001000000008000000004004000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400041004804000000000001000000008000000004004000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 74, 86, 123, 156, 206, 215, 218, 228, 234, 250] 0x400041004804000000000001000000008000000004004000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j9.mp hpred)
